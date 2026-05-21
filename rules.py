import logging
import re
from typing import Optional
from pantograph.expr import Goal
from pantograph.message import ServerError, TacticFailure
from pantograph.server import Server

log = logging.getLogger(__name__)


def escape_name_component(comp: str) -> str:
    """Escape a single component of a hierarchical Lean name if needed."""
    if not comp:
        return "«»"
    if comp.isdigit() or comp[0].isdigit() or not re.match(r'^[a-zA-Z0-9_]+$', comp):
        return f"«{comp}»"
    return comp


def escape_lean_name(name: str) -> str:
    """Escape a hierarchical Lean name (e.g. wrapping components with french quotes «...»)."""
    if not name:
        return name
    
    is_local = False
    if name.startswith("#"):
        is_local = True
        name = name[1:]
        
    parts = name.split(".")
    escaped_parts = [escape_name_component(p) for p in parts]
    escaped_name = ".".join(escaped_parts)
    
    if is_local:
        return "#" + escaped_name
    return escaped_name

# Steps for fallback trials
FALLBACK_TACTICS = [
    "rfl",
    "assumption",
    "trivial",
    "simp",
    "omega",
    "decide",
    "exact default",
    "dsimp",
    "norm_num",
]

# Atomic steps definition
class AtomicStep:
    """One step of the atomized proof trace — a (goal, tactic) pair."""
    def __init__(
        self,
        goal_id: str,
        goal_target: str,
        goal_context: list[str],
        tactic: str,
        is_deferred: bool = False,
    ):
        self.goal_id = goal_id
        self.goal_target = goal_target
        self.goal_context = goal_context
        self.tactic = tactic
        self.is_deferred = is_deferred


def resolve_bvar(index: int, binding_stack: list[str]) -> str:
    if index >= len(binding_stack):
        raise ValueError(
            f"bvar index {index} out of range for binding stack {binding_stack}"
        )
    return binding_stack[-(index + 1)]

def resolve_funhead(funhead: str, binding_stack: list[str]) -> tuple[str, bool]:
    if funhead.startswith("#"):
        index = int(funhead[1:])
        name = resolve_bvar(index, binding_stack)
        return name, True
    else:
        return funhead, False

def constructor_to_tactic(
    destruct_info: dict,
    children: list,
    fun_head: Optional[str],
    goal: Goal,
    binding_stack: list[str],
) -> Optional[str]:
    """
    Map an expression constructor to an atomic tactic.

    This implements Table 1 from the Nazrin paper (arXiv:2602.18767).
    """
    ctor = destruct_info.get("constructor", "unknown")

    if ctor == "lam":
        target = goal.target
        if "∀" not in target and "→" not in target and "->" not in target and "≠" not in target and "¬" not in target and "~" not in target and "Not" not in target:
            return "skip"
        binder = destruct_info.get("binderName") or destruct_info.get("binderName?")
        if binder and binder != "[anonymous]":
            return f"intro {binder}"
        return "intro"

    elif ctor == "forallE":
        binder = destruct_info.get("binderName") or destruct_info.get("binderName?")
        if binder and binder != "[anonymous]":
            return f"intro {binder}"
        return "intro"

    elif ctor == "app":
        head_const = destruct_info.get("headConst") or destruct_info.get("headConst?")
        num_args = destruct_info.get("numArgs", 0)

        if head_const:
            if head_const in ("Eq.refl", "rfl"):
                return "rfl"
            elif head_const in ("of_eq_true", "Eq.trans"):
                return "simp"
            elif head_const in ("Eq.mpr", "congrArg", "id"):
                return None
            elif head_const in ("And.intro", "And.mk"):
                return "constructor"
            elif head_const in ("Exists.intro",):
                return "constructor"
            elif head_const in ("Iff.intro", "Iff.mk"):
                return "constructor"
            elif head_const in ("Sigma.mk", "PSigma.mk", "Subtype.mk"):
                return "constructor"
            elif head_const in ("Or.inl",):
                return "left"
            elif head_const in ("Or.inr",):
                return "right"
            elif head_const == "funext":
                return "funext"
            elif head_const == "propext":
                return "exact propext"
            elif head_const in ("absurd", "False.elim", "False.rec"):
                return "contradiction"
            elif head_const.endswith(".rec") or head_const.endswith(".recOn") or head_const.endswith(".recAux"):
                # Try to find the last explicit argument that is a variable
                var_name = None
                explicit_children = [c for c in children if isinstance(c, dict) and c.get("isExplicit")]
                if explicit_children:
                    last_child = explicit_children[-1]
                    last_node = last_child.get("node", {})
                    last_info = last_node.get("info", {})
                    ctor = last_info.get("constructor")
                    if ctor == "fvar":
                        var_name = last_info.get("constName") or last_info.get("constName?") or last_info.get("fvarName") or last_info.get("fvarName?")
                    elif ctor == "bvar":
                        idx = last_info.get("bvarIdx") or last_info.get("bvarIdx?")
                        if idx is not None:
                            try:
                                var_name = resolve_bvar(idx, binding_stack)
                            except ValueError:
                                pass
                
                # Fallback to the original matching logic if we couldn't resolve a variable name
                if not var_name:
                    prefix = head_const.split(".")[0]
                    symbol_map = {"And": "∧", "Or": "∨", "Eq": "=", "Exists": "∃", "Sigma": "Σ", "Prod": "×"}
                    sym = symbol_map.get(prefix)
                    
                    for v in goal.variables:
                        if v.name and (prefix in str(v.t) or v.t == prefix or (prefix == "Nat" and "ℕ" in str(v.t))):
                            var_name = v.name
                            break
                    
                    if not var_name and sym:
                        for v in goal.variables:
                            if v.name and sym in str(v.t):
                                var_name = v.name
                                break
                                
                    if not var_name:
                        for v in goal.variables:
                            if v.name and (prefix.lower() in str(v.t).lower() or prefix.lower() in v.name.lower()):
                                var_name = v.name
                                break

                if var_name:
                    return f"induction {escape_lean_name(var_name)}"
                return f"induction using {escape_lean_name(head_const)}"
            elif head_const.endswith(".casesOn"):
                # Try to resolve which variable to perform cases on
                prefix = head_const.split(".")[0]
                var_name = None
                
                symbol_map = {"And": "∧", "Or": "∨", "Eq": "=", "Exists": "∃", "Sigma": "Σ", "Prod": "×"}
                sym = symbol_map.get(prefix)
                
                for v in goal.variables:
                    if v.name and (prefix in str(v.t) or v.t == prefix or (prefix == "Nat" and "ℕ" in str(v.t))):
                        var_name = v.name
                        break
                
                if not var_name and sym:
                    for v in goal.variables:
                        if v.name and sym in str(v.t):
                            var_name = v.name
                            break
                            
                if not var_name:
                    for v in goal.variables:
                        if v.name and (prefix.lower() in str(v.t).lower() or prefix.lower() in v.name.lower()):
                            var_name = v.name
                            break
                if var_name:
                    return f"cases {var_name}"
                return "cases"
            elif head_const.startswith("inst") or head_const.endswith(".instDecidable"):
                return "infer_instance"
            elif head_const == "default":
                return "exact default"
            else:
                if num_args == 0:
                    return f"exact {escape_lean_name(head_const)}"
                return f"apply {escape_lean_name(head_const)}"

        elif fun_head:
            resolved_name, is_local = resolve_funhead(fun_head, binding_stack)
            
            resolved_args = []
            for child in children:
                c_node = child.get("node") if isinstance(child, dict) and "node" in child else child
                if not isinstance(c_node, dict):
                    continue
                c_info = c_node.get("info", {})
                c_ctor = c_info.get("constructor")
                if c_ctor == "bvar":
                    idx = c_info.get("bvarIdx")
                    if idx is not None:
                        try:
                            resolved_args.append(resolve_bvar(idx, binding_stack))
                        except ValueError:
                            resolved_args.append("_")
                elif c_ctor == "fvar":
                    resolved_args.append(c_info.get("constName") or c_info.get("constName?") or c_info.get("fvarName") or c_info.get("fvarName?") or "_")
                elif c_ctor == "const":
                    cname = c_info.get("constName") or c_info.get("constName?")
                    if cname:
                        resolved_args.append(cname)
            
            escaped_args = [escape_lean_name(arg) for arg in resolved_args]
            args_str = " ".join(escaped_args)
            if is_local:
                return f"exact {escape_lean_name(resolved_name)} {args_str}".strip()
            else:
                if resolved_args:
                    return f"exact {escape_lean_name(resolved_name)} {args_str}".strip()
                return f"apply {escape_lean_name(resolved_name)}"

        return None

    elif ctor == "const":
        const_name = destruct_info.get("constName") or destruct_info.get("constName?")
        if const_name:
            if const_name in ("Eq.refl", "rfl"):
                return "rfl"
            if const_name == "True.intro":
                return "trivial"
            return f"exact {escape_lean_name(const_name)}"
        return None

    elif ctor == "fvar":
        return "assumption"

    elif ctor == "lit":
        lit_val = destruct_info.get("litValue") or destruct_info.get("litValue?")
        if lit_val is not None:
            return f"exact {lit_val}"
        return None

    elif ctor == "sort":
        return "exact Sort"

    elif ctor == "mvar":
        return None

    elif ctor == "letE":
        binder = destruct_info.get("binderName") or destruct_info.get("binderName?", "_")
        return f"intro {binder}"

    elif ctor == "proj":
        proj_type = destruct_info.get("projTypeName") or destruct_info.get("projTypeName?")
        proj_idx = destruct_info.get("projIdx") or destruct_info.get("projIdx?")
        if proj_type and proj_idx is not None:
            return f"exact {escape_lean_name(proj_type)}.{proj_idx}"
        return None

    else:
        return None


def get_alternative_tactic(info: dict, goal: Goal) -> Optional[str]:
    """Generate an alternative tactic when the primary one fails."""
    ctor = info.get("constructor")
    head = info.get("headConst") or info.get("headConst?")

    if ctor == "app" and head:
        return f"exact {escape_lean_name(head)}"
    elif ctor == "lam":
        return "intro _"
    elif ctor == "forallE":
        return "intro _"
    elif ctor == "const":
        name = info.get("constName") or info.get("constName?")
        if name:
            return f"apply {escape_lean_name(name)}"
    elif ctor == "letE":
        return "intro _"
    return None


async def try_fallback_tactics(
    server: Server, goal_id: str, goal_target: str, goal_variables: list, goal_state
) -> Optional[AtomicStep]:
    """Try a sequence of simple fallback tactics on a stuck goal."""
    for tactic in FALLBACK_TACTICS:
        try:
            await server.goal_tactic_async(goal_state, tactic)
            return AtomicStep(
                goal_id=goal_id,
                goal_target=goal_target,
                goal_context=[str(v) for v in goal_variables],
                tactic=tactic,
            )
        except (TacticFailure, ServerError):
            continue
    return None
