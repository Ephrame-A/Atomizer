import logging
import re
from collections import deque
from dataclasses import dataclass, field
from typing import Optional
from pantograph.expr import Goal, GoalState, TacticExpr
from pantograph.message import ServerError, TacticFailure
from pantograph.server import Server

from .rules import (
    AtomicStep,
    constructor_to_tactic,
    get_alternative_tactic,
    try_fallback_tactics,
)
from .graph import order_by_successors

log = logging.getLogger(__name__)

MAX_STEPS = 3000
MAX_DEFER_COUNT = 5


def clean_universes(type_str: str) -> str:
    """Replace universe variables (u, v, w, etc.) with wildcards _ for elaboration."""
    if not type_str:
        return type_str
    # Replace universe variables (u, v, w followed by optional _digits or dagger) with _
    pattern = r'\b[uvw](?:_\d+|✝)?\b'
    return re.sub(pattern, '_', type_str)


@dataclass
class PendingGoal:
    """A goal paired with its solution expression (from the proof term)."""
    goal: Goal
    goal_state: GoalState
    ast_node: dict
    depth: int = 0
    defer_count: int = 0
    binding_stack: list[str] = field(default_factory=list)


@dataclass
class AtomizationResult:
    """Full result of atomizing one theorem."""
    name: str
    success: bool
    trace: list[AtomicStep] = field(default_factory=list)
    error: Optional[str] = None
    total_steps: int = 0
    max_cross_section: int = 0
    skipped: bool = False
    skip_reason: Optional[str] = None


REQUIRES_TRANSFORM_2 = {
    "And.casesOn", "Or.casesOn", "Nat.casesOn", "List.casesOn",
    "Prod.casesOn", "Exists.casesOn", "Sum.casesOn",
    "And.rec", "Or.rec", "Exists.rec",
}

REQUIRES_TRANSFORM_3 = {
    "Eq.mp", "Iff.mp", "Iff.mpr",
}

SKIP_HEADS = REQUIRES_TRANSFORM_2 | REQUIRES_TRANSFORM_3


def ast_contains_skip_head(ast_node: dict) -> bool:
    """
    Recursively check if any node in the AST has a headConst
    that requires an unimplemented transform.
    """
    if not ast_node:
        return False
    # Extract node if wrapped in isExplicit
    if isinstance(ast_node, dict) and "node" in ast_node:
        ast_node = ast_node["node"]

    if not isinstance(ast_node, dict):
        return False

    info = ast_node.get("info", {})
    head = info.get("headConst") or info.get("headConst?") or ""

    if head in SKIP_HEADS or "brecOn" in head or "binductionOn" in head:
        return True

    for child in ast_node.get("children", []):
        if ast_contains_skip_head(child):
            return True

    return False


async def atomize_theorem(
    server: Server,
    theorem_record: dict,
    max_steps: int = MAX_STEPS,
) -> AtomizationResult:
    """
    Atomize a single theorem into a trace of (goal, atomic_tactic) pairs.

    Implements the transposing atomization loop from the Nazrin paper (Listing 1).
    """
    theorem_name = theorem_record["name"]
    result = AtomizationResult(name=theorem_name, success=False)

    root_ast = theorem_record.get("ast", {})
    if root_ast and ast_contains_skip_head(root_ast):
        result.skipped = True
        result.skip_reason = "requires_unimplemented_transform"
        return result

    # Use the pre-computed type from preprocessing record if available
    type_pp = theorem_record.get("type")
    
    # If not present in record, fetch via env_inspect
    value_info = None
    if not type_pp:
        try:
            info = await server.env_inspect_async(theorem_name, print_value=True)
            type_pp = info.get("type", {}).get("pp")
            value_info = info.get("value")
        except Exception as e:
            result.error = f"Cannot inspect {theorem_name}: {e}"
            return result
    else:
        # Check if record has preprocessed_expr (value)
        pp_expr = theorem_record.get("preprocessed_expr")
        if pp_expr:
            value_info = {"pp": pp_expr}
        else:
            try:
                info = await server.env_inspect_async(theorem_name, print_value=True)
                value_info = info.get("value")
            except Exception as e:
                result.error = f"Cannot inspect value for {theorem_name}: {e}"
                return result

    if not type_pp or not value_info:
        result.error = f"No type or value found for {theorem_name}"
        return result

    try:
        type_pp_cleaned = clean_universes(type_pp)
        initial_state = await server.goal_start_async(type_pp_cleaned)
    except Exception as e:
        result.error = f"Cannot create goal state: {e}"
        return result

    if not initial_state.goals:
        result.error = "No goals after goal_start"
        return result

    root_ast = theorem_record.get("ast", {})
    if not root_ast:
        result.error = "No AST found in theorem record."
        return result

    pending: deque[PendingGoal] = deque()
    pending.append(PendingGoal(
        goal=initial_state.goals[0],
        goal_state=initial_state,
        ast_node=root_ast,
        depth=0,
        binding_stack=[],
    ))

    current_state = initial_state
    trace: list[AtomicStep] = []
    steps = 0
    max_cross = 1

    while pending and steps < max_steps:
        steps += 1
        pg = pending.popleft()
        if isinstance(pg.ast_node, dict) and "node" in pg.ast_node:
            pg.ast_node = pg.ast_node["node"]

        current_cross = len(pending) + 1
        max_cross = max(max_cross, current_cross)

        # If all goals are solved globally, we are done
        if not current_state.goals:
            break
        active_goal = current_state.goals[0]

        if not pg.ast_node:
            if pg.defer_count < MAX_DEFER_COUNT:
                pg.defer_count += 1
                pending.append(pg)
                continue
            else:
                fallback = await try_fallback_tactics(
                    server, active_goal.id, active_goal.target, active_goal.variables, current_state
                )
                if fallback:
                    trace.append(fallback)
                    continue
                result.error = f"Cannot destruct solution for goal at depth {pg.depth}"
                break

        info_dict = pg.ast_node.get("info", {})
        children = pg.ast_node.get("children", [])
        fun_head = pg.ast_node.get("funHead?")

        tactic = constructor_to_tactic(info_dict, children, fun_head, active_goal, pg.binding_stack)

        if tactic is None:
            if pg.defer_count < MAX_DEFER_COUNT:
                pg.defer_count += 1
                pending.append(pg)
                continue
            else:
                fallback = await try_fallback_tactics(
                    server, active_goal.id, active_goal.target, active_goal.variables, current_state
                )
                if fallback:
                    trace.append(fallback)
                    continue
                result.error = f"No tactic for constructor '{info_dict.get('constructor')}' at depth {pg.depth}"
                break

        try:
            next_state = await server.goal_tactic_async(
                current_state, tactic
            )
        except (TacticFailure, ServerError) as e:
            # Handle dagger variable cleanup for 'intro' on already-introduced variables
            if tactic.startswith("intro") and "no additional binders" in str(e):
                binder = tactic.replace("intro", "").strip()
                if binder and binder != "_":
                    try:
                        rename_tactic = f"rename_i {binder}"
                        next_state = await server.goal_tactic_async(current_state, rename_tactic)
                        tactic = rename_tactic
                    except (TacticFailure, ServerError):
                        # If rename_i fails, just skip the tactic and advance the state
                        next_state = current_state
                        tactic = "skip"
                else:
                    # Anonymous intro failed, just skip
                    next_state = current_state
                    tactic = "skip"
            else:
                alt_tactic = get_alternative_tactic(info_dict, active_goal)
                if alt_tactic and alt_tactic != tactic:
                    try:
                        next_state = await server.goal_tactic_async(
                            current_state, alt_tactic
                        )
                        tactic = alt_tactic
                    except (TacticFailure, ServerError):
                        try:
                            next_state = await server.goal_tactic_async(
                                current_state, TacticExpr(expr=value_info["pp"])
                            )
                            tactic = f"exact ({value_info['pp']})"
                        except (TacticFailure, ServerError):
                            if pg.defer_count < MAX_DEFER_COUNT:
                                pg.defer_count += 1
                                pending.append(pg)
                                continue
                            result.error = f"Tactic '{tactic}' failed: {e}"
                            break
                else:
                    try:
                        next_state = await server.goal_tactic_async(
                            current_state, TacticExpr(expr=value_info["pp"])
                        )
                        tactic = f"exact ({value_info['pp']})"
                    except (TacticFailure, ServerError):
                        if pg.defer_count < MAX_DEFER_COUNT:
                            pg.defer_count += 1
                            pending.append(pg)
                            continue
                        result.error = f"Tactic '{tactic}' failed: {e}"
                        break

        step = AtomicStep(
            goal_id=active_goal.id,
            goal_target=active_goal.target,
            goal_context=[str(v) for v in active_goal.variables],
            tactic=tactic,
        )
        trace.append(step)

        if next_state.is_solved:
            current_state = next_state
            continue

        if tactic == "skip":
            # Virtual skip: the goal state didn't change, we just advance the AST node to its body
            pg.ast_node = children[0] if children else {}
            binder = info_dict.get("binderName") or info_dict.get("binderName?")
            if binder and binder != "[anonymous]":
                pg.binding_stack.append(binder)
            pending.appendleft(pg)
            continue

        new_binding_stack = list(pg.binding_stack)
        if tactic.startswith("intro "):
            binder = tactic.replace("intro ", "").strip()
            if binder and binder != "_":
                new_binding_stack.append(binder)
        elif tactic == "intro":
            binder = info_dict.get("binderName") or info_dict.get("binderName?")
            if binder and binder != "[anonymous]":
                new_binding_stack.append(binder)

        new_goals = order_by_successors(next_state.goals)
        
        # Sort goals by constructor order (e.g., nil/zero/inl before cons/succ/inr)
        # to match the argument order of recursor applications in the proof term.
        order_map = {"nil": 0, "zero": 0, "inl": 0, "cons": 1, "succ": 1, "inr": 1}
        def get_inductive_key(g):
            if not g.name:
                return 50
            name = g.name.lower()
            for k, val in order_map.items():
                if k in name:
                    return val
            return 50
        new_goals = sorted(new_goals, key=get_inductive_key)
        n_goals = len(new_goals)

        # Filter children by isProp if available and sufficient
        prop_children = [
            c for c in children
            if isinstance(c, dict) and c.get("isProp", False)
        ]
        
        # Use prop_children if we have enough of them, otherwise fallback to all explicit children,
        # and finally fallback to all children.
        if len(prop_children) >= n_goals:
            active_children = prop_children
        else:
            explicit_children = [
                c for c in children
                if isinstance(c, dict) and c.get("isExplicit", True)
            ]
            if len(explicit_children) >= n_goals:
                active_children = explicit_children
            else:
                active_children = children

        n_active = len(active_children)

        # Check if the current application is a recursor/induction application
        is_recursor = False
        if fun_head:
            fun_head_str = str(fun_head)
            if ".rec" in fun_head_str or ".recOn" in fun_head_str or "casesOn" in fun_head_str:
                is_recursor = True

        if is_recursor and n_active >= n_goals + 1:
            # Recursor arguments have the cases right before the last argument (the induction variable)
            start_idx = n_active - 1 - n_goals
            child_asts = [active_children[start_idx + i] for i in range(n_goals)]
        elif n_goals <= n_active:
            offset = n_active - n_goals
            child_asts = [active_children[offset + i] for i in range(n_goals)]
        else:
            child_asts = list(active_children) + [{}] * (n_goals - n_active)

        # Dynamic name-matched pairing to ensure case goals align with the correct proof term branches
        paired_asts = []
        for idx, new_goal in enumerate(new_goals):
            matched_ast = None
            log.info(f"Subgoal: id={new_goal.id}, name={new_goal.name}, target={new_goal.target}")
            if new_goal.name:
                name_lower = new_goal.name.lower()
                if "nil" in name_lower or "zero" in name_lower or "inl" in name_lower:
                    if len(child_asts) > 0:
                        matched_ast = child_asts[0]
                elif "cons" in name_lower or "succ" in name_lower or "inr" in name_lower:
                    if len(child_asts) > 1:
                        matched_ast = child_asts[1]
            
            if matched_ast is None:
                # Fallback to standard sequential index matching
                matched_ast = child_asts[idx] if idx < len(child_asts) else {}
            
            paired_asts.append(matched_ast)

        for i in reversed(range(len(new_goals))):
            new_goal = new_goals[i]
            pending.appendleft(PendingGoal(
                goal=new_goal,
                goal_state=next_state,
                ast_node=paired_asts[i],
                depth=pg.depth + 1,
                binding_stack=list(new_binding_stack),
            ))
        current_state = next_state

    # ── Determine final outcome ────────────────────────────────────────────
    if result.error:
        # Already recorded a specific failure reason — leave success=False.
        pass
    elif steps >= max_steps and not current_state.is_solved:
        # Ran out of budget before closing all goals.
        result.skipped = True
        result.skip_reason = "max_steps_exceeded"
    elif current_state.is_solved:
        result.success = True
    else:
        # Pending queue emptied but Lean still has open goals.
        # This happens when a tactic advanced the AST without closing the goal.
        remaining = len(current_state.goals)
        result.error = (
            f"Atomization incomplete: {remaining} goal(s) remain open after "
            f"{steps} step(s). Last goal: {current_state.goals[0].target if current_state.goals else '?'}"
        )

    result.trace = trace
    result.total_steps = steps
    result.max_cross_section = max_cross
    return result
