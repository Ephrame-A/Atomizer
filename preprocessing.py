"""
Step 2: Preprocessing via Extended Pantograph

This implementation uses our custom Lean extensions (expr.preprocess and
expr.destruct) to perform real Nazrin-style preprocessing on proof terms.

The preprocessing operates on the kernel Expr AST inside Lean, not on
pretty-printed strings. This gives us proper unfolding of:
  - Simp auxiliary lemmas (_simp_*, _proof_*)
  - Generated inductive machinery (*.rec, *.casesOn, *.below, etc.)

Usage:
    python preprocessing.py
"""

import asyncio
import json
import logging
import re
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).parent.parent / "PyPantograph"))

from pantograph.server import Server
from pantograph.expr import GoalState

logging.basicConfig(level=logging.INFO, format="%(levelname)s | %(message)s")
log = logging.getLogger(__name__)


def clean_universes(type_str: str) -> str:
    """Replace universe variables (u, v, w, etc.) with wildcards _ for elaboration."""
    if not type_str:
        return type_str
    # Replace universe variables (u, v, w followed by optional _digits or dagger) with _
    pattern = r'\b[uvw](?:_\d+|✝)?\b'
    return re.sub(pattern, '_', type_str)


class ProofPreprocessor:
    """
    Preprocesses proof terms using our Lean-side extensions.

    Instead of operating on pretty-printed strings (which loses structural
    information), this calls `expr.preprocess` which runs the three Nazrin
    transforms directly on the kernel Expr tree inside Lean:

    1. unfoldAutomationLemmas - unfolds _simp_*, _proof_* helpers
    2. unfoldGeneratedLemmas  - unfolds *.rec, *.casesOn, *.below, etc.
    3. normalizeCongruence    - standardizes Eq.mp/subst/congrArg to Eq.mpr

    It also provides `destruct()` which returns the top-level expression
    constructor, needed by the atomizer to decide which tactic to apply.
    """

    def __init__(self, server: Server):
        self.server = server

    async def preprocess(self, name: str) -> dict:
        """
        Preprocess a theorem's proof term using Lean-side transforms.

        Args:
            name: Fully-qualified theorem name (e.g., "Nat.add_comm")

        Returns:
            dict with 'expr' (preprocessed proof string), 'type' (theorem statement),
            and 'ast' (full JSON AST dictionary).
            On failure, returns dict with 'error' key.
        """
        try:
            result = await self.server.run_async(
                "expr.preprocess", {"name": name}
            )
            if "error" in result:
                return {"name": name, "success": False, "error": result.get("desc", str(result))}

            # 'ast' is returned from Lean as a JSON *string* (ast : String in ExprPreprocessResult).
            # We must json.loads() it to get the actual dict for storage and atomizer use.
            ast_raw = result.get("ast", None)
            if ast_raw is None:
                # Binary is stale — rebuilt binary should always have ast field.
                return {"name": name, "success": False,
                        "error": "Missing 'ast' field. Rebuild Pantograph binary with `lake build`."}
            if isinstance(ast_raw, str):
                try:
                    ast_dict = json.loads(ast_raw)
                except json.JSONDecodeError:
                    ast_dict = {}
            else:
                ast_dict = ast_raw  # already a dict

            preprocessed_expr = result.get("expr", "")
            if "⋯" in preprocessed_expr:
                return {"name": name, "success": False, "error": "Invalid proof term: contains ellipsis ⋯"}
            if "sorryAx" in preprocessed_expr or "sorry" in preprocessed_expr:
                return {"name": name, "success": False, "error": "Invalid proof term: contains sorry"}

            return {
                "name": name,
                "success": True,
                "preprocessed_expr": preprocessed_expr,
                "type": result["type"],
                "ast": ast_dict,
            }
        except Exception as e:
            return {"name": name, "success": False, "error": str(e)}

    # Removed destruct() as AST extraction makes dynamic destruct obsolete.

    async def preprocess_and_start_goal(self, name: str) -> dict:
        """
        Preprocess a theorem and create a goal state for atomization.

        This is the entry point for the atomization pipeline:
        1. Preprocess the proof term (Lean-side)
        2. Get the theorem's type
        3. Create a goal state with that type as target
        4. Return both the goal state and the preprocessed proof info

        Args:
            name: Fully-qualified theorem name

        Returns:
            dict with:
              - 'goal_state': GoalState ready for atomization
              - 'preprocessed_expr': the preprocessed proof term string
              - 'type': the theorem statement
              - 'destruct_info': top-level constructor of the proof
        """
        # Step 1: Preprocess and get full AST
        prep = await self.preprocess(name)
        if not prep.get("success"):
            return prep

        # Step 2: Create a goal state from the theorem type
        try:
            cleaned_type = clean_universes(prep["type"])
            goal_state = await self.server.goal_start_async(cleaned_type)
        except Exception as e:
            return {
                "name": name,
                "success": False,
                "error": f"Failed to create goal state: {e}",
            }

        ast_node = prep.get("ast", {})

        return {
            "name": name,
            "success": True,
            "goal_state": goal_state,
            "preprocessed_expr": prep["preprocessed_expr"],
            "type": prep["type"],
            "ast": ast_node,
        }

    async def preprocess_batch(
        self,
        theorems: list[dict],
        output_path: str = "preprocessed_theorems.jsonl",
    ):
        """
        Preprocess a batch of theorems and save results.

        Args:
            theorems: List of dicts with 'name' key
            output_path: Where to save preprocessed results
        """
        output_file = Path(output_path)
        # Clear output file
        output_file.write_text("", encoding="utf-8")

        n_success = 0
        n_failed = 0

        for i, thm in enumerate(theorems):
            if i % 100 == 0:
                log.info(
                    f"Preprocessing {i}/{len(theorems)} | "
                    f"success={n_success} failed={n_failed}"
                )

            result = await self.preprocess(thm["name"])

            if result.get("success"):
                n_success += 1
            else:
                n_failed += 1

            with open(output_file, "a", encoding="utf-8") as f:
                # Strip non-serializable objects
                serializable = {k: v for k, v in result.items()
                               if not isinstance(v, GoalState)}
                f.write(json.dumps(serializable, ensure_ascii=False) + "\n")

        log.info(f"Preprocessing complete. Success: {n_success}, Failed: {n_failed}")
        return output_path


async def run_preprocessing(
    raw_theorems_path: str,
    mathlib_path: str,
    output_path: str = "preprocessed_theorems.jsonl",
    limit: int | None = None,
    local_lean_file: str | None = None,
):
    """
    Main preprocessing pipeline.

    Args:
        raw_theorems_path: Path to raw_theorems.jsonl from Step 1
        mathlib_path: Path to Mathlib4 project
        output_path: Where to save preprocessed data
        limit: Process only first N theorems (for testing)
        local_lean_file: Optional local .lean file to elaborate in-memory first
    """
    from .data_extraction import is_auto_generated_or_private, is_prop_type
    
    log.info("Loading theorems...")
    theorems = []
    with open(raw_theorems_path, encoding="utf-8") as f:
        for i, line in enumerate(f):
            if limit and len(theorems) >= limit:
                break
            rec = json.loads(line)
            name = rec.get("name", "")
            type_pp = rec.get("type") or rec.get("type_pp", "")
            if is_auto_generated_or_private(name):
                continue
            if not is_prop_type(type_pp):
                continue
            theorems.append(rec)

    # Choose base import: fast preloaded Mathlib.Data.Nat.Basic for local file, or Mathlib for general Mathlib4
    lean_import = "Mathlib"
    log.info(f"Loaded {len(theorems)} theorems. Starting Pantograph server (import: {lean_import})...")

    server = None
    try:
        server = await Server.create(
            imports=[lean_import],
            project_path=mathlib_path,
            timeout=300,
            core_options=["pp.proofs=true", "pp.maxSteps=100000"],
        )

        if local_lean_file:
            log.info(f"Elaborating local Lean file in preprocessor: {local_lean_file}...")
            result = await server.run_async("frontend.process", {
                "fileName": str(Path(local_lean_file).resolve()),
                "readHeader": False,
                "inheritEnv": True,
                "newConstants": True
            })
            if "error" in result:
                raise ValueError(f"Failed to elaborate file {local_lean_file}: {result['desc']}")

        preprocessor = ProofPreprocessor(server)
        await preprocessor.preprocess_batch(theorems, output_path)

    finally:
        if server and server.proc:
            try:
                server.proc.terminate()
                await asyncio.wait_for(server.proc.wait(), timeout=2.0)
            except Exception:
                try:
                    server.proc.kill()
                    await server.proc.wait()
                except Exception:
                    pass


if __name__ == "__main__":
    # Resolve the local mathlib4 and NazrinTest.lean paths dynamically
    workspace_root = Path(__file__).parent.parent
    MATHLIB_PATH = workspace_root / "mathlib4"
    test_file = workspace_root / "NazrinTest.lean"
    
    local_file_str = str(test_file) if test_file.exists() else None

    asyncio.run(
        run_preprocessing(
            raw_theorems_path="raw_theorems.jsonl",
            mathlib_path=str(MATHLIB_PATH),
            local_lean_file=local_file_str,
        )
    )