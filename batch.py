import json
import logging
from pathlib import Path
from pantograph.server import Server
from .core import atomize_theorem
from .data_extraction import is_auto_generated_or_private, is_prop_type

log = logging.getLogger(__name__)

async def atomize_batch(
    mathlib_path: str,
    input_file: str = "preprocessed_theorems.jsonl",
    output_file: str = "atomized_traces.jsonl",
    limit: int | None = None,
    local_lean_file: str | None = None,
):
    """
    Atomize a batch of theorems and save their traces.
    """
    lean_import = "Mathlib"
    log.info(f"Starting Pantograph server (import: {lean_import})...")
    server = await Server.create(
        imports=[lean_import],
        project_path=mathlib_path,
        timeout=300,
        core_options=["pp.proofs=true", "pp.maxSteps=100000"],
    )
    log.info("Server ready.")

    if local_lean_file:
        log.info(f"Elaborating local Lean file in atomizer: {local_lean_file}...")
        result = await server.run_async("frontend.process", {
            "fileName": str(Path(local_lean_file).resolve()),
            "readHeader": False,
            "inheritEnv": True,
            "newConstants": True
        })
        if "error" in result:
            raise ValueError(f"Failed to elaborate file {local_lean_file}: {result['desc']}")

    input_path = Path(input_file)
    output_path = Path(output_file)
    output_path.write_text("", encoding="utf-8")

    theorems = []
    with open(input_path, encoding="utf-8") as f:
        for line in f:
            rec = json.loads(line)
            if rec.get("success", True):  # Skip preprocessing failures
                name = rec.get("name", "")
                type_pp = rec.get("type") or rec.get("type_pp", "")
                if is_auto_generated_or_private(name):
                    continue
                if not is_prop_type(type_pp):
                    continue
                theorems.append(rec)

    if limit:
        theorems = theorems[:limit]

    log.info(f"Atomizing {len(theorems)} theorems...")

    n_success = 0
    n_failed = 0
    n_skipped = 0
    total_steps = 0

    for i, thm in enumerate(theorems):
        name = thm["name"]

        if i % 50 == 0:
            log.info(
                f"Progress: {i}/{len(theorems)} | "
                f"success={n_success} failed={n_failed} skipped={n_skipped} "
                f"avg_steps={total_steps / max(n_success, 1):.1f}"
            )

        result = await atomize_theorem(server, thm)

        if result.success:
            n_success += 1
            total_steps += result.total_steps
        elif getattr(result, "skipped", False):
            n_skipped += 1
        else:
            n_failed += 1

        record = {
            "name": name,
            "success": result.success,
            "error": result.error,
            "skipped": getattr(result, "skipped", False),
            "skip_reason": getattr(result, "skip_reason", None),
            "total_steps": result.total_steps,
            "max_cross_section": result.max_cross_section,
            "trace": [
                {
                    "goal_id": s.goal_id,
                    "goal_target": s.goal_target,
                    "goal_context": s.goal_context,
                    "tactic": s.tactic,
                }
                for s in result.trace
            ],
        }

        with open(output_path, "a", encoding="utf-8") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")

        if i % 100 == 0:
            await server.gc_async()

    log.info(
        f"Done. Success: {n_success}/{len(theorems)} "
        f"({100 * n_success / max(len(theorems), 1):.1f}%) | "
        f"Failed: {n_failed} | Skipped: {n_skipped}"
    )
