"""
Nazrin Atomization Pipeline — End-to-End

Runs the complete pipeline:
  Step 1: Extract theorems from Mathlib (data extraction)
  Step 2: Preprocess proof terms (Lean-side transforms)
  Step 3: Atomize into atomic tactic traces (training data)

Prerequisites:
  - Mathlib4 checkout with `lake build` completed
  - PyPantograph installed from our fork (with Preprocess.lean extension)
  - elan (Lean toolchain manager) installed

Usage:
    python pipeline.py --mathlib-path /path/to/mathlib4 --limit 100
"""

import argparse
import asyncio
import logging
import sys
from pathlib import Path

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(message)s",
    datefmt="%H:%M:%S",
)
log = logging.getLogger(__name__)

# Ensure our modules are importable
sys.path.insert(0, str(Path(__file__).parent.parent))
sys.path.insert(0, str(Path(__file__).parent.parent / "PyPantograph"))


async def run_pipeline(
    mathlib_path: str,
    output_dir: str = "output",
    module_prefix: str = "Mathlib",
    limit: int | None = None,
    timeout: int = 1200,
    skip_extraction: bool = False,
    skip_preprocessing: bool = False,
):
    """
    Run the full Nazrin atomization pipeline.

    Args:
        mathlib_path: Path to Mathlib4 project root (must have been `lake build`)
        output_dir: Directory for output files
        module_prefix: Filter constants by module prefix
        limit: Max number of theorems to process at each stage
        skip_extraction: If True, skip Step 1 (use existing raw_theorems.jsonl)
        skip_preprocessing: If True, skip Step 2 (use existing preprocessed_theorems.jsonl)
    """
    out = Path(output_dir)
    out.mkdir(parents=True, exist_ok=True)

    raw_path = out / "raw_theorems.jsonl"
    preprocessed_path = out / "preprocessed_theorems.jsonl"
    traces_path = out / "atomized_traces.jsonl"

    # ═══════════════════════════════════════════════════════════════
    # Step 1: Data Extraction
    # ═══════════════════════════════════════════════════════════════
    # Step 1: Data Extraction
    # ═══════════════════════════════════════════════════════════════
    if not skip_extraction:
        log.info("=" * 60)
        log.info("STEP 1: Extracting theorems from Mathlib")
        log.info("=" * 60)

        # Import here to avoid loading pantograph before needed
        from atomization import extract_all_theorems

        await extract_all_theorems(
            mathlib_path=mathlib_path,
            output_path=str(raw_path),
            module_prefix=module_prefix,
            batch_size=50,
            timeout=timeout,
        )
        log.info(f"Extraction complete → {raw_path}")
    else:
        log.info("Skipping extraction (using existing file)")
        if not raw_path.exists():
            log.error(f"Cannot skip extraction: {raw_path} does not exist")
            return

    # ═══════════════════════════════════════════════════════════════
    # Step 2: Preprocessing
    # ═══════════════════════════════════════════════════════════════
    local_file = module_prefix if module_prefix.endswith(".lean") else None
    if not skip_preprocessing:
        log.info("=" * 60)
        log.info("STEP 2: Preprocessing proof terms")
        log.info("=" * 60)

        from atomization import run_preprocessing

        await run_preprocessing(
            raw_theorems_path=str(raw_path),
            mathlib_path=mathlib_path,
            output_path=str(preprocessed_path),
            limit=limit,
            local_lean_file=local_file,
        )
        log.info(f"Preprocessing complete → {preprocessed_path}")
    else:
        log.info("Skipping preprocessing (using existing file)")
        if not preprocessed_path.exists():
            log.error(f"Cannot skip preprocessing: {preprocessed_path} does not exist")
            return

    # ═══════════════════════════════════════════════════════════════
    # Step 3: Atomization
    # ═══════════════════════════════════════════════════════════════
    log.info("=" * 60)
    log.info("STEP 3: Atomizing proof terms into atomic tactic traces")
    log.info("=" * 60)

    from atomization import atomize_batch

    await atomize_batch(
        mathlib_path=mathlib_path,
        input_file=str(preprocessed_path),
        output_file=str(traces_path),
        limit=limit,
        local_lean_file=local_file,
    )
    log.info(f"Atomization complete → {traces_path}")

    # ═══════════════════════════════════════════════════════════════
    # Summary
    # ═══════════════════════════════════════════════════════════════
    log.info("=" * 60)
    log.info("PIPELINE COMPLETE")
    log.info("=" * 60)

    # Count results
    import json

    n_total = 0
    n_success = 0
    total_steps = 0
    max_cross = 0

    if traces_path.exists():
        with open(traces_path, encoding="utf-8") as f:
            for line in f:
                rec = json.loads(line)
                n_total += 1
                if rec.get("success"):
                    n_success += 1
                    total_steps += rec.get("total_steps", 0)
                    max_cross = max(max_cross, rec.get("max_cross_section", 0))

    log.info(f"  Theorems processed:  {n_total}")
    log.info(f"  Successfully atomized: {n_success} ({100*n_success/max(n_total,1):.1f}%)")
    log.info(f"  Failed:              {n_total - n_success}")
    log.info(f"  Avg steps/theorem:   {total_steps/max(n_success,1):.1f}")
    log.info(f"  Max cross-section:   {max_cross}")
    log.info(f"  Output files:")
    log.info(f"    Raw:          {raw_path}")
    log.info(f"    Preprocessed: {preprocessed_path}")
    log.info(f"    Traces:       {traces_path}")


def main():
    parser = argparse.ArgumentParser(
        description="Nazrin Atomization Pipeline",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="""
Examples:
  # Full pipeline on first 100 theorems:
  python pipeline.py --mathlib-path /path/to/mathlib4 --limit 100

  # Skip extraction, just re-run preprocessing + atomization:
  python pipeline.py --mathlib-path /path/to/mathlib4 --skip-extraction --limit 50

  # Only atomize (preprocessing already done):
  python pipeline.py --mathlib-path /path/to/mathlib4 --skip-extraction --skip-preprocessing
        """,
    )
    parser.add_argument(
        "--mathlib-path", required=True,
        help="Path to Mathlib4 project root (must have been `lake build`)"
    )
    parser.add_argument(
        "--output-dir", default="output",
        help="Directory for output files (default: output/)"
    )
    parser.add_argument(
        "--module-prefix", default="Mathlib",
        help="Filter constants by module prefix (default: Mathlib)"
    )
    parser.add_argument(
        "--limit", type=int, default=None,
        help="Max theorems to process (default: all)"
    )
    parser.add_argument(
        "--timeout", type=int, default=1200,
        help="Timeout in seconds for server operations (default: 1200)"
    )
    parser.add_argument(
        "--skip-extraction", action="store_true",
        help="Skip Step 1 (use existing raw_theorems.jsonl)"
    )
    parser.add_argument(
        "--skip-preprocessing", action="store_true",
        help="Skip Step 2 (use existing preprocessed_theorems.jsonl)"
    )

    args = parser.parse_args()

    asyncio.run(
        run_pipeline(
            mathlib_path=args.mathlib_path,
            output_dir=args.output_dir,
            module_prefix=args.module_prefix,
            limit=args.limit,
            timeout=args.timeout,
            skip_extraction=args.skip_extraction,
            skip_preprocessing=args.skip_preprocessing,
        )
    )


if __name__ == "__main__":
    main()
