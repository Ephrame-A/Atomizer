"""
Thin backward-compatibility redirect for atomizer.py.
Forwards all calls directly to the new modular package under the atomization/ directory.
"""
import sys
import asyncio
from pathlib import Path

# Add workspace and PyPantograph paths
sys.path.insert(0, str(Path(__file__).parent / "PyPantograph"))
sys.path.insert(0, str(Path(__file__).parent))

from atomization.core import (
    PendingGoal,
    AtomizationResult,
    atomize_theorem,
)
from atomization.rules import (
    AtomicStep,
    constructor_to_tactic,
)
from atomization.batch import atomize_batch

if __name__ == "__main__":
    MATHLIB_PATH = "mathlib4"
    
    asyncio.run(
        atomize_batch(
            mathlib_path=MATHLIB_PATH,
            input_file="preprocessed_theorems.jsonl",
            output_file="atomized_traces.jsonl",
            limit=5,
        )
    )
