"""
Step 1: Data Extraction from Mathlib using PyPantograph

What this does:
  - Connects to Lean via a Pantograph server with Mathlib loaded
  - Retrieves the complete list of all theorem names in Mathlib
  - For each theorem, fetches its type (the statement) and its proof term
    (the kernel-level expression that IS the proof)
  - Saves everything to a JSONL file, one record per theorem

What you need installed:
  - PyPantograph: uv add git+https://github.com/stanford-centaur/PyPantograph
  - A local Mathlib4 checkout with prebuilt .olean files
"""

import asyncio
import json
import logging
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).parent.parent / "PyPantograph"))

from pantograph.server import Server

logging.basicConfig(level=logging.INFO, format="%(levelname)s | %(message)s")
log = logging.getLogger(__name__)



# Propositional operators that appear in theorem statements.
# Definitions/instances do not contain these between terms.
_PROP_SYMBOLS = frozenset({
    '=', '↔', '∧', '∨', '¬', '≤', '<', '≥', '>',
    '∈', '∉', '⊆', '⊂', '⊇', '⊃', '∣', '≡', '≠', '≈', '~'
})


def is_auto_generated_or_private(name: str) -> bool:
    """Return True if name is a private, compiler-internal, or auto-generated symbol."""
    if name.startswith("_private."):
        return True
    # Escaped numeric namespace components like «0» appear in atomizer output
    # but the raw name contains a bare digit component (e.g., '.0.')
    import re
    if re.search(r'(?<![\w])\d+(?![\w])', name.replace('«', '').replace('»', '')):
        # A component that is purely numeric → auto-generated
        for part in name.split('.'):
            stripped = part.strip('«»')
            if stripped.isdigit():
                return True
    patterns = [
        ".match_", "._f", "._sunfold", "._proof_",
        "._simp_", "._eq_", ".loop", ".go",
        ".splitter",          # auto-generated splitter helpers
        ".impl",              # implementation helpers
        "_unsafe_rec",       # unsafe recursion helpers
        "_mut_rec",          # mutual recursion helpers
    ]
    for s in patterns:
        if s in name:
            return True
    return False


def is_theorem_type(type_pp: str) -> bool:
    """
    Return True if type_pp is a theorem statement (a Prop).

    A theorem's pretty-printed type contains propositional content:
        '∀ (n m : ℕ), n + m = m + n'   ← contains '='
        '∀ (l : List α), l.length ≥ 0'  ← contains '≥'
        'P ↔ Q'                          ← contains '↔'

    A predicate/relation DEFINITION has a type like:
        'List α → Prop'                  ← NO propositional operators
        '{α} → [Preorder α] → α → α → Prop'

    These look similar but are fundamentally different: the definition type
    ends in Prop but contains no propositional content between terms.
    Checking for propositional operator symbols is the correct discriminator.
    """
    if not type_pp:
        return False
    t = type_pp.strip()
    if t in ("Prop", "True", "False"):
        return True
    return any(sym in t for sym in _PROP_SYMBOLS)


# Keep old name as alias for backward-compatibility with batch.py / preprocessing.py
is_prop_type = is_theorem_type



def _derive_import_from_prefix(module_prefix: str, mathlib_path: str) -> str:
    """
    Derive the minimal Lean import needed for a given module prefix.

    Instead of always importing all of Mathlib (which loads ~100k constants
    and can require 8-16 GB of RAM), we import only the subtree we need.

    If the prefix is a folder, we cannot import it directly, so we fall back
    to importing the root "Mathlib".
    """
    parts = module_prefix.split(".")
    rel_path = Path(*parts)
    lean_file = Path(mathlib_path) / rel_path.with_suffix(".lean")
    
    if lean_file.exists():
        return module_prefix
    
    # If the file does not exist, check if a directory exists
    lean_dir = Path(mathlib_path) / rel_path
    if lean_dir.is_dir():
        if module_prefix.startswith("Mathlib"):
            return "Mathlib"
            
    return module_prefix


def _validate_module_prefix(module_prefix: str, mathlib_path: str) -> None:
    """
    Validate that the module prefix corresponds to an actual Mathlib module.
    Raises ValueError with a helpful message if not.
    """
    if module_prefix.endswith(".lean"):
        # Local Lean file, check that it exists on disk
        if not Path(module_prefix).exists():
            raise FileNotFoundError(f"Local Lean file '{module_prefix}' does not exist.")
        return

    # "Init" is a core Lean module, not part of Mathlib
    if module_prefix == "Init" or module_prefix.startswith("Init."):
        raise ValueError(
            f"Module prefix '{module_prefix}' refers to Lean's core Init library, "
            f"not Mathlib. Use a prefix starting with 'Mathlib' instead.\n"
            f"Examples: Mathlib.Algebra, Mathlib.Data, Mathlib.Order"
        )

    # Check if it looks like a Mathlib submodule
    if module_prefix.startswith("Mathlib."):
        # Check the top-level submodule directory exists
        parts = module_prefix.split(".")
        if len(parts) >= 2:
            submodule_dir = Path(mathlib_path) / "Mathlib" / parts[1]
            submodule_file = Path(mathlib_path) / "Mathlib" / f"{parts[1]}.lean"
            if not submodule_dir.exists() and not submodule_file.exists():
                # List available modules for a helpful error
                mathlib_dir = Path(mathlib_path) / "Mathlib"
                available = []
                if mathlib_dir.exists():
                    available = sorted(d.name for d in mathlib_dir.iterdir() if d.is_dir())
                raise ValueError(
                    f"Module prefix '{module_prefix}' not found in Mathlib.\n"
                    f"'{parts[1]}' is not a Mathlib submodule.\n"
                    f"Available top-level modules: {', '.join(available[:15])}..."
                )


async def extract_all_theorems(
    mathlib_path: str,
    output_path: str = "raw_theorems.jsonl",
    module_prefix: str = "Mathlib",
    batch_size: int = 50,
    timeout: int = 1200,
):
    """
    Connect to Pantograph with Mathlib loaded, iterate over all theorem
    constants, and dump their type + proof term to a JSONL file.

    Args:
        mathlib_path:  Path to the root of your Mathlib4 project directory.
                       This directory must contain a lake-manifest.json and
                       prebuilt .olean files (run `lake build` first).
        output_path:   Where to write the extracted records.
        module_prefix: Filter constants to only those whose module name starts
                       with this prefix. "Mathlib" captures all of Mathlib.
                       Use "Mathlib.Algebra" to restrict to a subtree.
                       If it ends in ".lean", it will be processed as a local file.
        batch_size:    How many theorems to process before flushing to disk.
        timeout:       Seconds to wait for server operations (default: 1200).
    """

    # ── Validate prefix ──────────────────────────────────────────────
    _validate_module_prefix(module_prefix, mathlib_path)

    # ── Always use full Mathlib import ───────────────────────────────
    lean_import = "Mathlib"

    log.info(f"Starting Pantograph server (import: {lean_import}, timeout: {timeout}s)...")
    log.info("  This may take several minutes if loading a large Mathlib subtree.")

    # Server.create() launches a Lean process with the given module imported.
    # project_path tells Pantograph where Mathlib's lake project is,
    # so it can find the prebuilt .olean binaries.
    server = None
    try:
        server = await Server.create(
            imports=[lean_import],         # Load only what we need
            project_path=mathlib_path,     # Path to the Mathlib4 project root
            timeout=timeout,               # Allow longer operations on Mathlib (Windows can be slow)
            options={"pp.all": False},     # Pretty-print in normal mode, not verbose
            core_options=["pp.proofs=true", "pp.maxSteps=100000"],
        )

        log.info("Server ready. Fetching theorem catalog...")

        if module_prefix.endswith(".lean"):
            log.info(f"Elaborating local Lean file: {module_prefix}...")
            result = await server.run_async("frontend.process", {
                "fileName": str(Path(module_prefix).resolve()),
                "readHeader": False,
                "inheritEnv": True,
                "newConstants": True
            })
            if "error" in result:
                raise ValueError(f"Failed to elaborate file {module_prefix}: {result['desc']}")

            # Collect newConstants from the compilation units
            all_names = []
            for unit in result.get("units", []):
                new_consts = unit.get("newConstants") or unit.get("newConstants?")
                if new_consts:
                    all_names.extend(new_consts)

            log.info(f"Found {len(all_names)} constants in elaborated file.")
        else:
            # env_catalog() returns the names of all constants in the environment
            # that belong to modules starting with `module_prefix`.
            # For Mathlib this can be 100,000+ names — constants, definitions,
            # instances, and theorems all mixed together.
            all_names: list[str] = await server.env_catalog_async(
                module_prefix=module_prefix
            )
            # Strip the 1-character type prefix (e.g. 't', 'd', 'a') added by env_catalog
            all_names = [n[1:] for n in all_names]
            log.info(f"Found {len(all_names)} constants in {module_prefix}.")

        # We write incrementally so a crash doesn't lose everything.
        output_file = Path(output_path)
        # Clear the file first if we are writing a new local extraction
        if module_prefix.endswith(".lean"):
            output_file.unlink(missing_ok=True)

        n_written = 0
        n_skipped = 0
        buffer = []

        for i, name in enumerate(all_names):
            if is_auto_generated_or_private(name):
                n_skipped += 1
                continue

            if i % 1000 == 0:
                log.info(f"Processing {i}/{len(all_names)} | written={n_written} skipped={n_skipped}")

            try:
                # env_inspect() is the core call.
                # It returns a dict with:
                #   "type"  -> {"pp": <string>}   — the pretty-printed TYPE of the constant
                #   "value" -> {"pp": <string>}   — the pretty-printed VALUE (proof term)
                # print_value=True is essential: without it you don't get the proof term.
                # print_dependency=True adds a list of constants this proof refers to.
                info = await server.env_inspect_async(
                    name,
                    print_value=True,
                    print_dependency=True,
                )
            except Exception as e:
                # Some constants (axioms, opaque defs) may not have accessible values.
                log.info(f"Skipping {name} due to Exception: {e}")
                n_skipped += 1
                continue

            # Filter: we only want theorems (is_theorem=True) or at minimum
            # things that have a value (proof term). Definitions are excluded
            # because they don't produce proof obligations.
            if info.get("isUnsafe", False):
                # Unsafe definitions use axioms we want to avoid
                log.info(f"Skipping {name} because it is marked as unsafe (isUnsafe=True)")
                n_skipped += 1
                continue

            value_info = info.get("value")
            type_info = info.get("type")
            type_pp = type_info["pp"] if type_info else None

            if value_info is None:
                # Axioms and opaque constants have no value (proof body).
                # We can't atomize them so we skip.
                log.info(f"Skipping {name} because value_info is None. Full info: {info}")
                n_skipped += 1
                continue

            # Only keep records where type is Prop or maps to Prop
            if not is_prop_type(type_pp):
                n_skipped += 1
                continue

            record = {
                "name": name,
                # The theorem statement as a human-readable string.
                # Example: "∀ (n m : ℕ), n + m = m + n"
                "type_pp": type_info["pp"] if type_info else None,

                # The proof term as a pretty-printed string.
                # This is NOT the tactic script. It is the lambda/apply/etc.
                # expression that Lean's kernel verified.
                # Example: "fun n m => Nat.rec (fun m => ...) ..."
                # Atomization will work on this expression structurally.
                "value_pp": value_info["pp"],

                # The list of constants this proof depends on.
                # Useful for premise selection later.
                # Example: ["Nat.rec", "Nat.add_zero", "Nat.succ_add"]
                "dependencies": info.get("valueDependency") or [],
            }

            buffer.append(record)

            # Flush to disk every `batch_size` records
            if len(buffer) >= batch_size:
                _flush(buffer, output_file)
                n_written += len(buffer)
                buffer.clear()

        # Flush remaining
        if buffer:
            _flush(buffer, output_file)
            n_written += len(buffer)

        log.info(f"Done. Written: {n_written} | Skipped: {n_skipped}")
        return output_path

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



def _flush(records: list[dict], path: Path):
    """Append a batch of records to a JSONL file."""
    with open(path, "a", encoding="utf-8") as f:
        for record in records:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    # Resolve the local mathlib4 and NazrinTest.lean paths dynamically
    workspace_root = Path(__file__).parent.parent
    MATHLIB_PATH = workspace_root / "mathlib4"
    test_file = workspace_root / "NazrinTest.lean"

    asyncio.run(
        extract_all_theorems(
            mathlib_path=str(MATHLIB_PATH),
            output_path="raw_theorems.jsonl",
            module_prefix=str(test_file),
        )
    )
