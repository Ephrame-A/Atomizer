import asyncio
import sys
import logging
import re
import json
from pathlib import Path

# Fix Windows console UTF-8 encoding issues
if sys.platform == "win32":
    import io
    sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding="utf-8")
    sys.stderr = io.TextIOWrapper(sys.stderr.buffer, encoding="utf-8")

# Add PyPantograph to path
sys.path.insert(0, str(Path(__file__).parent.parent / "PyPantograph"))
from pantograph.server import Server


logging.basicConfig(level=logging.INFO, format="%(levelname)s | %(message)s")
log = logging.getLogger("NazrinSandbox")

async def preprocess_sandbox():
    workspace_root = Path(__file__).parent.parent
    mathlib_path = workspace_root / "mathlib4"
    temp_file = workspace_root / "temp_compile.lean"

    print("=" * 75)
    print("           Nazrin Dynamic Lean 4 Preprocessor Sandbox")
    print("=" * 75)
    print("Paste or type any Lean 'def' block below. ")
    print("To compile and preprocess, press Enter on a blank line.")
    print("To exit the sandbox, type 'exit' or 'quit' as a single line.")
    print("=" * 75)

    # 1. Start Server
    log.info("Launching Pantograph server with Mathlib preloaded...")
    server = None
    try:
        server = await Server.create(
            imports=["Mathlib.Data.Nat.Basic"],
            project_path=str(mathlib_path),
            timeout=300,
        )
        log.info("Server ready!")

        # 2. Interactive Loop
        while True:
            print("\nEnter your Lean 'def' block (empty line to submit):")
            lines = []
            try:
                while True:
                    line = input().rstrip()
                    if not line:
                        break
                    lines.append(line)
            except (KeyboardInterrupt, EOFError):
                break

            user_code = "\n".join(lines).strip()
            if not user_code:
                continue

            if user_code.lower() in ("exit", "quit", "q"):
                break

            # Use regex to parse definition name
            match = re.search(r"def\s+([a-zA-Z0-9_\.\']+)\b", user_code)
            if not match:
                print("Error: Could not parse definition name from your code.")
                print("Make sure it starts with 'def <name>' (e.g., 'def test_nil_append ...')")
                continue

            target_name = match.group(1)
            print(f"\nDynamically compiling and preprocessing '{target_name}'...")

            # Write to temporary compilation sandbox
            temp_file.write_text(user_code, encoding="utf-8")

            try:
                # Compile dynamically in Lean
                result = await server.run_async("frontend.process", {
                    "fileName": str(temp_file.resolve()),
                    "readHeader": False,
                    "inheritEnv": True,
                    "newConstants": True
                })

                if "error" in result:
                    print(f"Lean Compilation Error:\n  {result.get('desc')}")
                    continue

                # Inspect raw value
                try:
                    raw_info = await server.env_inspect_async(target_name, print_value=True)
                    raw_proof = raw_info.get("value", {}).get("pp", "No value")
                    raw_type = raw_info.get("type", {}).get("pp", "No type")
                except Exception as e:
                    print(f"Error inspecting compiled definition '{target_name}': {e}")
                    continue

                # Run preprocessor
                try:
                    prep_result = await server.run_async("expr.preprocess", {"name": target_name})
                    if "error" in prep_result:
                        print(f"Preprocess Error:\n  {prep_result.get('desc')}")
                        continue
                    prep_proof = prep_result["expr"]
                    # 'ast' comes from Lean as a JSON *string* (ast : String),
                    # so we must json.loads() it to get the actual dict.
                    ast_raw = prep_result.get("ast", None)
                    if ast_raw is None:
                        print(f"WARNING: 'ast' field missing from result. "
                              f"Binary may be stale. Run `lake build` in PyPantograph/src.")
                        print(f"  Full result keys: {list(prep_result.keys())}")
                        ast_data = {}
                    elif isinstance(ast_raw, str):
                        try:
                            ast_data = json.loads(ast_raw)
                        except json.JSONDecodeError as je:
                            print(f"WARNING: Could not parse ast JSON string: {je}")
                            print(f"  Raw ast string (first 200 chars): {ast_raw[:200]}")
                            ast_data = {}
                    else:
                        # Already a dict (shouldn't happen but handle gracefully)
                        ast_data = ast_raw
                except Exception as e:
                    print(f"Error running preprocessor: {e}")
                    continue

                # Print comparison
                raw_formatted = raw_proof.replace('\n', '\n  ')
                prep_formatted = prep_proof.replace('\n', '\n  ')
                ast_formatted = json.dumps(ast_data, indent=2).replace('\n', '\n  ')

                print("\n" + "-" * 60)
                print(f"Theorem Statement:")
                print(f"  {raw_type}")
                print("-" * 60)
                print("RAW PROOF TERM (Before Preprocessing):")
                print(f"  {raw_formatted}")
                print("-" * 60)
                print("PREPROCESSED PROOF TERM (After Preprocessing):")
                print(f"  {prep_formatted}")
                print("-" * 60)
                print("NEW: FULL JSON AST EXPORT:")
                print(f"  {ast_formatted}")
                print("-" * 60 + "\n")

            finally:
                # Clean up temporary compilation file immediately
                temp_file.unlink(missing_ok=True)

    finally:
        if server and server.proc:
            log.info("Cleaning up Pantograph server...")
            try:
                server.proc.terminate()
                await asyncio.wait_for(server.proc.wait(), timeout=2.0)
            except Exception:
                try:
                    server.proc.kill()
                    await server.proc.wait()
                except Exception:
                    pass
    print("\nGoodbye!")

if __name__ == "__main__":
    asyncio.run(preprocess_sandbox())
