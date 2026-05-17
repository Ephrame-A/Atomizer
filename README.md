# Nazrin Lean 4 Proof Atomization Framework

An advanced framework designed to convert complex Lean 4 proof terms into granular, kernel-verified, interactive tactic traces suitable for Graph Neural Network (GNN) and language model training.

By navigating the abstract syntax trees (AST) of preprocessed proof expressions and interacting with the **Pantograph** Lean 4 server, this system reconstructs complete, step-by-step tactile proofs while validating every single transition directly against the Lean kernel.

---

## 🛠️ Implementation Details

The core of the atomization pipeline is a robust, Python-based traversal engine that maps raw Lean proof terms back into interactive tactics.

### 1. Proof Traversal (The Transposing Loop)
The `core.py` module implements a Depth-First Search (DFS) over the AST of the preprocessed proof expression. As it visits nodes (e.g., `lam`, `app`), it consults `rules.py` to translate these structural constructs into human-readable, interactive tactics (`intro`, `apply`, `exact`, `rfl`, `simp`, etc.). 

### 2. Live Prover State Synchronization
A critical challenge in proof reconstruction is managing multi-goal states (e.g., after an `induction` or `cases` tactic). Instead of relying on static goal snapshots, the atomizer maintains a dynamic `current_state` that continuously synchronizes with the live Pantograph REPL. The system ensures that the `active_goal` being processed in the AST exactly matches the top-most goal in Lean's internal state.

### 3. LIFO Goal Stack Ordering
When a tactic generates multiple subgoals (such as the base case and inductive step of `Nat.recAux`), Lean expects them to be solved sequentially. To mirror this, when the atomizer decomposes a multi-branch node, it injects the resulting sub-expressions into its pending work queue (`deque`) in **reverse (LIFO) order**. This guarantees that the leftmost branch (e.g., the zero case) is popped and solved first, keeping the Python traversal perfectly aligned with Lean's interactive prover state.

### 4. Advanced Binders & Contradictions
* **Negation Handling:** The binder logic explicitly detects negation operators (`Not`, `¬`, `≠`, `~`) when processing lambda (`lam`) nodes. This ensures that hypotheses expressing negations are cleanly introduced into the context via `intro h` rather than being skipped or misclassified.
* **Contradiction Solver:** When the AST traversal encounters empty-type eliminators like `False.elim`, `False.rec`, or `absurd`, the system emits a single `contradiction` tactic, instantly closing the absurd branch.

### 5. AST Blocklist & Trace Purity
To guarantee that the generated dataset is pristine and free of corrupt or partial traces, the framework employs a recursive upfront scanner (`ast_contains_skip_head`). Before atomization begins, the AST is checked for complex, unimplemented structural constructors (such as `And.casesOn`, `Or.casesOn`, `Iff.mpr`). If these are detected, the theorem is cleanly marked as `"skipped": true`.

### 6. Simplifier Normalization
The preprocessing phase handles simplifier internal proofs (`of_eq_true`, `Eq.trans`, etc.), allowing the atomizer to gracefully emit high-level `simp` steps instead of decomposing low-level equivalence scaffolding.

---

## ⚙️ Setup & Installation

### 1. Prerequisites
Ensure you have the following installed on your system:
* **Lean 4** (installed via `elan`)
* **Python 3.10+** (with `asyncio` support)
* **Lake** (Lean's package manager)

### 2. Dependency Setup
Build the PyPantograph REPL server executable and your target Lean project (e.g., Mathlib4):
```bash
# Build Pantograph REPL
cd PyPantograph
lake build

# Navigate back and verify your target Lean library setup (e.g., mathlib4)
cd ../mathlib4
lake build
```

---

## 🏃 How to Run the Pipeline

Execute the full automated end-to-end extraction, preprocessing, and atomization pipeline. 

The framework is module-agnostic. You can run it on *any* valid Lean module present in your specified environment, not just test files.

```bash
python pipeline.py \
  --mathlib-path ../mathlib4 \
  --module-prefix Your.Module.Name \
  --output-dir output
```

*Note: Run this command from within the `atomization` directory. Ensure the `--mathlib-path` points to a valid Lean project with a `lakefile.lean`, and `--module-prefix` is the Lean module you wish to atomize (e.g., `Init.Data.Nat.Basic`, `test_auxiliary.lean`, etc.).*

### Command Line Options:
* `--mathlib-path`: Path to the Lean project directory (e.g., `mathlib4`) containing `lakefile.lean`.
* `--module-prefix`: Name of the `.lean` module to elaborate and process.
* `--output-dir`: Output directory to write raw, preprocessed, and atomized dataset JSONL files.

---

## 📊 Output Dataset Formats

All generated outputs are recorded as line-delimited JSON (`JSONL`):

### 1. Raw Theorems (`raw_theorems.jsonl`)
Contains raw constants, type signatures, and extracted dependency names.

### 2. Preprocessed Theorems (`preprocessed_theorems.jsonl`)
Stores preprocessed expression values alongside their parsed abstract syntax tree (AST) structures.

### 3. Atomized Traces (`atomized_traces.jsonl`)
Stores the finalized step-by-step proving trace. Example:
```json
{
  "name": "my_succ_ne_zero",
  "success": true,
  "skipped": false,
  "total_steps": 3,
  "trace": [
    {"goal_id": "_uniq.36", "goal_target": "∀ (n : ℕ), n.succ ≠ 0", "tactic": "intro n"},
    {"goal_id": "_uniq.38", "goal_target": "n.succ ≠ 0", "tactic": "intro h"},
    {"goal_id": "_uniq.41", "goal_target": "False", "tactic": "contradiction"}
  ]
}
```

---

## 📂 Project Structure

```
atomization/
├── core.py           # Core transposing proof loop and live state manager
├── rules.py          # Constructor-to-tactic mapping and binder resolvers
├── preprocessing.py  # Metaprogramming and equation preprocessors
├── data_extraction.py# Theorem catalog extractor
├── batch.py          # Pipeline batch runner
├── pipeline.py       # Main CLI pipeline coordinator
├── graph.py          # Dependency graphing utilities
├── .gitignore        # Local python gitignore
└── README.md         # Framework implementation explainer
```

---

## ⚖️ License

This project is open-source and available under the terms of the MIT License.
