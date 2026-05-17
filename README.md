# Nazrin Lean 4 Proof Atomizer (ATP Helper)

This is a handy helper tool for Automated Theorem Proving (ATP). It takes complex Lean 4 proof terms and chops them down into neat, step-by-step interactive tactic traces. These traces are perfect for training Graph Neural Networks (GNNs) or language models!

It works by walking through the abstract syntax tree (AST) of preprocessed proof expressions and talking to the **Pantograph** Lean 4 server. This allows us to rebuild a complete, step-by-step proof while letting the Lean kernel double-check every single transition as we go.

---

## 🛠️ How It Works Under the Hood

The whole thing runs on a neat Python traversal engine that maps raw Lean proof terms back to active, interactive tactics. Here are the core details:

### 1. Proof Traversal (The Transposing Loop)
Inside `core.py`, the code runs a Depth-First Search (DFS) over the preprocessed proof AST. As it visits nodes (like `lam` or `app`), it asks `rules.py` how to translate these structural pieces into tactics you would actually type (like `intro`, `apply`, `exact`, `rfl`, `simp`, etc.).

### 2. Live Prover State Synchronization
Proving can get messy when you have multiple active subgoals (like after using `induction`). To keep things straight, the atomizer tracks a live `current_state` that continuously talks to the Pantograph REPL. This guarantees the goal we're trying to solve in Python always matches Lean's active goal.

### 3. LIFO Goal Stack Ordering
When a tactic creates multiple subgoals (like the zero and successor cases for `Nat.recAux`), Lean expects us to solve them in order. The atomizer handles this by putting new sub-goals into its pending queue in **reverse (LIFO) order**. This ensures the leftmost branch gets popped and solved first, keeping everything perfectly synchronized with Lean.

### 4. Binders & Contradictions
* **Negation Binders:** The binder logic checks for negation operators (`Not`, `¬`, `≠`, `~`) when dealing with `lam` (lambda) nodes. This makes sure that negation hypotheses are introduced cleanly via `intro h`.
* **Contradiction Solver:** When the traversal hits empty-type eliminators like `False.elim` or `absurd`, it just emits a single, simple `contradiction` tactic to close the branch immediately.

### 5. AST Blocklist & Skipping
To make sure our training dataset stays clean, we run a quick scan (`ast_contains_skip_head`) over the AST before atomizing. If a theorem uses complex constructs we haven't implemented yet (like `And.casesOn` or `Iff.mpr`), we cleanly skip it (`"skipped": true`) instead of outputting a broken, partial trace.

### 6. Simp Auxiliaries Normalization
We pre-process proof terms to clean up internal simplifier proofs (`of_eq_true`, `Eq.trans`, etc.). This lets the atomizer emit high-level `simp` steps instead of getting bogged down in low-level equivalence details.

---

## ⚙️ Quick Setup

> [!IMPORTANT]
> **Crucial Dependency Note:** You **must** use the custom fork of `PyPantograph` (clone it from [https://github.com/Ephrame-A/PyPantograph](https://github.com/Ephrame-A/PyPantograph)). It has a custom Lean extension that preprocesses theorem and extracts de Bruijn indices (`bvarIdx?`) from bound variables. The Python atomizer relies on this metadata to map variables correctly—if you use the standard upstream `PyPantograph`, the atomizer won't be able to resolve bound variables and will break!

### 1. Prerequisites
You'll need:
* **Lean 4** (via `elan`)
* **Python 3.10+** (with `asyncio`)
* **Lake** (Lean's package manager)

### 2. Building Dependencies
Build the Pantograph REPL server executable and your target Lean library:
```bash
# Build Pantograph REPL
cd PyPantograph
lake build

# Go back and build your target Lean project (e.g. mathlib4)
cd ../mathlib4
lake build
```

---

## 🏃 How to Run the Pipeline

You can run the end-to-end extraction, preprocessing, and atomization pipeline on **any** valid Lean module in your project environment!

Run this command from inside the `atomization` directory:
```bash
python pipeline.py \
  --mathlib-path ../mathlib4 \
  --module-prefix Your.Module.Name \
  --output-dir output
```

### Options:
* `--mathlib-path`: Path to the Lean project directory containing your `lakefile.lean`.
* `--module-prefix`: Name of the `.lean` module you want to process (e.g. `Init.Data.Nat.Basic`, `test_auxiliary.lean`, etc.).
* `--output-dir`: Where to save the output JSONL files.

---

## 📊 Outputs

The pipeline produces line-delimited JSON (`JSONL`) files in your output directory:

* **`raw_theorems.jsonl`**: The raw constants, type signatures, and dependencies.
* **`preprocessed_theorems.jsonl`**: Preprocessed expressions and their parsed AST structures.
* **`atomized_traces.jsonl`**: The final step-by-step proving traces. Here's a quick example:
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

## 📂 File Explanations

Here is a quick guide to what each file in this folder does:

* **`core.py`**: The main atomizer loop. Walks the proof AST using DFS, manages active goals in a LIFO queue, and syncs states with the Pantograph server.
* **`rules.py`**: Maps Lean's internal term constructors (like `And.intro` or `Nat.recAux`) into interactive tactics. Handles binders, negations, and contradiction solvers.
* **`preprocessing.py`**: Interacts with Pantograph to unfold equations, expand simp auxiliaries, and output a pre-elaborated JSON representation of the proof term.
* **`data_extraction.py`**: Scans the Lean environment to extract a catalog of all theorem constants, their types, values, and dependencies.
* **`pipeline.py`**: The CLI entry point that ties everything together. Runs the extraction, preprocessing, and atomization steps in sequence.
* **`batch.py`**: Runs the atomizer over a batch of theorems in parallel, handling worker limits and timeouts.
* **`graph.py`**: Help organize goals by dependency so we solve successors before predecessors.
* **`.gitignore`**: Ignores caches, compiled python objects, and run output files.
* **`__init__.py`**: Exposes everything cleanly as a unified Python package namespace.

---
