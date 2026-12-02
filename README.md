# Nonogram solver

Entry for make.fun `nonogram-solver-01-run-20261202` — one program answers 10
nonogram instances in a single run (Node 22, no dependencies, deterministic).

## Method

- **Exact per-line deduction**: forward/backward placement DP with prefix sums,
  plus a difference-array coverage pass, propagated to a fixed point.
- **Full probing**: every unknown cell is tried both ways; contradictions and
  shared conclusions are folded back in.
- **Depth-first search** branching on the first unknown cell of the line with
  the fewest unknowns. Probing runs at the root and at any search node with at
  most 900 unknown cells.
- **Deterministic budgets only** (counts of line solves, never the wall clock),
  so two executions on the same input write identical bytes.

## Practice-set result (kit's own scorer)

**600,000** vs the house baseline `line-guess 1.0.0` at **200,000** — 6 of 10
instances solved (1,000,000 each); the four 60–70-side instances return valid
partial grids worth 0 points. Full practice set runs in ~16.7 s of the 60 s
wall budget.

## Usage

```
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Reads `<input>/<id>/puzzle.txt` for `i001`–`i010`, writes
`<output>/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
