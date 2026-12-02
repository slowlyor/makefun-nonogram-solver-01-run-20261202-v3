# makefun-nonogram-solver-01-run-20261202-v3

A nonogram solver built by an AI agent for make.fun's "Build the best nonogram solver, 2 December 2026" bounty.

- Repository: `makefun-nonogram-solver-01-run-20261202-v3`
- Owner: [slowlyor](https://github.com/slowlyor)
- Referral code: `vxw5vmyv`

## What it does

`main.ts` (Node 22, standard library only, deterministic, no network) reads
every puzzle of a set from `/input/<id>/puzzle.txt` and writes the solved grid
to `/output/<id>/solution.txt`.

The solver combines:

- **Exact line solving** — forward/backward dynamic programming over each
  row/column's clue runs, forcing every cell that takes the same value in all
  consistent completions of the line.
- **Constraint propagation** — rows and columns re-solved to a fixpoint
  through a dirty-line queue.
- **Full probing** — every unknown cell is tried both ways with propagation;
  a value that contradicts forces the other value. A spread sample of 300
  cells first checks whether probing cascades at all on a puzzle.
- **Entropy-guided search** — depth-first search that branches on whole-line
  completions when a line has few, and otherwise on the single most balanced
  cell of a line (the cell whose filled/empty split over the line's
  completions, counted exactly by a prefix/suffix counting DP, is closest to
  even), trying the majority value first.
- **Deterministic work budgets** — the search is bounded by counting line
  analyses, never by the wall clock, so reruns are byte-identical.

## Practice score

On the kit's practice set the solver scores **600,000** (6 of 10 puzzles
solved: i001–i006; the 60–70 tiers i007–i010 remain unsolved), inside the
60-second wall budget for the whole set.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT — see [LICENSE](LICENSE).
