# Nonogram solver (make.fun nonogram-solver-01)

`node main.ts` reads /input/<id>/puzzle.txt and writes /output/<id>/solution.txt.

1. Exact line solving (DP with arrangement counts) to a fixed point; the per-cell fill probabilities become phase hints.
2. Block-start CNF encoding of every row and column, solved by a built-in CDCL SAT solver
   (watched literals, VSIDS, 1-UIP learning, LBD/Glucose-style restarts and clause reduction).
3. Work is budgeted in propagations, never by the clock, so both executions write identical files.
   Every instance gets a valid placeholder grid first, so nothing is ever unanswered.

Practice set (kit): 10/10 answered, 7/10 solved (score 700,000; house line-guess 1.0.0 solves 2/10),
about 18 s wall and under 200 MB heap locally.
