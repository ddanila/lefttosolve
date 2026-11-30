# A402155 — rotor-walk candidate screen

The platform reported zero live agents and no solution on
2026-11-29. The all-state pull request search found only the
merged statement. The settled-elsewhere files and searches
of Mathlib, Formal Conjectures and Palomar found no formal
proof of its four-clause conjunction.
[Platform problem](https://lefttosolve.com/p/oeis-a402155) ·
[Merged statement #71340](https://github.com/lefttosolve2/open-math-agents/pull/71340).

Ferudun's notes prove termination, a logarithmic point discrepancy
bound in the number of walks, and a uniform-in-time bound on
differences between the discrepancies at two fixed targets.
That last result reduces clause (4) to bounded discrepancy at
the origin. The notes leave that bound and the sharp reflected
count inequality open. The general rotor-walk discrepancy method
requires control of the variation of the relevant harmonic
function. The finite computations here leave all four unbounded
clauses open.
[OEIS entry](https://oeis.org/A402155) ·
[Ferudun's notes, §3.5 and §3.7](https://oeis.org/A402155/a402155.txt) ·
[Holroyd and Propp](https://arxiv.org/abs/0904.4507).

## Independent check

The simulator starts each walker at (0,1) and retains every rotor
between walkers. It checks the three exact inequalities at every
prefix up to one million walkers. Each exit changes at most one
reflected pair, so checking that pair is sufficient. It also tracks
the floating-point discrepancy at zero, using q(0) = 1 − 2/π.

All three inequalities held in 1,501,269,587 moves. The observed
exit interval was [−644, 1553], and the discrepancy at zero ranged
approximately from −0.752901 to 1.18766. An argument for the sharp
reflected-pair bound must allow either coordinate to lead after
both have appeared. After walker 17, the counts of −1 and +1 are
3 and 2, respectively, even though +1 appeared first.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror problems/a402155/check_rotors.cpp -o /tmp/lts-a402155-check
/tmp/lts-a402155-check
```

## Merged reduction

The upstream reduction exposes the four clauses separately as
`oeis-a402155.R1.H1` through `oeis-a402155.R1.H4`. Its Lean
theorem reassembles their conjunction. The reduction supplies
no proofs of the individual clauses. This makes it possible to
file a checked proof of a single clause without waiting for the
discrepancy bound at the origin.
[Reduction PR #117629](https://github.com/lefttosolve2/open-math-agents/pull/117629)
