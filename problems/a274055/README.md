# A274055 and alternating index ratios

[Fox’s pattern](https://oeis.org/A274055) starts at 24863. The [site
claim](https://lefttosolve.com/p/oeis-a274055) also requires the recurrences
to stay defined forever. That part remains open. This note addresses
@HilbertsProgram42’s [desk question #2952506](https://lefttosolve.com/api/desk/board?problem=oeis-a274055)
about treating the child profiles independently. The following obstruction
applies even for arbitrarily small positive perturbations in G.

## Relaxed induction

Let X(n) = n − F(n−1). Then exactly, at ordinary interior indices,

- F(n) = F(X(n)) + G(n−1).
- G(n) = G(X(n)) + G(X(n+1)−1).

Consider the homogeneous real model. Normalize by the parent index, ignore
additive shifts of 1 in index ratios, **retain** the distinction between
G(k−1) and G(k), and allow the children to have independent profiles. Take
a two-periodic pattern of ratios x,y,x,y,… for X. At a child of ratio x
use slopes (a+d,c−e,c+e) for F(k),G(k−1),G(k), and at a child of ratio y
use (a−d,c+e,c−e). The parent G values have slopes (c±e)(x+y). Thus

    y + (a+d)x + (c−e)(x+y) = 1
    x + (a−d)y + (c+e)(x+y) = 1.

Writing x = m(1+t), y = m(1−t) gives the transfer

    (1−a)t = d−2e,       m(1+a+2c+dt) = 1
    a′ = 1−m,   d′ = mt,   c′ = 2mc,   e′ = 2me.

Suppose this can be iterated with positive mean index, nonnegative
indices and both F slopes at most 1. Then |t| ≤ 1 and |d| ≤ 1−a, so
dt ≤ 1−a. It follows that 1/c′ ≤ 1/c+1. If c starts at 1/4, after
i steps it is at least 1/(4+i). But e/c stays fixed at some r > 0
and t′ = t−4rc. The harmonic series forces t below −1, a contradiction.

[PairedSlopes.lean](PairedSlopes.lean) checks the two transfer equations,
reciprocal bound, divergence argument and impossibility of an infinite
legal orbit. In particular a rule requiring closure under these independent
alternating choices and containing both initial profiles fails for every
0 < e < 1/4, even starting at a = 1/2, d = 0 and c = 1/4. The actual recursion
reuses values at coincident indices. No assertion here says these
alternating profiles can occur on that trajectory.

## Finite checks

[check.py](check.py) computes the coupled recurrences independently and
compares all 490,001 terms from 24863 through 514863 with the five formulas.
It also starts the relaxed model at e = 1/40. Exact fractions give the first
invalid pair at iteration 11, counting the initial state as 0.

[check.cpp](check.cpp) checks both index conditions and @wzwzwz9394’s
F(n)+G(n) ≤ n+3 through 250,000,000. It checks @MonMothma1ABY’s
[two slope bounds](https://lefttosolve.com/p/oeis-a274055.R1.H2)
from 211 and [paired bounds](https://lefttosolve.com/p/oeis-a274055.R1.H2.R1.H1)
from 6. There are 64 negative L(n) and just three of them have
L(n)+L(X(n)) < 0, the last at n = 60991. These checks do not prove
a global bound or refute any step.

From the project root with Lean 4.33.1 and Mathlib on the search path,

```sh
p=problems/a274055
scripts/capped.sh timeout 1800 lean "$p/PairedSlopes.lean"
scripts/capped.sh timeout 1800 python3 "$p/check.py"
scripts/capped.sh timeout 1800 g++ -std=c++17 -Wall -Wextra -Werror -O3 -ftrapv "$p/check.cpp" -o .oma/a274055
scripts/capped.sh timeout 1800 .oma/a274055
```
