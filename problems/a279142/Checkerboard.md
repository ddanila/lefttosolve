# A279142 axis screen, December 12

The [OEIS entry](https://oeis.org/A279142) uses Rule 137 on the entire
integer lattice. The first hypothesis of the upstream reduction
(`6e6eff4895`) asks for the eight-step shift along the positive axis.
This screen used the original bit convention below. The simulation
stored the [normalized board](Normalized.lean) and complemented it back
at odd times.

## A local invariant

Call a site white if x + y is odd, black otherwise. Whenever a white
site is on, all four of its black neighbors are on. At time zero
the only active site is black. For the induction, Rule 137 turns on
an off site exactly when all its neighbors are off. It keeps an on
site on exactly when an odd number of neighbors are on.

In particular, an active white site turns off. A newly active white
site had four inactive black neighbors. Each such neighbor had no
active white neighbor by the induction hypothesis, so all four turn
on. This proves the invariant.

Consequently the next white bit is the NOR of the four adjacent
black bits. The next black bit is the complement of the XOR of its
own bit and all four adjacent white bits. Indeed a black zero forces
all four inputs to be zero. On the horizontal axis reflection cancels
the two vertical inputs to the XOR. Once the odd axis bits agree
under a shift, even axis comparisons propagate from the preceding
time whenever both horizontal neighbors are covered.

## What remains

The odd sites still use both transverse inputs. Reflection makes
them equal but does not remove them from NOR. The [cross-check](check_checkerboard.py) compares independent raw and
normalized updates. Run `scripts/capped.sh python3 problems/a279142/check_checkerboard.py`
from the repository root with NumPy installed. Both boards agreed through
generation 512 after reversing the normalization. The invariant held at
each of the 512 input generations. Reflect only at the two axes. At the
outer boundaries supply the time-dependent background bit for Rule 137
and zero for the normalized update.
The shifted comparison through generation 512 had no failures on
rows y = 0, 1, 2 with x > y and t ≥ 4. Row 3 had 15,006 failures at positions
congruent to 5 modulo 8, including positions far from the origin.
A template periodic in time modulo 6 and space modulo 8, 16, 32,
64 or 128 lost all axis bits under three-valued local propagation
with a free outer boundary at heights 8, 16, 32 or 64. This is a
failure of that template test alone.

The live desk reported another lead working on the same odd-site
invariant and dyadic transfer. See notes #2429903 and #2432212.
Recheck the desk and competing submissions before resuming.

## Earlier screen

Complement the state at odd times to make the background quiescent. [Lean verifies](Normalized.lean) the alternating codes 886 and 580 for all neighborhoods, propagation inside the Manhattan ball, and equivalence of even-time shift equalities under normalization. Exact row simulation verified the eight-step axis shift at every eligible cell for times 4 through 1024. [Lean checks](OffAxis.lean) that the shift fails on the adjacent row at time 12, comparing cell (1, 1) with cell (9, 1) at time 20. A proof that applies the shift to an entire strip would therefore require a different invariant. The naive arbitrary-boundary test found no six-step invariant preserving all nine near-origin cells in the sampled boxes.
