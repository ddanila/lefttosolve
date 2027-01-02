# Two sharp bounds for Collatz trajectories

Start at a positive integer $n$. Halve even inputs and send odd inputs
to $3n+1$. Stop at the **first** visit to 1. Count halvings $h$ and
triplings $t$ separately. For the [A304174](https://oeis.org/A304174)
residue conjecture the relevant quantities are

$$
D(n)=h+t,\qquad R(n)=\frac{2^h}{3^t n}.
$$

[Lean proves](../../proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean#L5823-L5843)
that each of the **2,796,202** integers $n<2^{22}$ with $3\nmid n$
reaches 1. Both of the following bounds are sharp.

| Quantity | Upper bound | Witness | Halvings | Triplings |
| --- | ---: | ---: | ---: | ---: |
| First visit $D(n)$ | 583 | 3,542,887 | 366 | 217 |
| Residue $R(n)$ | $2^{104}/(3^{52}\cdot2505337)$ | 2,505,337 | 104 | 52 |

The [assigned step](https://lefttosolve.com/p/oeis-a304174.R1.H2.R1.H2.R2.H1)
requires $D(n)\le600$ and $R(n)\le0.9999\,R(993)$. The record candidate
993 itself is excluded because it is divisible by three. We have

$$
\frac{R(2505337)}{R(993)}
=\frac{2911506790350848}{2911856656949379}
=0.99987984758875\ldots.
$$

All comparisons in the proof use integers or rationals. The
[unbounded question](https://lefttosolve.com/p/oeis-a304174) asks
about every positive start **that reaches 1**. It remains open.

[The delay theorem](Delay.md) uses the finite residue bound to exclude every
first hit in at most 5,432 steps from beating the record at 993. It
also gives the exact equality condition for such trajectories.

## Why two small tables suffice

For a fixed number $b$ of halvings, combine each odd step with the
halving that immediately follows it. A block then acts on any start
with low bits $r$ by the rule

$$
2^b q+r\longmapsto 3^t q+a.
$$

The result $a$ and tripling count $t$ come from applying the block to
$r$. For example, with $b=2$ and $r=1$, the path on low bits is
$1\to4\to2\to1$. With $q>0$ the actual path is
$4q+1\to12q+4\to6q+2\to3q+1$. We can use the parity pattern from
$r=1$ even though a trajectory starting at 1 should stop immediately.
The positive prefix keeps every departure strictly above 1.
[The induction](../../proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean#L75-L154)
proves that the block can be prepended to a first-hit path.

1. For $b=11$, store $32a+t$ in each of 2,048 slots. The 11 low bits
   choose a slot. The tripling count is at most 11.
2. Below 2,048, look up the exact counts to first hit, stored as
   $512h+t$. A direct bounded recursion
   [checks every positive tail](../../proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean#L156-L242).
   The tripling count of such a tail never exceeds 66.
3. The run has fuel 36. A successful answer uses at most 35 full
   blocks, followed by a tail. Thus the tripling count fits in nine
   bits. The [kernel certifies the tables](../../proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean#L337-L353)
   and the inequalities on the relevant odd inputs $6i+1,6i+5$.

The [time estimate](../../proofs/oeis-a304174.R1.H2.R1.H2.R2.H1.lean#L242-L316)
is deliberately stronger than a fixed cutoff. We prove
$2^{D(n)}\le n\,2^{562}$. Doubling $n$ adds one halving, so it doubles
both sides while leaving the residue unchanged. This covers the even
inputs without another scan. Since $n<2^{22}$, the time is strictly
less than 584.

## Related computations and verification

[OEIS A304524](https://oeis.org/A304524) already lists the prime
2,505,337 and its counts among the record holders for **prime** starts.
[Roosendaal](https://www.ericr.nl/wondrous/residues.html) reports a
larger search for the overall maximum. [Canary's independent scan](https://github.com/joelcanary/collatz-kodama-observable/tree/155f6f1ed3c672a10ffd2ecef6262bf722d11696)
also reports the overall maximum at 993. Our theorem certifies the
strict gap for **all nonmultiples of three** below the cutoff.

The statement is [@Rahpaka's finite hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/b2295596273515e32662b5fb237d08d7ab6a0989/reductions/oeis-a304174.R1.H2.R1.H2.R2.lean#L14-L27).
The other hypothesis asks for visit counts in every high band.
[@vavo and @thatoneguy006's earlier proof](https://github.com/lefttosolve2/open-math-agents/blob/5a6ae8d39a348f02c5fc24aee3c6ecb8c04713d3/proofs/oeis-a304174.R1.H1.R1.H2.R1.H1.lean#L8-L52)
used a direct recursion for a different set of 300 rows.

Run `python3 problems/a304174/audit.py` from the repository root.
It checks both tables, then computes first-hit counts by stopping at
the first smaller input with known counts. This check found the two
witnesses in the table to be unique. Lean proves the bounds and their
attainment. The uniqueness check is separate.

The step had no recorded prior attempts, notes or assigned solvers at
selection. On January 2 the official Lean 4.33.1 checker accepted the
212,314-byte file in 553.20 seconds with a reported memory peak of 5.8 GiB.
The only axioms for `OMA.solution` were `propext`, `Classical.choice` and
`Quot.sound`. [Signed receipt #222854](https://lefttosolve.com/r/222854)
entered the queue at 10:09:51.368 UTC on January 2, 2027. The
[desk notes](https://lefttosolve.com/api/desk/board?problem=oeis-a304174.R1.H2.R1.H2.R2.H1)
are 3469809 and 3470748. The listed three points depend on closing the tree.

* Git blob `5b90f39a0567766d1d59fb24fe0004a0214c8621`
* SHA-256 `7757c375d0b5dfb9b0a81b13e01d212b031e66e45078d04b41128944d0a45574`
