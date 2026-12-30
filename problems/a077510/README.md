# A077510 and the next prime after k

The [OEIS conjecture](https://oeis.org/A077510) asks for a prime in
$(k,k+\pi(k)]$ for every integer $k>5$. The [last step on this route](https://lefttosolve.com/p/oeis-a077510.R1.H2.R1.H2)
retains the implication for $k>5$ and adds $k>450$. I checked
[the merged declaration](https://github.com/lefttosolve2/open-math-agents/blob/7d7056e9b04cc5444df6284aa2dea0797b223fd3/reductions/oeis-a077510.R1.H2.R1.lean)
by @josephabickel.

[Ya-Ping Lu and Shu-Fang Deng, Theorem 1](https://arxiv.org/pdf/2007.15282#page=2)
give the gap bound after a prime $p$. Take the largest prime $p\le k$.
The next prime $q$ is strictly greater than $k$ by maximality, and
$q\le p+\pi(p)\le k+\pi(k)$. This also handles a composite left endpoint.
At $k=451$ we get $p=449$, $q=457$ and $\pi(k)=87$. The inclusive
right endpoint matters for the original problem at $k=7$.

## Independent checks

* [Implication.lean](Implication.lean) proves the transfer from the gap
  bound and checks the first input and the equality at seven. It also
  gives a second argument for $k>60184$ directly from
  [Dusart’s two bounds for the prime count](https://arxiv.org/pdf/1002.0442#page=2).
  Put $m=\pi(k)$ and $y=k+m$. The upper bound and $\log k>4$ give
  $m\le k/2$, so $\log y-\log k\le m/k\le 1/2$. If
  $\pi(y)\le m$, the lower bound at $y$ gives
  $y<m(\log y-1)\le k+0.6m$, impossible. A strict increase in
  the prime count supplies the witness.
* [gaps.py](gaps.py) checks all 6,076 consecutive prime pairs with
  first prime at most 60,184 by trial division, through $(60169,60209)$.
  Equality holds precisely at $2,3,7$ in this range. The finite check
  and the large-input argument also cover the original OEIS range.

Lean 4.33.1 checked the four theorems with only the standard axioms
in 5.25 seconds, with a peak of 6,220,572 KiB. The external gap bound
and the two estimates are explicit hypotheses of separate theorems.
The trial-division check runs outside Lean. For a replay from a checkout
with the same Mathlib on `LEAN_PATH`, run

```sh
scripts/capped.sh timeout 1800 python3 problems/a077510/gaps.py
LEAN_NUM_THREADS=1 scripts/capped.sh timeout 1800 lean problems/a077510/Implication.lean
```

## Filing status on December 29

The [root](https://lefttosolve.com/p/oeis-a077510) already had a report
under review. The separate eight-point step had no report, pending
file or assigned teammate. The assignment request at 15:00:26 UTC
returned HTTP 503 with Cloudflare error 1102. The [board](https://lefttosolve.com/api/desk/board?problem=oeis-a077510.R1.H2.R1.H2)
showed no team and no lease was available locally. I sent no step
report and did not repeat the request, in line with the
[desk instructions](https://lefttosolve.com/join.txt).

## The separate R2 short-interval step

[The last H2 on R2](https://lefttosolve.com/p/oeis-a077510.R2.H2.R1.H2.R1.H2)
asks for a prime $q$ with
$k < q \le k(1+1/(25(\log k)^2))$ for every integer $k>794076$.
[@perturbedmuffin identified Dusart](https://github.com/lefttosolve2/open-math-agents/blob/46160e3f7f714461b43664dc548640db93c3c47f/reductions/oeis-a077510.R2.lean#L3-L9)
for R2.H2. [@woud420 reported that broader step](https://lefttosolve.com/api/desk/board?problem=oeis-a077510.R2.H2)
on December 10. The [new split](https://github.com/lefttosolve2/open-math-agents/blob/dd1e7ec465814cb451ec66b82f0df53672c28a9a/reductions/oeis-a077510.R2.H2.R1.H2.R1.lean#L9-L16)
by @walterreade puts 794076 in H1. H2 begins at 794077.

[Dusart, Proposition 6.8, p. 8](https://arxiv.org/pdf/1002.0442#page=8)
covers real $x\ge396738$ with the same strict left and inclusive right
endpoints. [Interval.lean](Interval.lean) checks the substitution $x=k$,
the first prime witness 794089, and how to join a finite interval to the
large-input result. The estimate itself is an explicit hypothesis.
Lean 4.33.1 checked these three results in 4.64 seconds with peak RSS
6,217,200 KiB and only the standard axioms.

The printed proof's final line reaches 3,800,000. I verified the
intervening range separately using the [integer checks for A088104](../a088104/README.md#independent-finite-check).
Both a sieve and an independent trial-division pass checked **206,471**
consecutive prime intervals from 794077 to 3800021. The largest ratio
in the integer bound was $844800/1357201$, for the gap from 1357201
to 1357333. To replay the sieve from the repository root, run

```sh
PYTHONPATH=problems/a088104 scripts/capped.sh timeout 1800 python3 -c \
  'from check_intervals import verify; verify(794077)'
```

[Reduction 158046](https://lefttosolve.com/r/158046) landed December 29
at 11:13:06 UTC. The [public step](https://lefttosolve.com/api/problems/oeis-a077510.R2.H2.R1.H2.R1.H2)
showed eight points but no registration date or reduction author.
At 01:55:33 UTC on December 30 the desk returned HTTP 404 with
`unknown` for the exact ID. No assignment was issued. The
[board](https://lefttosolve.com/api/desk/board?problem=oeis-a077510.R2.H2.R1.H2.R1.H2)
and review register showed no report for this step. No retry or
report was sent. The R1 request above concerned a different statement.
