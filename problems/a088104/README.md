# A088104 and the short prime interval

The [OEIS question](https://oeis.org/A088104) asks for n-digit primes starting
with the nth prime. The [step by @Interne52105110](https://github.com/lefttosolve2/open-math-agents/blob/060618921a0c41caee2edfa92308a52dff2d274c/reductions/oeis-a088104.R1.H2.R1.H1.R1.lean#L15-L17)
asks for a prime in

$$
\left(x,\;x\left(1+\frac{1}{25(\log x)^2}\right)\right]
\quad\text{for all real }x\ge440000.
$$

[@survexman identified the source](https://github.com/lefttosolve2/open-math-agents/blob/060618921a0c41caee2edfa92308a52dff2d274c/reductions/oeis-a088104.R1.H2.R1.lean#L3-L8).
[Pierre Dusart, Proposition 6.8, p. 8](https://arxiv.org/pdf/1002.0442#page=8)
states exactly this with the lower threshold 396,738. The proof on that page
ends its explicit discussion of the small range at 3,800,000. We checked
the intervening intervals separately. The PDF of February 2, 2010 has
SHA-256 `3f11eca84613ad00e6a447f99b318d5c3d76e360283efcc6d3eebdda25ff3923`.

## Independent finite check

[The integer sieve](check_intervals.py) covers the half-open intervals
$[a,p)$ up to 3,800,021, where $p$ is the next prime after $a$. Starting at
440,000 gives 233,047 intervals, with first endpoint 440,009. Starting at
396,738 gives 236,380. A second implementation using trial division by
earlier primes reproduced the counts and checked each bound.

For each prime endpoint, choose $u$ from the table. The first 49 terms
of the exponential series at $u$ sum to more than the stated cutoff,
using rational arithmetic. Thus $\log x < u$ on the entire interval.
The script checks $25(p-a)u^2\le a$, so $25(p-x)(\log x)^2\le x$.
The largest ratio of the two sides of the integer check is
12,264,576/12,302,825 for the gap from 492,113 to 492,227.

| Prime endpoint at most | Upper bound on log |
| ---: | ---: |
| 400,000 | 12.90 |
| 498,000 | 13.12 |
| 1,200,000 | 14.00 |
| 3,800,021 | 16.00 |

[Lean](Implication.lean) checks the real-interval argument, the threshold
restriction and how to join the two ranges. The published estimate and
the results of the finite computation remain explicit inputs. Lean 4.33.1
used the standard axioms only. Run `python3 problems/a088104/check_intervals.py`
to repeat the arithmetic.

## Review

[Desk note 3359212](https://lefttosolve.com/api/desk/board?problem=oeis-a088104.R1.H2.R1.H1.R1.H2)
and the [public register](https://lefttosolve.com/api/solved-elsewhere)
agree on the URL and time, December 29 at 21:33 UTC. The report concerns
only this tail. The root and the larger interval already had separate reports.
No proof or point claim was submitted.
