# MSE 5038841 — sharing a forced path with a smaller start

In [this Collatz variant](https://math.stackexchange.com/questions/5038841)
an even integer must halve. An odd integer can take the triple-plus-one
step, and if divisible by five it can instead divide by five.
This extends @thejaytang's smaller-seed construction in
[desk note #1032889](https://lefttosolve.com/p/mse-5038841).

Suppose the least positive start with no route to one has the form

    n = 10·2^k·b − 1,    k ≥ 1,    b positive odd.

Set A = 3^k·b. Then **47,883 of the 163,840 odd residue classes of A
modulo 327,680 are impossible** by the check below. This is a finite
calculation about an unbounded family, external to Lean.

For j from 1 to 9, the smaller positive seed j·2^k·b − 1 has a route to
one by minimality. Consider only j with jA modulo five in {0,2,3}.
On an odd shortcut (triple-plus-one followed by halving), the value
plus one is multiplied by 3/2, which negates its residue modulo five.
During the first k shortcuts the input is odd and its value plus one
is never 1 modulo five. These moves are forced, so jA − 1 has a route
to one too. The same shortcuts take n to 10A − 1. Odd j are permitted
because only the inputs of the k shortcuts have to be odd.

Write A = a + 327680t. Follow the smaller seed's forced path until
parity depends on t or a choice occurs. Every visited state has a
route to one. From 10A − 1 try a single division by five at each eligible
odd state along the ordinary Collatz path, then continue with ordinary
moves. If two affine expressions coincide, n has a route to one.
The seed path must be forced because its route is known only to exist.
The path from n may make any legal choices.

Run `scripts/capped.sh python3 problems/mse-5038841/merge.py`.
The search uses coefficients and constants. A second routine replays
each certificate using the values at t = 0 and 1 and raw moves.
Equal parity at both points proves constant parity on the progression.
Likewise equal residues modulo five suffice wherever divisibility or
forcedness is needed. The affine expressions agree everywhere if they
agree at both points. Only positive instances with A ≥ 3 are needed.

| Modulus | Odd classes | Excluded |
| ---: | ---: | ---: |
| 80 | 40 | 0 |
| 1,280 | 640 | 138 |
| 20,480 | 10,240 | 2,745 |
| 327,680 | 163,840 | 47,883 |

## Obstruction to a fixed depth

As in @thejaytang's desk note #1032898, choose odd b with
15·3^k·b ≡ −1 modulo 2^L for any L ≥ 3. After the initial climb,
one triple-plus-one and two halvings take 10A − 1 to (15A − 1)/2.
This value plus one is divisible by 2^(L−1) and is 3 modulo five.
At least L−2 more forced odd shortcuts follow. Thus no fixed depth
guarantees even the division by five required by this search. Before
that division the target slope in A has a factor five. Ordinary
shortcuts and halvings preserve its five-adic valuation, so a seed
with j unequal to five cannot match that slope. For j = 5, a match
would require equal counts of triplings and one extra halving on the
target side. This slope test alone does not exclude such a match.
