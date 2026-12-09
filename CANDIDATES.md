# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## A272606 highly composite counterexample screen

Upstream `34a8a29a5c` contains statement blob `39a0c73dc8` and no exact proof. The exact GitHub and receipt lookups found no filing. The desk returned `not_found`, so this lead has no lease. Recheck availability before starting a proof.

At index 815 of A002182 the candidate is `362279431624673937974303738230488502933082643722886373107941760000`, with 3,139,184,885,760 divisors. For each of its 33 prime divisors, the record table supplies a number below the quotient with at least as many divisors as that quotient. All 33 inequalities checked by exact factorization. The record list helps select witnesses. The formal proof should verify all counts independently. [Counterexample indices](https://oeis.org/A272606/b272606.txt) · [Highly composite numbers](https://oeis.org/A002182/b002182.txt)

For the global divisor-count bound, replace any competing number by the product using its exponents in decreasing order on the initial primes. This keeps the divisor count and weakly decreases the number. For a prefix with product $n$ and divisor count $d$, bound the remaining factor $m$ by $(H-1)/n$. For each remaining prime $p$, maximize $(e+1)^7/p^e$ over its possible exponent $e$. The maximum occurs below 20 because the ratio of successive values is at most $(21/20)^7/2<1$ for $e\ge19$. For $p\ge128$, $(e+1)^7\le128^e\le p^e$. Multiply the remaining maxima to get an upper bound $B$ for $\tau(m)^7/m$. Prune whenever $d^7(H-1)B<nD^7$, where $D=\tau(H)$. The exact rational search visited 6,566 prefixes, and every unpruned prefix below $H$ had fewer than $D$ divisors. A second exact numeric check avoids exponent rearrangement. Branch independently on the exponents of all primes below 149. For a suffix factor $m$ use $\tau(m)^{50}/m^7$ and bound its product by the remaining budget. For $p\ge149$, each prime-power factor contributes a ratio at most one since $2^{50}<149^7$ and $e+1\le 2^e$. At the last enumerated prime, if the remaining budget is $R$, the total number of prime factors of the residual is at most $\lfloor\log_{149}R\rfloor$, counted with multiplicity. Its divisor count is therefore at most $2^{\lfloor\log_{149}R\rfloor}$. This check visited 49,903 prefixes and left zero unresolved leaves. It replaces the sorting argument with a factorization split over a fixed small prime set. A simpler seventh-power variant with cutoff 139 also closed every leaf, visiting 158,944 prefixes. The desk still returned not_found at 04:42 UTC. No Lean proof file has been checked.

## A307211 sieve screen

Upstream `7cb305d124` has the statement `34b67ef626` and neither the exact root proof nor R1 reduction. The site queue was clear and open #101215 changes only the statement. Enumerating all residue tuples up to independent signs via the Chinese remainder theorem gave maximum first open values 2, 6, 12, 24, 42, 75 and 90 for primes 2 through 17. These satisfy the stated bounds on that range.

The first proposed bound implies binary Goldbach for every sufficiently large even integer `2c`. By Bertrand's postulate choose a prime `P` between `ceil(sqrt(2c))` and twice that integer. The bound supplies a positive open `d ≤ P^(7/4)`, which is less than `c-1` for sufficiently large `c` because `P = O(sqrt(c))`. Then both `c-d` and `c+d` are greater than 1 and at most `P²`. A prime divisor at most `P` of either would violate one of the two excluded residue classes. Each number is therefore prime. This is the unbounded obstacle. [OEIS A307211](https://oeis.org/A307211)

## Leads to screen

Not screened yet. Each needs the six screens before it can move up. The notes say what is already known.

| Problem | Claim | Known so far |
| --- | --- | --- |
| MO 375835 | Count rank-two elementary abelian images and split groups in dimension four | Statement blob `a497a3d86d`. An independent enumeration over `F₂` found 315 nonidentity involutions, 1,645 elementary abelian subgroups of order four, and conjugacy orbit sizes 70, 105, 105, 315, 420 and 630 using elementary transvections. The six split groups have distinct joint distributions of element order and centralizer size. The desk reports a written classification via zero-product pencils and the largest Jordan block. The all-prime Lean argument would require that classification and a separate invariant comparison, so the finite check does not put this lead in Ready. No open filing or live agent was found. Full notes: CANDIDATES-notes.md. |
| MO 515077 | Unimodality of the word-length layers of SL(2, Z/nZ) | Statement blob `242d4ada57`. A fresh breadth-first search using the four signed generators found unimodal layers through modulus 80, including the plateau at distances 5 and 6 for modulus 5. The desk reports stronger finite coverage and an explicit gap in the aggregate incidence comparison after the peak. Componentwise descent already fails, so extending the finite check would not establish the universal result. No open PR or live agent was found. [MathOverflow source](https://mathoverflow.net/questions/515077) · [Desk audit](https://lefttosolve.com/api/desk/board?problem=mo-515077) |
| MO 359363 | Nearest positive semidefinite matrix in entrywise sup norm | Exact statement read from upstream snapshot `be4b32b9`. The statement author reports a checked full proof of the dual certificate, projected subgradient rate and two-by-two formula. The filing search found no open PR. Leave the formalization with its author. [Desk evidence](https://lefttosolve.com/api/desk/board?problem=mo-359363) |
| MO 515087 | Algebraic limits of cyclic resultant equations | Statement blob `3caeb715eb`. In the test family `p=z/2, q=1`, the equation for order `m` is `x^m=1+(-1/2)^m`. Its positive solution tends to 1 and there are at most two real solutions at each order. The pinned library has the Mahler measure formula from the roots. Expanding the cyclic resultants gives an exponential sum in algebraic root products. Beraha–Kahane–Weiss explains limits with a single dominant term or isolated modulus crossings. The remaining case is a real interval of tied dominant moduli, where one would need to use the uniform bound on the number of real solutions. Full notes: CANDIDATES-notes.md. |
| MO 516812 R1 | Prime single-digit deletions of composite repunits | Statement blob `353b0981ec`, reduction blob `11497089f7`. In bases 19 through 1,000, scanning lengths through 30 while the repunit stayed below `2^64` found 724 witnesses by deterministic 64-bit primality tests. The largest first successful length was 12, for bases including 49. The search left 258 bases without a witness in its tested range. The merged reduction already covers bases through 18. Neither remaining universal step follows from this finite search. [MathOverflow source](https://mathoverflow.net/questions/516812) |

| MO 355860 | Two-endpoint and interval Birkhoff spectra of fat Cantor sets | At upstream `bee32f8a42`, statement blob `877224a3b1` matched and the root proof was absent. The all-state title search found only merged statement #178457, and the exact site path had no pending receipt. Fuhrmann gives the full-interval witness and an example with a gap at zero. The first conjunct asks for exactly two endpoints. Each individual orbit has an interval of subsequential frequencies because its successive averages differ by at most `1/(n+1)`. Thus an endpoint-only witness would require every orbit average to converge to an endpoint. This leaves an all-orbits condition with no finite test or general construction identified in this screen. [Published interval and noninterval examples](https://arxiv.org/abs/2512.13309) |
| MO 416674 | Indecomposable nonsplit torus with noncyclic rational points | At upstream `bee32f8a42`, statement blob `0b6797f2fe` matched and the root proof was absent. The all-state title search found only merged statement #177357, and the exact site path had no pending receipt. Speyer gives a rank-six lattice example from four cyclotomic blocks linked by congruences. In the coordinates `(a,b,c,u,v,z)`, the action sends the tuple to `(a+c,−c,b−c,c+v,c−b+v−u,−z−c−2v)`. Full notes: CANDIDATES-notes.md. |

## Research notes

Notes, scans and partial results for leads from 7 December onward were moved to [CANDIDATES-notes.md](CANDIDATES-notes.md) on 2026-12-09, when this file had reached 1.2 MB and could no longer be read whole. That file is searched with `grep`, not read. Keep this file a short queue: a lead gets one screening entry here; anything longer is proof work, which goes in PLAN.md "In progress" with a time box (GOAL.md).

## Dropped leads

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.
