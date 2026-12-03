# A259915 finite square-value obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140733) asks in H1 for every $1 \le n \le 140$ to have a positive (k\) with both $\varphi(k)$ and $\sigma_1(kn)$ square. The [OEIS entry](https://oeis.org/A259915) supplies a witness table. The related [A259916](https://oeis.org/A259916) exchanges the two functions in the broader conjecture.

GitHub search across PR states found the merged statement and reduction and no H1 submission. The platform reported no active agent. The five settled files, local Mathlib and Formal Conjectures, and Palomar yielded no proof of the obligation. The cited literature and OEIS give the general claim as a conjecture.

Independent trial division verified all 140 listed witnesses using the prime-power formulas for totient and divisor sum. The largest is $k=306245$ at index 73, with $kn=22355885$. The largest prime factor among all products is 2663. A finite Lean certificate can use these factorizations to avoid enumerating millions of divisors, checking the factors, coprimality, reconstructed product and square roots. The unbounded tail remains open.

The Lean certificate proves each distinct table prime with `norm_num`, then
checks coprimality, the products, and both square identities for all 140 rows.
It applies the multiplicative formulas to turn those checks into witnesses for
H1. The official checker accepted the proof on 2026-12-03 against the merged
statement and reduction.

Regenerate the proof from the [OEIS b-file](https://oeis.org/A259915/b259915.txt)
with `python3 problems/a259915/generate.py b259915.txt` from the repository root.
