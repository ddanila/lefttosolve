# A283450 H1 prime witnesses

The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/142936) asks for a prime `p` such that `n * (p^n - 1) + 1` is prime at each index from 1 through 100. The tail above 100 is a separate obligation in that reduction.

## Witnesses

The [witness table](screened-witnesses.tsv) gives one choice per index. Trial division verified the witness primes `p`. PARI/GP 2.17.3 `isprime` proved all 100 resulting values prime. The largest is 1,747 bits at index 89. PARI also generated and validated its [64-step ECPP certificate](index89-pari-ecpp.cert).

The search started with the [OEIS b-file](https://oeis.org/A283450/b283450.txt). For each candidate `p`, split the resulting value minus one as `n * product (Phi_d(p))` over the divisors `d` of `n`. Trial-divide the cyclotomic factors by primes through 100,000. Include the remaining cofactors only when they pass a probable-prime test. The complete proof must certify those cofactors before applying the square or [cubic Pocklington criterion](https://github.com/b-mehta/PrimeCert/blob/main/PrimeCert/Pocklington3.lean).

A search through the first 30 probable-prime witnesses with `p ≤ 1,000,000` covered 94 indices, including the direct case at index 1. The last six passed using up to 120 witnesses with `p ≤ 10,000,000`. The table records the criterion for each selected witness.

## Certificate size and replay

Direct ECPP for all 100 values takes 1,951 steps and 1,434,828 decimal characters before Lean syntax. Pocklington at the roots instead introduces 66 distinct factors above 64 bits. PARI validated ECPP for all of them in 1,064 steps and 696,055 decimal characters. A later subset search kept every small factor and minimized the sum of squared bit lengths of the large factors, subject to the square or cubic Pocklington size and discriminant conditions. The selected products cover 72 roots by the square test and 27 by the cubic test, with index 1 direct. They need only 52 distinct large factors. The 14 omitted factors ranged from 66 to 362 bits. For each of the 99 roots, one shared modular base sufficed for every selected factor. The largest base was 73 at index 92. The [root factor table](screened-root-factors.tsv) records those bases and prime powers. Exact modular arithmetic verified all 99 Fermat congruences and 955 factor-specific coprimality conditions. PARI/GP `isprime` proved all 350 distinct factors in the table prime. The [compressed numerical certificate archive](screened-factor-certificates.jsonl.gz) contains the selected 52 factors. Each decompressed JSON line contains the factor, its ECPP prefix, and its PARI N−1 leaf. PARI validated each full chain and each N−1 leaf before trimming at the first modulus below `2^192`. The archive contains 828 elliptic-curve steps, all above the elementary point-count threshold. The size measurements below still describe the full set of 66.

For each ECPP step with modulus `N`, a composite `N` would have a prime divisor `r ≤ floor(sqrt(N))`. The elementary point count `#E(F_r) ≤ 2r + 1` suffices if the verified order of the reduced point is greater than `2 * floor(sqrt(N)) + 1`. The proof must establish good reduction and show that the point remains nonidentity over every such divisor. Six PARI steps miss the elementary size threshold. Their moduli, between 69 and 93 bits, have separate [validated N−1 certificates](ecpp-exceptions-pari-nminus1.cert).

Stopping at the first modulus below `2^192` in each chain and using a validated N−1 certificate there leaves 835 elliptic-curve steps. The estimated payload is 281,998 characters before framing and Lean code. This estimate omits each redundant modulus, budgets three header bytes per stored signed integer, and uses base 85 for the binary ECPP fields. It includes the serialized N−1 leaves.

The [small-prime table](screened-small-primes.tsv) closes the recursive factor dependency for the 440 distinct primes below `2^64` reached directly from the root products and the PARI leaves. It supplies complete factorizations of `p - 1` and modular bases for 296 distinct primes above 65,536. Trial division verified the 402 remaining distinct primes at or below 65,536.

The platform uses Lean 4.33.1. Its Mathlib has `lucas_primality`, while the newer `Mathlib.Tactic.Primality` directory is absent. PrimeCert targets Lean 4.37.0-rc1, so a submission needs compatible in-file Pocklington theorems. Kernel replay, source size and checker time remain unverified.
