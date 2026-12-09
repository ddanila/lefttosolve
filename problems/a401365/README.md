# A401365

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/72163) is Sun's strict sign conjecture. The platform settled-elsewhere register records Gallego's refutation. OEIS reports that Theorem 3 and Corollary 4 of his preprint prove a sign change with a Gaussian-smoothed Perron integral, and that Theorem 8 proves infinitely many changes. [OEIS A401365](https://oeis.org/A401365) · [Gallego preprint and certificates](https://doi.org/10.5281/zenodo.23597138)

The refutation has the polarity required by the exact Lean statement. On even inputs the character vanishes. On odd positive inputs k there is no truncation in the natural-number exponent k−Ω(k), because 2^Ω(k)≤k and Ω(k)≤k. Since k is odd, the multiplier (−1)^(k−Ω(k)) is the negative of the Liouville function. Thus the formalized sum S(n) equals −A401365(n), and a negative value of A401365 refutes S(n)<0.

For odd n, the multiplicative coefficient of [A401408](../a401408/README.md) is exactly λ(n)χ(n). The coefficient is unchanged by removing factors of two. Splitting its sum into odd and even indices therefore gives A401408(n)=A401365(n)+A401408(floor(n/2)).

A smallest-prime-factor sieve verified both identities through 100,000. The minimum positive-index value of A401365 in that range was 1 and its value at 100,000 was 220. This finite check confirms the sign and parity conventions. The much later sign changes are accounted for by the recorded preprint result.

The v1.2 certificate notes locate the negative Shanks sum in a log interval from 181.3112 to 181.3404, so the resulting integer lies on the scale of 10⁷⁸. They give an enclosure for a Gaussian-smoothed integral and derive existence in that interval. The accompanying exact computation finds no failure through 10¹⁰. The certificate therefore supports an analytic disproof of the remaining H2, but does not supply an integer suitable for an exact finite Lean replay. A formalization would need the Dirichlet-series identity, Perron smoothing and error bounds, and an audited enclosure computation. [Certificate notes](https://zenodo.org/records/23597138/files/README_certificates_v1.2.md)

At 23:05 UTC on 9 December 2026 the exact H2 receipt queue was clear. The all-state GitHub text search returned the earlier statement and H1 filings, while the platform settled-elsewhere register already recorded the literature result.
