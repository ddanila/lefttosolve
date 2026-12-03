# A401236

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/116221) says that the primorial-base logarithm of each encoded prime in the sequence is prime. It follows directly from the mixed-radix identity, independently of how the input prime is chosen. [OEIS A401236](https://oeis.org/A401236)

Let pᵢ be the prime at zero-based index i and let W₀=1, Wᵢ₊₁=pᵢWᵢ. For m>0 put dᵢ=floor(m/Wᵢ) mod pᵢ. Unique prime factorization gives dᵢ as the multiplicity of pᵢ in the encoded product. The logarithm defined in the statement therefore gives Σᵢ₌₀ᵐ⁻¹ Wᵢdᵢ. Each summand is Wᵢ floor(m/Wᵢ)−Wᵢ₊₁ floor(m/Wᵢ₊₁), and the sum telescopes to m. The final quotient is zero because Wₘ≥2ᵐ>m. Specializing m to the least prime at least two above the primorial proves the claim.

Exact trial division and mixed-radix round trips at indices 0 through 8 recovered 3, 5, 11, 37, 223, 2333, 30047, 510529, and 9699713. Two platform proof PRs are already open, [#116294](https://github.com/lefttosolve2/open-math-agents/pull/116294) and [#160937](https://github.com/lefttosolve2/open-math-agents/pull/160937).
