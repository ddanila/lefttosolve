# MO 207503

The [merged statement](https://github.com/lefttosolve2/open-math-agents/blob/f821b6aec5d23c700cd82c18e23908f4a8f1167e/statements/mo-207503.lean) fixes the Vladimirov cutoff and proposes a counterexample on ℚ₃. The [original question](https://mathoverflow.net/questions/207503/associative-convolution-on-p-adic-distribution) has an answer for distributions supported in a ball. The 23:57 UTC screen found two statement PRs and no exact proof or public queue receipt. The settled files and pinned Mathlib had no exact result.

Let Bₖ be the ball of radius 3ᵏ, let μ be additive Haar measure, and let eₖ be the indicator of Bₖ divided by its mass. Multiplication by 1/3 maps Bₖ onto Bₖ₊₁. Its pushforward is Haar by `ContinuousAddEquiv.isAddHaarMeasure_map`, and Haar uniqueness gives a fixed volume ratio q. The open annulus B₁ ∖ B₀ has positive measure, so q > 1. Every fixed compact test φ is supported in some Bₖ. For all larger k, pairing φ with eₖ is the integral of φ divided by μ(B₀)qᵏ, which tends to zero.

For a real r with 1 < r < q, set A = (q−1)/(q−1/r) and B = (q−1)/(q−r). Write dⱼ = eⱼ − eⱼ₊₁. Define two compact densities for each k by

    gₖ = Σⱼ<ₖ r⁻ʲ dⱼ + A r⁻ᵏ eₖ
    hₖ = Σⱼ<ₖ rʲ dⱼ + B rᵏ eₖ

On Bₖ, eₖ₊₁ restricts to eₖ/q. The equations defining A and B make the restrictions of gₖ₊₁ and hₖ₊₁ equal to gₖ and hₖ, respectively. Define the two distributions by integration using any ball containing the support of the test. Compatibility makes the integral independent of the ball. Linearity follows by taking one ball containing both supports. This construction needs only finite sums in each cutoff.

For k containing the support of φ, the indicator of Bₖ on the y variable together with φ(x+y) forces x ∈ Bₖ. Hence the merged cutoff pairing for g and h is exactly the compact double integral using gₖ and hₖ. On each product of two balls the test is bounded, so the double integral is integrable and `integral_integral_swap` applies. When i ≤ j, addition by an element of Bᵢ preserves normalized Haar on Bⱼ. This proves eᵢ * eⱼ = eⱼ in the pairing. Swap the integrals for j ≤ i. It follows that the dⱼ are orthogonal idempotents and dⱼ * eₖ = 0 for j < k.

The cutoff convolution is therefore e₀ + (AB−1)eₖ, whose limit is e₀. Take f to be integration against Haar. Haar translation invariance gives the cutoff pairing for f and g as the integral of φ times the mass A r⁻ᵏ, tending to zero. The convolution of f with e₀ equals f since e₀ has mass one. The convolution of zero with h is zero. Testing on the indicator of B₀ distinguishes zero from f. The normalized q = 3, r = 2 example in the statement differs by a factor of five in the first density and gave the same calculation at each of the 65 exact rational cutoffs checked.

The main Lean work is the compact double-integral identity, the normalized ball translation lemma, and the construction of the linear functionals from compatible restrictions.
