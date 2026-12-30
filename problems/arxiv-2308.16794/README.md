# Fractional Sobolev stability on the line

[Step R1.H2](https://lefttosolve.com/p/arxiv-2308.16794.R1.H2)
asks for a lower bound and convergence of normalized minimizing
sequences for 0 < s < 1/2. [Zhiyao Fang, Theorem 1 and equation (1)](https://arxiv.org/pdf/2612.20528v1#page=2)
give both assertions. @MattGaiser identified the preprint in
[parent report 3209489](https://lefttosolve.com/api/desk/board?problem=arxiv-2308.16794).
I checked the separate step against the
[original definitions](https://github.com/lefttosolve2/open-math-agents/blob/696665569d307afe214e3a3d1cf05c91290f5d35/statements/arxiv-2308.16794.lean)
and the [merged reduction by @dynamicwebpaige](https://github.com/lefttosolve2/open-math-agents/blob/696665569d307afe214e3a3d1cf05c91290f5d35/reductions/arxiv-2308.16794.R1.lean#L12-L23).

## The normalization

Write E for the energy in the statement, H for Fang’s homogeneous norm
and q = 2/(1−2s). For this range of s, **E(f) = A H(f)²** on the space
of Lᵠ functions of finite energy, with A depending only on s and positive.
Two analytic facts justify using one space and one conversion factor.

* [Brasco, Gómez-Castro and Vázquez, Theorem 3.1](https://arxiv.org/pdf/2007.08000#page=11)
  identifies the homogeneous completion with the finite-seminorm subspace
  of Lᵠ. Here n = 1, p = 2 and sp < n. Smooth compactly supported functions
  are dense. A conventional positive factor in the seminorm only changes A.
* [Di Nezza, Palatucci and Valdinoci, Proposition 3.6](https://arxiv.org/pdf/1104.4345#page=18)
  gives the identity with the fractional Laplacian on smooth test functions.
  It therefore extends by completion. The diagonal has product measure
  zero, so the convention for division there has no effect.

Representatives equal almost everywhere give the same energy and norm.
For an admissible function and each bubble their difference still belongs
to the space, so the real conversion of the extended integral is finite.
The fixed bubble of scale one is an optimizer. Evaluating there multiplies
the sharp constant by A as well.

[Implication.lean](Implication.lean) takes this identification and Fang’s
theorem as explicit hypotheses. It uses the original definitions and
the exact 612-byte H2. It proves the following statements.

1. Removing zero from the parametrized cone leaves the same distance,
   since nonzero scalar multiples of one fixed bubble approach zero.
   The parameter a in the statement ranges over exactly the squares of
   Fang’s positive scales.
2. Taking the infimum of A times the squared distances gives A times the
   squared distance. The numerator and denominator of the quotient
   acquire the same factor.
3. Fang’s strict inequality gives the lower bound. His positive infimum
   supplies a nonempty family, and positive distance excludes the cone.
4. For E(f) = 1, the **square** of the relative distance in (1) equals
   the statement’s `distanceSquared`. Squaring the limit gives the
   required convergence.

These checks do not formalize the analytic inputs. The measured Lean
4.33.1 run took 4.60 seconds with peak RSS 6,229,120 KiB. All ten axiom
reports contain only propositional extensionality, classical choice and
quotient soundness.

## Replaying the finite bounds

[check.py](check.py) reads the [arXiv v1 source](https://arxiv.org/src/2612.20528v1)
without running TeX. It verifies the SHA-256 of `fang1212a.tex`,
then reads the 23 intervals and three parameter bands from Table A1.
It checks all 69 applications of (22) and (23) by rational arithmetic.
It encloses each logarithm with twelve terms of the series in (A1)
and a geometric remainder. It also checks the square-root floors, the
joining endpoints, each printed bound and the first example. The largest
upper bound in (23) was approximately 0.01293600752 on the first band
for 0.170 ≤ t ≤ 0.236. All were below 0.013. The smallest certified
margin in (22) was about 1.11 × 10⁻⁸.

From the repository root with the matching Mathlib environment active,
set `src` to the downloaded archive or the unchanged TeX file and run

```sh
scripts/capped.sh timeout 1800 python3 problems/arxiv-2308.16794/check.py "$src"
scripts/capped.sh timeout 1800 python3 -B problems/arxiv-2308.16794/test_check.py
scripts/capped.sh timeout 1800 lean problems/arxiv-2308.16794/Implication.lean
```

The [PDF](https://arxiv.org/pdf/2612.20528) had SHA-256
`b31c61e783263afd9e8f55df55d76349e8354e9e4bd9b7d228ef471a085a3861`.
The TeX had SHA-256
`51667d6acbc274b8d1a5aad42c00d5faff9b5eaf82fdbe4960103b257d55cdf5`.

## Site status

The parent report remained in place. The step had a separate open brief.
The [assignment log](../../reviews/2026-12-30-desk.md) records HTTP 503,
Cloudflare error 1102 at 07:33:24 UTC on December 30. Two board reads
showed no team. The public register contained no entry for the step.
The request was not repeated. No proof or report was sent for this ID.
