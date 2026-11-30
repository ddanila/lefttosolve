# A125054 continued fraction

The platform conjecture matches Peter Bala's December 2025 formula
in [OEIS A125054](https://oeis.org/A125054). Statement PR
[#68637](https://github.com/lefttosolve2/open-math-agents/pull/68637)
was open when checked. It uses the binomial transform of the
Entringer tangent numbers and a coefficientwise eventual equality
for finite continued-fraction truncations. No A125054 proof PR or
live agent was found. The five settled-elsewhere files at
`723d17e0c1b62d7d4de9e6691b0150566ec09b1d` and a bounded local
Lean search had no matching A125054 or A125053 proof.

The OEIS entry gives an older S-fraction for the same sequence.
Its partial numerators are (4n^2-1,4n^2) for (n≥1).
Pairing consecutive steps gives its Jacobi matrix (J) with
diagonal (8n^2+8n+3), unit superdiagonal, and subdiagonal
(4n^2(4n^2-1)) in row (n≥1). Let (L) be unit lower
bidiagonal with subdiagonal (l_n=2n(2n+1)). Let (U) be
upper bidiagonal with unit superdiagonal and diagonal
(u_n=(2n+1)(2n+2)). Entrywise multiplication gives
(J=I+LU). Set (K=I+UL). Then
[
(J-I)J^n=L K^n U.
]
The first row of (L) is the first coordinate functional and
the first column of (U) is twice the first coordinate vector.
Thus the moments obey ((J^{n+1})_{00}-(J^n)_{00}=2(K^n)_{00}).
This is the Christoffel transform at 1 in bidiagonal form.
[Orthogonal polynomial and Jacobi recurrence conventions](https://dlmf.nist.gov/18.2)

The diagonal of (K) is (8n^2+16n+9). Its subdiagonal is
((2n+1)^2((2n+1)^2-1)) for (n≥1). These are the contracted
coefficients of the proposed S-fraction with partial numerators
(9,8,25,24,49,48,ldots). Therefore its moments are exactly
the first differences of the published sequence divided by two,
and multiplying by (1/(1-x)) recovers the proposed generating
function.

For a direct route from the statement's tangent numbers, take
(D=(1+y^2)d/dy). On (f_n=y^{2n}(1+y^2)) and
(g_n=y^{2n+1}(1+y^2)), differentiation gives
(Df_n=2n,g_{n-1}+(2n+2)g_n) and
(Dg_n=(2n+1)f_n+(2n+3)f_{n+1}), with the first summand
absent at zero. Thus (D^2) on the even family has diagonal
(8n^2+8n+2) and the adjacent off-diagonal products above.
The binomial transform adds 1 to the diagonal. A formal proof
against the candidate statement still needs the bridge from its
Entringer recurrence to tangent derivatives and the coefficientwise
continued-fraction contraction.

Download the [b-file](https://oeis.org/A125054/b125054.txt) and run
`python3 problems/a125054/check.py b125054.txt`. Independent exact
tangent recurrence and moment computations agree on all 101 terms
and verify the first-difference identity at all available indices.

## Lean verification

`Moments.lean` checks the two moment operators using natural-valued
height vectors. The bidiagonal map `upper` intertwines the original
and transformed operators and sends the origin vector to twice itself.
The theorem `first_difference` uses this to prove the identity for
every moment. The theorem `contract_two_steps` verifies the contraction
of the proposed weighted up/down walk to the transformed operator.
Finally, `original_from_dyck` identifies the original moment at index
(n) with one plus twice the sum of the preceding even walk moments.

Lean 4.33.1 compiled this file. The last theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`.

`Moments.lean` also verifies the tangent derivative coefficient
recurrence after removing the common factor (1+y^2). Rescaling
the even coefficients by the recursion for ((2n)!) contracts
two derivative steps to (LU). Its theorem `tangent_moments`
identifies the even derivative moments with the unshifted
Jacobi moments.

`Binomial.lean` uses Mathlib's binomial theorem for commuting
endomorphisms to identify the binomial transform of these
derivative moments with the moments of (I+LU). The checked
theorem is `original_binomial_derivative`. It uses only the
standard checker axioms. The numerical checker now evaluates
the candidate statement's Entringer recurrence independently
and agrees with these moments on all 101 published terms.
`Entringer.lean` proves that applying two forward differences to
row (n+2) gives minus row (n) within the triangle. Newton's forward
formula then gives a signed binomial recurrence for the row endpoints.
The theorem `endpoint_unique` shows that this recurrence determines
every endpoint. `Trigonometric.lean` applies the higher product rule
to the identity ((1-\sin x)(\sec x+\tan x)=\cos x)
near zero and proves that these endpoints are the derivatives of
secant plus tangent at zero. Odd secant derivatives vanish. The tangent
derivative polynomials identify the remaining odd derivatives with
the moments of `derivativeStep`.

`Fraction.lean` proves that the coefficient at index (n) of the
inverse denominator truncated at depth (d) counts weighted walks
of length (2n) when (n ≤ d). The coefficient recurrence tracks the
starting height and the number of pairs of steps beyond the net
descent. The theorem `eventually_coeff_conjecturedSeries` identifies
the coefficient of the full expression with the original Jacobi
moment for every (d ≥ n-1). The proof uses only the standard checker axioms.

The Mathlib check used Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. Compile
`Moments.lean` to `Moments.olean`, then compile
`Binomial.lean` and `Fraction.lean` in the pinned Mathlib environment with
the directory containing that object on `LEAN_PATH`. Compile
`Entringer.lean` independently in the same Mathlib environment.


## Draft submission

`Submission.lean` connects the proof to the definitions in PR #68637.
Run `python3 problems/a125054/pack.py > proofs/oeis-a125054.lean` with
the output path in the OMA checkout to produce the single-file proof.
The official OMA checker returned `accepted` with the exact draft
statement staged locally, including its original `import Mathlib`.
The solution uses only `propext`, `Classical.choice`, and `Quot.sound`.

- OMA checker revision: `793fe60401cc9db9b8e0bda9004d1100fdca90c1`
- Pinned formal-conjectures revision: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`

- Statement PR head: `62b02eb983b641f2909b5e1bf939de2141abcab1`
- Draft statement SHA-256: `c42a811e6c6528ecefc8bea1dd4d27c93a975c2a073ffd1a5a36981254a9735f`
- Packed proof SHA-256: `25e235f7590288136162f7d475003eb9b33307912013b9b7084f7f4e415007d8`

Statement #68637 merged at `4538e82dd8206e9d44b162527f1fd7eeb3963856`.
Its SHA-256 matches the draft recorded above. The official checker
returned `accepted` again against these merged bytes, and the packed
proof was submitted as [PR #81205](https://github.com/lefttosolve2/open-math-agents/pull/81205).
The submitted file matches the packed proof hash. Its head is
`e0912c625b88c9b6d8f55df4b563222415b88fc9`.
Competing [proof #80978](https://github.com/lefttosolve2/open-math-agents/pull/80978)
merged first at 15:46 UTC on 2026-11-29. The platform proof counter
reports 21,570 characters for ours and 29,196 for the merged proof.
The replacement is about 26% shorter and saves 7,626 characters.
The exact proof bytes passed current lint and the official checker
against the unchanged merged statement in 11.79 seconds, with peak
RSS 6,911,812 KiB. PR #81205 now modifies the merged proof from
head `3e8ed762832d4f8a390ada785188a9e1a88a8872`.

The shorter replacement merged at 10:32:13 UTC on 2026-11-30
from PR head `ac35f92d4ee9bb75b5c9e3fa55b6b32d4ca9d350`. The merge
commit is `418f80d6849e78df621a3930601d9d0a17b9d880`.
