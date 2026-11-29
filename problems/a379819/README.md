# The interpolated binary triangle A379819

The triangle is defined by a rational linear system built from the sequence
(b=mathrm{A379818}). The conjectures concern the normalization factor,
the Stirling diagonal (T(2^n-1,k)), and the binary recursion for every row.
The normalization, uniqueness of the linear system, and the binary recursion
all need to follow from the source definition.

- [OEIS A379819](https://oeis.org/A379819)
- [OEIS A379818](https://oeis.org/A379818)
- [OEIS A130032](https://oeis.org/A130032)
- [OEIS A341392](https://oeis.org/A341392)

On 2026-11-29, the all-state PR search returned no match and the site listed
zero live agents. Platform main at `1d02a9901d`, every settled-elsewhere
file, the pinned Lean libraries and a literature search had no proof of
A379819. The platform has a proof of the sibling A379818 binomial transform.
Its exact coefficient identity is the starting point below.

Download the [OEIS b-file](https://oeis.org/A379819/b379819.txt) and pass its
path to `python3 check.py`. The script builds (b) by its defining recursion,
solves the systems by rational Gaussian elimination, and checks all 72
published terms, the general recurrence through row 255, and the two
diagonal claims through parameter 12.

## Proof route

Write (L_n(t^j)=b(2^j n)) and extend linearly over (mathbb Q[t]).
The even transition is (L_{2n}(F)=L_n(tF)). The sibling's binomial
identity implies the odd transition (L_{2n+1}(F)=L_n(O F)), where

[
t,(O F)(t)=(t^2+t+1)F(t+1)-F(1)-t^2F(t).
]

Let (D_k=prod_{j=1}^k(j^2+j+1)) and
(B_k(t)=D_k^{-1}prod_{j=1}^k(t-j)). For (k>0),
(O B_k=B_{k-1}+(k+1)B_k), and (O B_0=B_0).
Also (tB_k=(k+1)B_k+((k+1)(k+2)+1)B_{k+1}).
Hence (E_k(n)=L_n(B_k)) obeys the desired odd and even transitions.
The vanishing for (k>operatorname{wt}(n)) follows by binary induction
from (L_0(F)=F(1)). The top coefficient follows the recursion of
A341392. The Stirling recurrence along (n=2^r-1) then gives
(E_k(2^r-1)=S(r+1,k+1)).

The first (k) calibration values on the basis (B_0,ldots,B_{k-1})
form a triangular matrix with diagonal entries one. The operator (O)
is triangular in degree with leading factors (1,2,ldots). Thus the
monic residual polynomial of degree (k) is the unique polynomial
whose image under (O) is ((k+1)D_k B_k). In particular the residual
at (n=2^k-1) is exactly ((k+1)D_k=(k+1)mathrm{A130032}(k+1)).
Dividing by it identifies the original triangle with (E_k(n)).

`Coefficients.lean` verifies the equivalent system in the source's
coefficient-vector form. `Statement.lean` defines all three claims.
`Binary.lean` adapts @agchua's A379818 proof and transports its integral
binomial identity to the rational coefficients used here. The adapted
statement recursion and proof use the accompanying Apache-2.0 license.

`Rows.lean` proves the source recurrence by binary induction, including
the complementary column index and vanishing above the row width.
`Solution.lean` verifies the exact statement. The packed proof and
statement passed the platform lint, kernel, and axiom checks. With a
6 GiB memory cap and swap disabled, the proof took 6.23 seconds
and 2,138,884 KiB peak RSS.

- [Checked statement](../../statements/oeis-a379819.lean), SHA-256 `2fa58e5516dd1ece2af1813c534dd12bcfb903506222ecc1d519b61fdf8a5595`
- [Checked proof](../../proofs/oeis-a379819.lean), SHA-256 `70ade03dbb1176ec8082a4fe18ff096579884176c522f63ec45b9834ec50b119`
