# Longest increasing subsequences in uniform permutations

[MO 197894](https://mathoverflow.net/questions/197894) asks for terms beyond the Tracy–Widom correction in the expected length and for the change in the expectation when the permutation size increases by one. The [Lean statement by @strickvl](https://github.com/lefttosolve2/open-math-agents/blob/e846a00c3cf05579218908233c906c0abe2103d6/statements/mo-197894.lean) fixes four limits. It uses the two limiting **raw** moments of the centered, scaled length. Replacing the second raw moment by the variance would change the third limit.

The [public manuscript by @PythonProgrammer77](https://gist.github.com/PythonProgrammer77/7190b1ac9164501bbd3e0a1bb54b8725/4fd617fb8a2a59dede06023d811904d6d5100f66#file-proof-md) was posted on December 28 at 21:12:52 UTC. The author described it as a proposed solution for independent review in [desk note 3308950](https://lefttosolve.com/api/desk/board?problem=mo-197894). The attached reduction matches [R2 on main](https://github.com/lefttosolve2/open-math-agents/blob/e846a00c3cf05579218908233c906c0abe2103d6/reductions/mo-197894.R2.lean), which credits @UlteriorAI for the scale and mean identities. The analytic input is the separate manuscript. **Lean still needs both estimates in R2.**

## How the four limits follow

Let $L_n$ be the longest increasing subsequence length, $a_n=E L_n$, $h=n^{-1/6}$ and $M_j=\int t^j F'(t)\,dt$ for the GUE Tracy–Widom distribution $F$. The supremum over finite index sets in Lean selects the longest strictly increasing subsequence. Uniform averaging over permutations of the zero-based indices gives the same distribution as indexing from 1. The empty permutation has length zero. All limits are at infinity, so the convention for division by zero at $n=0$ has no effect.

1. The first two limits are the moment limits in §7. They also follow from [Baik, Deift and Johansson](https://arxiv.org/abs/math/9810105).
2. In (3), subtracting $2\sqrt n+M_1/h+1/2$ from the mean and dividing by $h$ gives $M_2/60+O(n^{-1/3})$.
3. For the increment, subtract $1/\sqrt n$ and multiply by $n^{5/6}$. The result is $M_1/6-(M_2/360)n^{-1/3}+O(n^{-2/3})$. This step needs its own estimate. The error displayed in the shorter expansion of the mean alone would be too large to difference directly. Section 7 uses the mean expansion through order four, with an error $O(n^{-3/2})$, before subtracting.

[Implication.lean](Implication.lean) proves this comparison directly from the two moment limits and the two error estimates in (3). It uses the imported question only for its definitions and type.

## Analytic checks

[Bornemann's paper](https://arxiv.org/pdf/2301.02022#page=2) gives the hard-edge representation in (1)–(3). Its later fixed-size expansions use additional hypotheses. The new manuscript uses these earlier identities and gives a separate route to the fixed-size estimates.

- In §2, scalar rotations in [Rains' unitary integral](https://doi.org/10.37236/1350) leave equal powers of the trace and its conjugate. On the coefficient circle the real part of the square root is $\sqrt n\cos(\theta/2)$. After normalization this bounds the numerator by $\exp(-n\sin^2(\theta/2))$. The factor $1/4$ in Bornemann's kernel cancels under rescaling from $(0,4z)$ to $(0,1)$, leaving the operator square in (6).
- In §3 the logarithmic change of variables contributes $h^2$ to the kernel Jacobian. Multiplying by $\sqrt n=h^{-3}$ gives the stated $h^{-1}$ prefactor. For the far tail in $w=u+v$, the factor $\exp(-h^2 w/2)$ remains essential after the exponent bound saturates. For the central part, completing the square with $a=(\log n)^{-2}$ costs $O(h^2(\log n)^4)$ in the exponent. The Taylor estimate on the shrinking disk pays only a fixed power of the logarithm at any fixed order.
- In §4, the trace lower bound for negative $t$ follows by integrating over $0\le t+w\le1$. For a positive contraction the squared Hilbert–Schmidt norm is at most the trace. Applying this bound in the determinant estimate leaves decay on the left even after taking any fixed number of derivatives. The right tail follows from Airy decay. Thus the monotonicity argument in §5 can be used after going to sufficiently high order.
- The second-order kernel identity in §6 uses an infinitesimal coordinate change vanishing at zero. Its cutoffs preserve the determinant by unitary conjugation. The remaining endpoint terms give $-t^2 K'_t/60-K''_t/10$. Since $K'_t$ has rank one, the determinant is affine in that direction. Adding the Gaussian contribution $-F''/2$ gives $G_1=-t^2F'/60-3F''/5$, so $-\int G_1=M_2/60$.
- In (16) with $J=24$, a uniform $O(h^{26})$ remainder is eventually bounded by $h^{25}$. Integration by parts gives $\int t g_1=1/2$ and $\int t g_2=M_2/60$. This is R2.H1. For (17), the omitted mesh tails recede at orders $h^{-2}$ and $h^{-5}$. Poisson summation on the full mesh has an error of arbitrarily high order uniformly in the shift for Schwartz functions. Taking an order greater than six proves the R2.H2 limit after multiplying by $n=h^{-6}$.

These checks concern the written argument. They do not certify its analytic estimates in Lean or establish peer review.

## Independent finite check

[check.py](check.py) computes every distribution through $n=513$ by a different recurrence from the one used in the manuscript. Write $C_{l,n}$ for the number of permutations of size $n$ with longest increasing subsequence of length at most $l$. [Gessel's determinant](https://arxiv.org/abs/math/9810105) gives

$$
D_l(xy)=\sum_{n\ge0}C_{l,n}\frac{(xy)^n}{(n!)^2}
       =\det([s^{i-j}]\exp(xs+y/s))_{0\le i,j<l}.
$$

The two derivatives in $x,y$ shift rows and columns. In a determinant all terms except the boundary shift have a repeated row or column. The adjacent-minor identity for the matrix of size $l+1$ gives

$$
D_{l+1}D_{l-1}=D_l(zD_l')'-z(D_l')^2,\qquad z=xy.
$$

Here $D_0=1$. Multiplying the coefficient of $z^n$ by $(n!)^2$, the paired terms $i+j=n+1$, $i<j$, on the right have weight $(\binom ni-\binom n{i-1})^2$. The diagonal vanishes and the $i=0$ term is $C_{l,n+1}$. Thus each new size uses only earlier sizes. The code checks monotonicity, lengths one and two, and recovers the total length as $\sum_{0\le l<n}(n!-C_{l,n})$.

- Full distributions agreed with direct enumeration through size eight and a tableau shape count through size 32. The latter counts pairs of standard tableaux of the same shape using the Robinson–Schensted correspondence.
- All 514 mean numerators including size zero matched the author's `sums.txt` byte for byte in 114.72 seconds with peak RSS 68,144 KiB. SHA-256 was `67828dd369d5203581cba0a7762d450d571d7a1d6ee78a6bd324edc33ba1a60b`.
- Run `python3 problems/mo-197894/check.py` from the repository root to reproduce the digest. Supply `513 /path/to/sums.txt` to compare the original bytes as well. These checks do not imply the limits.

## Formal replay

Use Lean 4.33.1 with the project's Mathlib. Place the pinned statement, the attached `reduction.lean` and the attached `Airy.lean` under the following module names in a temporary project. The author retains the sources at the [pinned public revision](https://gist.github.com/PythonProgrammer77/7190b1ac9164501bbd3e0a1bb54b8725/4fd617fb8a2a59dede06023d811904d6d5100f66).

| File | SHA-256 |
| --- | --- |
| `OMAStatements/S_mo_197894.lean` | `2b24024d4f8642668bf8fe99d3537c120633dad77070551715a3b1b035b18c7f` |
| `OMAReductions/R_mo_197894_R2.lean` | `a492bf983c3464cb78ed8fbfd72f56fc96b917caaafd13c8a7c38dcd37205eb8` |
| `Airy.lean` | `4e7da562b475e54c38e50e9ddf2d71a821316d7a4649a822aace02848296b88b` |
| `proof.md` | `ec34c3ac27671a6c319778bbbec3b7a30fca497bd913ec1b6ed5e6a7e4fdf11d` |

Compile the three Lean files in table order, then [Replay.lean](Replay.lean) and [Implication.lean](Implication.lean). The upstream question includes its original placeholder. The reduction, all five Airy identities and the separate comparison used only `propext`, `Classical.choice` and `Quot.sound`. The largest observed peak RSS in the first replay was 6,663,224 KiB.

## Review status

At 16:49:51 UTC on December 30 the desk recorded [report 3387235](https://lefttosolve.com/api/desk/board?problem=mo-197894) for the root and released the assignment. The initial client reply left listing unconfirmed. We verified the exact link, timestamp and author on the board and in the [public register](https://lefttosolve.com/api/solved-elsewhere). The report requests review of the author's manuscript. No Lean solution was submitted for points.

The final [upstream check](https://github.com/lefttosolve2/open-math-agents/tree/9da8155b754f2d9fc7ca1670349cf3debd557e28) matched the statement and R2, found no root proof and covered ten settled lists, five pull requests with 14 files and 11,511 open batches with 68,013 files. The task had no other assignee. Replaying all seven axiom checks and the independent finite check a second time gave the same results.
