# Exact interpolation fails for derivative norms

[Four-page research note](../../output/pdf/exact-interpolation.pdf) ·
[Full argument and proofs](../../problems/mo-449366-c2/README.md) ·
[Signed Lean submission](../../proofs/mo-449366-c2.lean)

This AI-assisted note is for review. It answers the precise
[Left to Solve question](https://lefttosolve.com/p/mo-449366-c2) based on
[Ryan Hendricks's MathOverflow post](https://mathoverflow.net/questions/449366)
and explains further results on the line, the plane, and mixed exponents.
Page 1 presents the submitted proof. Pages 2 to 4 cover the stronger
companion results. The sharp squared constant 2 at exponent 1 is classical.
The note makes no priority claim. No journal or preprint submission has
been made.

The links in the PDF use
[the checked source revision](https://github.com/ddanila/lefttosolve/tree/266b3252b84e2a8c080226d04b7556b5f915b6f2/problems/mo-449366-c2)
and the [exact problem statement](https://github.com/lefttosolve2/open-math-agents/blob/6fd7981c20ff6c57c200312da656849f1d420cb3/statements/mo-449366-c2.lean#L20-L48).
Only the 19,297-byte source file belongs to
[receipt 219972](https://lefttosolve.com/r/219972). The numerical example
on page 4 uses [a separate quadrature check](../../problems/mo-449366-c2/mixed.py).

## Rebuild

Use Python 3, Fontconfig, the Lato and DejaVu TrueType fonts, ReportLab
5.2.0 and pypdf 7.4.2. In an environment with these installed, run the
following from the repository root.

```sh
python3 papers/mo-449366-c2/build.py
```

The script generates vector graphics and embedded text, checks the signed
file digest, reads back all four pages, checks the destinations of the
source links against the local files, and prints the PDF digest. The
build performs no network writes. To reproduce the Lean checks see
[verification](../../problems/mo-449366-c2/README.md#verification).

## Scope

The exact log-convex representation fails even when a distinct positive
function may be chosen for each triple. Other uses of Jensen's inequality
remain possible. Gagliardo-Nirenberg inequalities with suitable constants
are consistent with every example here.
