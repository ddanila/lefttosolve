# The fixed \(k=337\) branch of MO 191889

The pinned leaf H2 asks to exclude primitive positive solutions of \(x^4+y^4=b^3k^2\) in a bounded region. For \(b>29{,}155{,}558{,}369\) it restricts \(k\) to 337. An exact Gaussian integer scan excludes the whole case \(k=337\) for \(10{,}000<b\le30{,}071{,}232{,}849\), including that upper branch. This does not cover the lower branch with other values of \(k\). Elkies and Goel's published computation establishes the broader minimality statement. [Published proof](https://people.maths.bris.ac.uk/~jb12407/ANTS-XV/papers/ANTS-XV_elkies-goel.pdf) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/mo-191889.R1.H3.R1.lean)

## Why the scan is exhaustive

Set \(z=x^2+iy^2\). The norm \(b^3k^2\) is odd. The Gaussian gcd of \(z\) and its conjugate divides \(2x^2\) and \(2iy^2\). Since \(\gcd(x,y)=1\) and the norm is odd, this gcd is a unit. Thus for each rational prime dividing the norm, only one of its two conjugate Gaussian prime factors can divide \(z\). The hypotheses make \(b\) squarefree and all its prime factors \(1\bmod8\), and 337 also splits in the Gaussian integers.

By unique factorization, up to a unit \(z=\alpha^3\beta^2\) with norms \(b\) and 337. This remains true if 337 divides \(b\), since the oriented Gaussian prime then occurs with exponent five. The choices for \(\beta\), up to units, are \(16+9i\) and \(16-9i\). By conjugating and multiplying \(\alpha\) by a unit, we may write \(\alpha=r+is\) with \(0\le s\le r\). This only swaps or changes signs of coordinates of the resulting product and may interchange the two choices for \(\beta\).

The scanner visits every such Gaussian integer with norm in the required interval and \(b\equiv1\bmod16\). It accepts either sign of each coordinate in its modular filters and tests the absolute coordinates for exact squares. It leaves out the squarefreeness, prime-factor, congruent-number and final size filters on \(b\), so exclusion on this larger set suffices.

## Results

The scan inspected 1,476,139,340 Gaussian integers after the \(b\bmod16\) filter. There were 48 square-coordinate hits across the two orientations, all with reduced coordinate-root ratio \(3:4\) and nontrivial gcd. Only one hit lay in the upper branch. It had \(b=29{,}834{,}367{,}697\) and roots 1,230,283,204 and 922,712,403 with gcd 307,570,801.

Reproduce from the repository root.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/mo-191889/check_k337.cpp -o /tmp/lts-mo-191889-k337
scripts/capped.sh /tmp/lts-mo-191889-k337
```

The numerical check and the Gaussian factorization argument are separate. The platform leaf still needs a checker-sized Lean proof.
