# A228616 — nonzero determinants through order 100,000

For [Sun's conjecture](https://oeis.org/A228616), set s(i) = 1 if 2i+3 is prime and 0 otherwise. Write H(n) for the matrix with entries s(i+j) for 0 ≤ i,j < n and D(n) for its determinant. The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/167759) by @vick33 formulates the open step in terms of annihilating the first n shifts.

The [modular computation](pivots.cpp) gives D(n) ≠ 0 over the integers for 8 ≤ n ≤ 100000. It checks every size modulo p = 1000000007. The final residue is 35053127. A zero residue would require another check, since the integer could be a nonzero multiple of p.

## Why the recurrence works

Over the field modulo p let L be the linear functional with L(X^i) = s(i). If H(n) is invertible there is a unique monic P(n) of degree n with L(X^j P(n)) = 0 for 0 ≤ j < n. The coefficients below the leading term solve the linear system with matrix H(n) and right side −(s(n),…,s(2n−1)).

Let h(n) = L(X^n P(n)). Replacing the last column of H(n+1) by the combination specified by P(n) preserves its determinant and leaves only h(n) in that column. Hence D(n+1) = D(n) h(n).

The program solves the systems at 8 and 9 directly, so h(8) = D(9)/D(8). For n ≥ 9, let c be the coefficient of X^(n−1) in P(n). When h(n) is nonzero set

    α = L(X^(n+1) P(n)) / h(n) + c
    β = h(n) / h(n−1)
    P(n+1) = (X−α) P(n) − β P(n−1).

The result is monic. For j < n−1 its moment vanishes by the previous two systems. At j = n−1 the definition of β cancels h(n). Finally L(X^n P(n−1)) = −c h(n−1), by expanding L(P(n) P(n−1)) = 0. Thus α cancels the last required moment at j = n. This costs linear work per size and linear storage overall.

## Reproduce

From the repository root run

```sh
g++ -O3 -Wall -Wextra problems/a228616/pivots.cpp -o .oma/a228616
scripts/capped.sh /usr/bin/time -v .oma/a228616 > .oma/a228616.txt
sha256sum .oma/a228616.txt
```

The output has 99,993 rows and SHA-256 `aa45e44f24dc1b08e03fe3bb13780996e0ab7c85dc7c3b3f7afd75b7519546cf`. The run took 8.69 seconds and peaked at 7,656 KiB. Signed 64-bit arithmetic suffices since a moment sums at most 100001 residues and a coefficient update is bounded by 2p²+p.

All 243 overlapping determinants agreed modulo p with the [published table](https://oeis.org/A228616/b228616.txt). A separate Berlekamp–Massey calculation using trial division reproduced the nonsingular indices through 2,000. The finite computation is external to Lean. The recurrence supplies no guarantee that future pivots stay nonzero.
