# A225114 — prior derivation of the skew-partition series

The platform has a merged [statement](https://github.com/lefttosolve2/open-math-agents/pull/62173).
On 2026-11-29 it showed zero live agents, and the all-state PR search
found only the statement. The exact conjectured generating function
follows from published theory, so this candidate is skipped.
[Dima Pasechnik's 2024 derivation](https://mathoverflow.net/questions/478171/generating-function-for-a225114)
· [OEIS conjecture](https://oeis.org/A225114).

## Exact connection

Consecutive rows of a basic skew diagram have both endpoints
nonincreasing. Their intervals either overlap or touch end to end
when there are no empty columns. Cut the diagram at every touching
pair with zero overlap. The nonempty connected pieces are parallelogram
polyominoes, oriented so that the row intervals descend. Conversely
an ordered list of those pieces determines the basic skew shape by
placing each pair of neighboring pieces one column apart at their
touching row boundary. There is no translational freedom because
the last row begins at column 1.

Let H_k be the kth tail of the area generating function of a connected
piece, with H_0 the full piece series. Kim and Stanton's Corollary 6.7
with both row and column markers set to 1 gives

```text
H_k = x^(k+1) / (1 - 2*x^(k+1) - x^(k+1)*H_(k+1)).
```

This is the corrected Bousquet-Mélou–Viennot continued fraction.
The passage to infinite depth is coefficientwise, since each
numerator has positive order. [Kim and Stanton, Corollary 6.7](https://www.mat.univie.ac.at/~slc/wpapers/lattpath/volume87B.pdf).

Set F_k = 1+H_k and t = x^(k+1). Then the same identity becomes
F_k = 1/(1−t/(1−t F_(k+1))), which unfolds to the paired partial
numerators x, x, x², x², and so on. The ordered-list construction
above gives 1/(1−H_0) = 1/(2−F_0), exactly the expression in the
platform theorem. All internal partial numerators have order at
least one, so truncating at depth 2n+2 preserves coefficient n.

## Independent coefficient check

For adjacent rows of lengths u and v, let delta be the left endpoint
of the upper row minus that of the lower. The right endpoints must
also be nonincreasing, so delta ≥ max(0,v−u). The lower row cannot
end more than one column before the upper begins, so delta ≤ v.
This gives min(u,v)+1 independent choices for every row boundary.
With the last left endpoint fixed at 1, these choices determine all
rows and give a direct dynamic program over total area and last
row length.

The row dynamic program and independent truncated power-series
inversion agree through coefficient 30.
