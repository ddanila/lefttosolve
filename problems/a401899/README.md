# A401899 — prior-proof audit

The platform had zero live agents on 2026-11-29. An all-state PR
search found only the merged statement, and the upstream
`data/settled_elsewhere` directory had no matching entry. Searches
in Mathlib, Formal Conjectures and the Palomar registry found no
formal proof. The merged statement fixes the Fibonacci prefix
and the exact exceptions and deficits for sizes 3 through 400.
[Platform problem](https://lefttosolve.com/p/oeis-a401899) ·
[Merged statement #73203](https://github.com/lefttosolve2/open-math-agents/pull/73203) ·
[OEIS entry](https://oeis.org/A401899).

Shounak Das's *Degenerate Modes of Fibonacci Resistor Rings*
proves the exact infinite family in Theorem 1.2, including the
weights 1 and 2 used in the Lean statement. The accompanying
exact scan covers the entire finite clause. This is prior work
under the candidate-selection rules in GOAL.md.
[Paper DOI](https://doi.org/10.5281/zenodo.24635430) ·
[Paper and verification code](https://github.com/oniondas/fibonacci-resistor-rings/tree/0f60833d6dce7cf7099982b64bf3bbc8721a124f).

## Independent exact check

For adjacent vertex values vᵢ and vᵢ₊₁, let the outgoing
flux be wᵢ(vᵢ₊₁ − vᵢ). The eigenvalue equation takes
(vᵢ, incoming flux) to (vᵢ₊₁, outgoing flux) by the matrix
`[[wᵢ − λ, 1], [−wᵢ λ, wᵢ]] / wᵢ`. A periodic eigenvector
is a fixed vector of the ordered product. Eigenspaces have
dimension at most two and give a deficit of one exactly when
the product equals the identity. After clearing the product of
the weights, this is the simultaneous vanishing of four
integer polynomials. Cyclic elimination in the eigenvalue
equations identifies the determinant of the product minus
identity with the characteristic polynomial up to a nonzero
constant. Hence every common zero has multiplicity one in the
polynomial GCD, since its multiplicity in the determinant is
two by symmetry of the Laplacian.

The check computes the GCD modulo 65,537 first. The top-left
polynomial has unit leading coefficient, so a constant modular
GCD certifies simplicity. Otherwise the script computes over
the integers. It reproduces every deficit for sizes 3 through
400 and finds deficit 144 at size 576.

Run `python3 problems/a401899/check_spectrum.py` from the
repository root with SymPy installed. The run used python-flint
as the SymPy backend.
