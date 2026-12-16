# A080070 and the first return of a tree

[Orbit.lean](Orbit.lean) checks a partial result for [A080070](https://oeis.org/A080070).
Write Tₙ for the nth tree, R for forest reflection and F for binary reflection followed by R.
Following @ksepehr’s two-root observation on the problem desk, after i+2 steps
from Tⱼ₊ᵢ₊₂ the two roots have child forests Tⱼ and R(Tᵢ).
Two further steps from the j = 0 endpoint give Fⁿ⁺²(Tₙ) = R(Tₙ).

For n ≥ 3 the word has the required symmetry exactly when the first positive
return under F occurs at n+2. A return before n would give two roots one
step later, whereas F(Tₙ) has one. If n+2 is a return, a return at n or n+1
would force a return at 2 or 1.

Any finite summary q with q(F(x)) determined by q(x) induces a permutation
of its image because F is onto. Whenever n+2 is divisible by its order,
q(Tₙ) agrees with q(R(Tₙ)). Thus comparing these summaries cannot certify
asymmetry for every n ≥ 5. This leaves open methods using growing state.

Reopen with an argument excluding first return at n+2 for every n ≥ 5.
No submission yet.

Checked with Lean 4.33.1 and the upstream mathlib environment at 6875b3e928.
Compile statements/oeis-a080070.lean as OMAStatements.S_oeis_a080070,
then run Lean on Orbit.lean with that module on LEAN_PATH.
The two axiom reports exclude the upstream placeholder.
