# A modular obstruction for the path Vandermonde sum

[MO 385398](https://mathoverflow.net/questions/385398) asks whether the alternating Vandermonde polynomial is nonzero in all positive dimensions. The [R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/b1bae1d6d1ee0336e2132794435faadb68afa50b/reductions/mo-385398.R1.lean#L173-L180) tests the evaluation at 1 through n. [Collision.lean](Collision.lean) copies its two private integer definitions into a separate namespace. The source blob is `ebb8c451bf47464457863d5a6e8324ae96667df1`.

For even n ≥ 2, each summand is divisible by n+1. Follow any permutation of 1 through n starting at 0. Its n successive differences are all nonzero modulo n+1. If all were distinct, they would exhaust the nonzero residues. Their sum would equal its own negative by symmetry, but it telescopes to the final vertex. Twice this vertex cannot be divisible by the odd modulus n+1. Two differences therefore coincide modulo n+1, giving a factor divisible by n+1 in the Vandermonde product.

The collision lemma also works in odd dimensions unless the path ends at (n+1)/2. No primality assumption is needed. The result concerns the integer evaluation. Dividing by the ordinary Vandermonde can remove factors of a composite modulus.

Lean 4.33.1 verified `even_dimension` with Mathlib and only the standard axioms. Nonvanishing of the integer sum remains open. Any modular test in even dimension needs a modulus that does not divide n+1 or must first account for the common factor.
