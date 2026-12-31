# MO 132289

The [merged statement #160930](https://github.com/lefttosolve2/open-math-agents/pull/160930) asks for the open-immersion factorization criterion and for a smooth morphism with a section whose entire image lies in no affine open.

The [proof](../../proofs/mo-132289.lean) gets the factorization directly from Mathlib's lift along an open immersion. For the counterexample, take the identity on the coproduct of countably many copies of `Spec (ZMod 2)`. Its underlying space surjects continuously onto discrete `ℕ` by the coproduct index, so it is noncompact. An affine open containing the image of the identity would be the whole space and would be compact.

Upstream `a8207d39a6d9db03c45159aa2064a6146d182f34` contained the exact statement blob `a523b97f8824bdc6aa3b83e5595275cf049ab04b` and no proof. The stock checker accepted and audited only `propext`, `Classical.choice`, and `Quot.sound`. [Site receipt 28374](https://lefttosolve.com/r/28374) records the submitted path, Git blob `000c78eb77612f04f1bd50af6a1e0a119c8e727c`, and SHA-256 `89ff55b91fc117bf5d0dd178b66b4885f7ae5375510bd8f037077e748a6b01be`. On December 6, [#207292](https://github.com/lefttosolve2/open-math-agents/pull/207292) merged with that exact blob. The site rejected the duplicate submission.
