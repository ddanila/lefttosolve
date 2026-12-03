# A275297

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/31935) asks for at least one representation of every n and at least two outside the stated exception list. An [open batch PR](https://github.com/lefttosolve2/open-math-agents/pull/181342) includes a reduction. [OEIS A275297](https://oeis.org/A275297)

An exact count through 20,000 used two histograms. The first counts x²+y² over pairs obtained by taking each possible square t² and each y from 0 through floor(t²/2), then setting x=t²−2y. The second counts z²+w³ over nonnegative pairs with z≥w. Convolving the histograms counts every permitted ordered quadruple exactly once. There were no zero counts and the 22 singleton counts matched the statement's exception list exactly.

There is a scaling injection from the representations of n into those of 4096n. Multiply x, y, and z by 64 and w by 16. The four summands scale by the same factor, the inequality z≥w is preserved, and x+2y remains a square because 64 is a square. Thus any witness or pair of witnesses gives the same lower bound along an infinite multiplicative family. This leaves the uniform claims for integers outside those families open.
