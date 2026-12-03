# A078466 screening

The [OEIS conjecture](https://oeis.org/A078466) predicts that every seed ((1,n)\), with (n>0\), reaches one of two cycles. The merged R1 reduction separates boundedness of these orbits from classification of coprime cycles. [PR #177580](https://github.com/lefttosolve2/open-math-agents/pull/177580) is active on the boundedness side.

## Accelerated transition

Let (a,b\) be distinct odd entries of the current pair. Put (d=|a-b|/2\) and write (d=2^s u\) with (u\) odd. If (d\) is odd, one step takes the pair to ((b,d)\). If (d\) is even, the first three steps give
[
(a,b)\longmapsto(b,d)\longmapsto(d,b+d)\longmapsto(b+d,b+2d).
]
The two new coordinates are odd and their half-difference is (d/2\). Repeating these triples (s\) times and then taking one more difference step yields
[
(a,b)\longmapsto\bigl(b+4(d-u),u\bigr)
]
in exactly (3s+1\) steps. The odd part (u\) is the new second coordinate. The first coordinate is congruent to (b\) modulo (u\), so this transition preserves the gcd of an odd pair. The case (a=b\) instead goes to ((b,0)\).

Direct iteration agreed with this formula on all 62,250 ordered pairs of distinct positive odd integers below 500. A separate exact scan found that all seeds ((1,n)\) with (1\le n\le100{,}000\) enter a known basin. Of these, 35,163 enter the ((1,1)\) basin and 64,837 the ((1,2)\) basin. The accelerated transition can grow the first coordinate, so this formula alone leaves both eventual boundedness and classification of arbitrary coprime cycles unresolved.
