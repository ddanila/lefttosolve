# A401047

[OEIS A401047](https://oeis.org/A401047) counts pairs of distinct translation-and-reflection classes of finite integer sets of diameter n that share a distance multiset. The platform search found no registered statement or proof PR for this entry. The source's positivity assertion follows from a direct construction, which also gives a linear lower bound.

For n≥12 put b=n−3 and A={0,1,3}. For each integer j with 4≤j<b/2, let B={0,j,b} and B'={0,b−j,b}. The sums A+B and A+B' are direct, since successive elements of B and B' are more than three apart. The generating polynomial of each sum set is the product of those of the two factors. Reflecting B preserves its Laurent autocorrelation P_B(x)P_B(x⁻¹). Therefore the two sum sets have the same distance multiset.

The two sets are distinct because their first elements above 3 are j and b−j. They are also inequivalent under reflection. Reflection about the diameter replaces A by {0,2,3}, so the reflected set lacks 1, whereas both constructed sets contain 1. This observation also prevents identifying pairs for different j by reflection. The smaller of the two first elements above 3 recovers j. The construction gives at least floor((n−4)/2)−3 distinct pairs.

At n=11 the sets {0,1,2,6,8,11} and {0,1,6,7,9,11} give a pair. Exact enumeration of normalized subsets modulo reflection through diameter 16 reproduced the counts 0 through diameter 10 and 2, 6, 12, 16, 37, 55 at diameters 11 through 16. Direct distance comparisons also checked the j=4 construction through diameter 100.
