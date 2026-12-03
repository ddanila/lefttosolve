# A401737

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/82077) asks whether every nonnegative color appears on the diagonal of the greedy no-square coloring. [OEIS A401737](https://oeis.org/A401737)

The [open reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/143738) gives a simultaneous-witness test. The diagonal reaches at least k at n if and only if each color c<k has an earlier y with T(y,y)=T(n,y)=c, using symmetry for the other off-diagonal corner. Its first step supplies witnesses for colors 0 through 6 on two residue classes modulo 32. The missing step is to find simultaneous witnesses for arbitrarily large thresholds.

A direct greedy computation of the square through coordinate 240 reproduced the first diagonal occurrences of colors 0 through 10 at 0, 1, 3, 6, 12, 22, 28, 47, 102, 118, and 239. It also checked the published characterization of color zero by x AND y = 0 throughout that square. The same computation rules out extending that characterization by a general doubling identity for all colors, since T(3,2)=1 but T(6,4)=2. Diagonal unboundedness remains open.
