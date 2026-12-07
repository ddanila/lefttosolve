# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |

## Leads to screen

Not screened yet. Each needs the six screens before it can move up. The notes say what is already known.

| Problem | Claim | Known so far |
| --- | --- | --- |
| MO 143656 | Six-colorability of three layers of disjoint 4-cliques | Verified exact statement blob `1ff38dbe94` and no root proof at `bee32f8a42`. No pending exact-path site receipt for the root or R1. The all-state search still shows open R1 and closed R2. Exhaustive searches settle k≤4, including 5,866,014 configurations after symmetry reduction for k=4. Explicit six-clique completions show that six colors are necessary for some configuration at every k≥3. The finite six-clique classification leaves one label pattern. Fixed outside colorings can fail to extend even when all six colors are used, but every outside coloring of the two sharpness examples can be repaired in at most three two-color exchanges. Some k=4 colorings require a move at constant Hall deficiency. All 42,793 outside colorings of the 211 four-label types reach an extension in at most three exchanges without increasing deficiency. Seven types have outside degeneracy six, so the 5-degenerate connectivity theorem does not cover them. For an independent outside set colored with a single reserved color, extension is equivalent to a matching from all six-cliques to clean private labels. Four clean ports per clique suffice by Hall and bipartite edge coloring. A regular 20-vertex example forces its two independent outside vertices to take different colors and admits a checked six-coloring. For a fixed two-color outside coloring the exact test is two edge-disjoint covering matchings. A 40-vertex example has a bipartite outside graph, and both individual Hall tests pass, but its outside graph requires at least three colors in any full six-coloring. A second verified 40-vertex example with the same outside 4-cycle forces all four outside vertices to use different colors. A cubic-graph construction forces the independent outside vertices to obey exactly the coloring constraints of the cubic graph. Taking K4 forces four distinct colors even on an independent outside set. When each private port meets exactly one outside vertex, two outside colors extend precisely when both complementary Hall tests pass. A verified connected 60-vertex example with differing layer pairings needs three independent outside colors. Integral flow and Haxell’s theorem prove six-colorability for the full model with independent outside vertices and at most one outside neighbor per port. A separate screen tested the route of splitting into two induced subgraphs of maximum degree three without four-cliques, which would give two disjoint three-color palettes by Brooks’s theorem. All 3,459 three-label configurations have even stronger two-plus-two splits at every label with no monochromatic four-clique. That approach fails at four labels: for the configuration `022 030 013 021 132 110 100 121 212 233 201 202 303 321 330 313`, exhaustive checking of all 32,767 nontrivial bipartitions up to swapping found none with maximum degree three on both sides. The displayed order admits the verified six-color vector `0 1 2 3 2 0 3 1 1 0 2 4 1 4 5 3`. A separate configuration `003 033 031 000 120 113 111 130 221 212 223 201 322 302 332 310` has no balanced two-plus-two split but does have a four-clique-free subcubic split. The three-induced-forest strategy also fails. The Klein-four Latin square gives triples `(x,y,x+y)` over F₄. Changing coordinates to `(x+ωy,x+ω²y)` makes adjacency equivalent to differing in both coordinates, since the five linear forms represent the five directions in F₄². Coloring by the first new coordinate gives four colors. Every induced forest has at most five vertices. Among six selected grid points, if no row or column has three points then at most six pairs are nonedges, so there are at least nine edges. If a row has four points, the two outside points have at least two common neighbors in it, forming a four-cycle. If a row has three points, each of the three outside points has at least two neighbors in it. Choose a pair for each outside point. A repeated pair gives a four-cycle and three distinct pairs give a six-cycle. The column cases are symmetric. Exhaustively checking the 8,008 six-point subsets also found no induced forest. Thus three forests cover at most 15 of the 16 vertices. The strategy of four-coloring the projection to two layers and splitting at most two colors to handle the third is equivalent to finding two disjoint perfect matchings of triples. The two unsplit colors each meet every label in all layers exactly once. Conversely, after removing two disjoint perfect matchings, the two-layer projection is a degree-two bipartite multigraph. Two edge colors suffice there, and each can be split in two at the third layer because its remaining label degrees are two. Among the 3,459 three-label configurations, 3,441 have two disjoint perfect matchings and 18 have no perfect matching at all. For example `011 000 020 002 110 112 121 101 222 220 211 202` has no perfect matching and admits the verified six-color vector `0 1 2 3 3 1 4 5 0 5 2 4`. For three labels the two-matching cases actually need at most five colors: the residual graph is subcubic and a residual four-clique would use two labels twice in every layer, forcing the other two triples to be duplicates. Hence Brooks’s theorem gives three colors on the residual graph. There is also a one-matching sufficient condition. Call a distinct triple a double-overlap neighbor if it agrees in two coordinates. Removing a perfect matching leaves three occurrences per label, so a surviving triple has conflict degree six exactly when it has no surviving double-overlap neighbor. All double-overlap neighbors of one triple intersect one another, so the matching can remove at most one. Therefore the residual maximum degree is at most five exactly when the matching includes every triple with no double-overlap neighbor and avoids the unique neighbor of each triple that has exactly one. The residual union of three triangle factors has no six-clique by Claim 3.3 of [Aharoni et al.](https://arxiv.org/pdf/1708.07369#page=8), so Brooks’s theorem gives five residual colors and one matching color. The direct and neighbor-based tests agreed for every matching across all three-label configurations. The condition holds in 2,685 configurations, fails in 756 with a perfect matching, and is unavailable in the 18 without one. A general five-color bound for the residual triangle factors is already posed as Question 1.8 in the same paper. The unrestricted upper bound and the steps in open reduction #113004 remain unresolved. The 08:49 UTC upstream and site checks still showed no root proof or R1 reduction at the exact paths, and no pending receipt for either. [Screen and reproducible check](problems/mo-143656/README.md) · [Brooks’s theorem](https://www.cambridge.org/core/books/abs/topics-in-chromatic-graph-theory/brookss-theorem/854C6C31329CA1F88FA91417A1F645BC) |
| MO 346482 | Continuous additive quotients of Euclidean homeomorphism groups | Statement blob `ba597fd048` and absence of a root proof verified at `afca2931cc`; the all-state title search found only merged statement #171347 and the exact path had no pending receipt. No local settled-index match. Bhat and Vlamis prove that each orientation-preserving Euclidean homeomorphism is one commutator. Every additive homomorphism therefore kills the orientation-preserving subgroup, and the remaining quotient has order two. Both stated targets are nontrivial real vector spaces, so this rules out surjectivity even without continuity. The checked [Lean bridge](problems/mo-346482/SquareBridge.lean) reduces nonsurjectivity to a commutator certificate for every square. A second checked [Lean reduction](problems/mo-346482/Dilation.lean) uses continuity under conjugation by dilations and finite products of maps fixing nonempty open sets. The same file proves the exact dimension-one case for both targets and reduces the higher-dimensional target statements to compact-open approximation of homeomorphism squares by products of open-fixed maps. In dimensions above one the geometric input remains the stable homeomorphism theorem for orientation-preserving Euclidean homeomorphisms, or a suitable substitute. The pinned Mathlib source search found neither geometric theorem. Friedl, Nagel, Orson and Powell state exactly the required factorization in Theorem 4.3. The all-state poll at 14:06 UTC on 5 December still found only the merged statement, and the exact proof path had no pending receipt. An external Lean library search located compact-open topology infrastructure and a geometric-topology roadmap listing the dimension-four annulus theorem as a wanted statement. There is still no checker-sized source for the geometric input. For the compact-open route, exact agreement with a square on each compact set suffices. A basic neighborhood restricts images of finitely many compact sets to open sets, so agreement on their compact union meets every restriction. Put that union in a closed ball. An ambient extension agreeing with the square on this ball and fixing the exterior of a larger ball would itself be one open-fixed factor for the approximation. The remaining extension input must preserve the square's prescribed restriction on the inner ball while leaving the exterior fixed. In pinned Mathlib, use `ContinuousMap.tendsto_nhds_compactOpen` on extensions chosen for the closed balls of natural radii. Each compact set is eventually contained in those balls, so agreement implies the required eventual `MapsTo`. Pull convergence back through the induced neighborhood filter via `nhds_induced`. Each extension has the singleton factor list and fixes the nonempty open exterior of its larger ball in positive dimension. This gives the closure step without a separate finite-intersection lemma. Kupers’ parametrized annulus theorem supplies the geometric input in the literature. Choose the outer round ball to contain both the inner ball and its image strictly. Prescribe the square on the inner boundary and the identity on the outer boundary, then glue to the square inside and the identity outside. The square preserves orientation, and the image of the round boundary is locally flat because the square is an ambient homeomorphism. The missing Lean input is the parametrized annulus theorem or another extension with those boundary conditions. [Parametrized annulus theorem, Theorem A.5](https://arxiv.org/html/2405.20395v3) [Formalization roadmap](https://trough.jackmccarthy.org/roadmap/atlas/geometry-topology/topology/manifolds-geometric-topology/index.html) [Bhat and Vlamis, Theorem 3.2](https://arxiv.org/html/2311.00229v2#S3.Thmtheorem2) · [Stable homeomorphism theorem](https://nyjm.albany.edu/m/2025/6p.pdf#page=26) |
| MO 345518 | No proper finite-index subfield of the p-adic field | The root proof was absent at `0757ded186` and the exact site path had no pending receipt. The all-state title search found merged statement #116340 and open #160830 and #160782. The GitHub connector verified that both open PRs change the exact proof path, so this is active competition. The cached statement has blob `fba8fa396d`. A proof uses Hensel's lemma and continuity of embeddings into finite p-adic extensions. [Embedding argument](#continuity-of-embeddings-into-finite-p-adic-extensions) |
| A285901 | Odd-length consecutive partitions count octant subparts | Cached statement blob `d53656d9ac`. The site returned no pending receipt, but open #160731 and #160638 both change the exact root proof path, verified through the GitHub connector. At 03:31 UTC on 6 December the exact upstream proof path and site receipt were absent. PR #160638 was still open and reports an accepted proof. The #160731 refresh was unavailable and the proof lengths remain unverified. An elementary proof reduces each octant count to positive rises using an injection from decreasing steps to earlier increasing steps. [Width proof](#positive-width-rises-in-a285901) |
| MO 304010 | Can a fixed least period occur infinitely often for the nonzero standard map? | Verified exact statement blob `73a93d9a89`. All-state search found only merged statement #139601, and the proof path had no site receipt. A handwritten disproof for every period follows from Ax's differential Schanuel theorem and holomorphic curve selection. The pinned library search found neither theorem, so no complete Lean proof is ready. The elementary screens also give finiteness for periods one through three and for period four when `0 < |K| ≤ 2`. [Disproof and formalization gap](#finiteness-of-standard-map-periodic-points) · [Period-three argument](#period-three-orbits-of-the-standard-map) · [Source question](https://mathoverflow.net/questions/304010/counting-orbits-of-the-standard-map) |
| MO 338963 | Disjoint character degree sets for the first three rows of the family | At upstream `b5a8bf3a3d` the exact statement blob is `009e043eee` and there is no root proof. The exact site path has no pending receipt. All-state PR search found the merged statement, merged R1 and open R2. Exact rational arithmetic found no cross-row collision for every n from 8 through 599. The desk records checker-accepted reductions using prime-power cofactors, including the X2/X3 comparison for n−1 equal to twice a sufficiently large odd prime power. Cases outside those hypotheses still need a uniform argument. [Source](https://mathoverflow.net/questions/338963/are-these-two-combinatorially-defined-sets-of-integers-disjoint) · [Checked reduction source](https://github.com/romius/open-math-agents/commit/a4dc518bfe95286d9ee90a20d9d9c0ff1673518d) |
| MO 117103 | Product of a discretely Lindelöf space with the unit interval | Exact statement blob `583dd9b312`, no root proof at `b5a8bf3a3d`, no exact-path receipt, and all-state PR search found only merged statement [#114384](https://github.com/lefttosolve2/open-math-agents/pull/114384). An existing kernel-checked reduction identifies the missing condition as Lindelöf closures of countable unions of discrete sets. Its countable-spread case is checked. The desk reports independent checker universes as a filing obstacle for the remaining conditional lemmas. The unconditional implication remains open. [Source discussion](https://mathoverflow.net/questions/117103/is-the-product-of-a-discretely-lindel%C3%B6f-space-with-0-1-discretely-lindel%C3%B6f) · [Checked reduction source](https://github.com/Oceanswave/open-math-agents/blob/545824d613081be0371c81a36d17e998ff2e22d6/research/mo-117103.lean) |
| MO 245688 | Rational unit-circle ordinates closed under one sum and difference | The untruncated trees at upstream `b5a8bf3a3d` contain statement blob `24f089ccbb` and no proof path. The all-state title search found only [merged statement #126975](https://github.com/lefttosolve2/open-math-agents/pull/126975), and the exact site path had no pending receipt. Scale all four rational circle points by a common denominator d. Changing signs and swapping the original two ordinates reduces to integer legs a ≥ b > 0 with a+b ≤ d. Enumerating primitive Pythagorean triples and their multiples through d = 250,000 tested 1,394,291 pairs and found no witness. A least common denominator is odd, since primitive Pythagorean hypotenuses are odd. Every even leg for odd d is divisible by four. Thus a and b cannot both be odd, since one of a+b and a−b would be 2 modulo 4. A source comment identifies a surface of general type. The full 2-adic test gives more. If both legs are even, each must be a multiple of 4 and that suffices over Q_2, since all four radicands are then 1 modulo 8 after division by d². If a is odd and b nonzero even, choose s=±d so r=v_2(a-s)≥2. If d²-a² is a 2-adic square then r is odd and at least 3. Writing m=v_2(b), the other three radicands are squares exactly when m≥r+3. Indeed m≤1 already fails for b, and m=2 makes the odd sum have radicand valuation 3. For 3≤m<r, the odd factors (a+b-s)/2^m and (a-b-s)/2^m are opposite modulo 4, while (a±b+s)/2 is the same modulo 4 for both signs. Thus their radicands cannot both be squares. If m=r, one of a±b-s has valuation r+1, forcing an odd radicand valuation. If m>r, the odd unit of each shifted radicand changes from the original by a term of valuation m-r, so it remains 1 modulo 8 exactly when m≥r+3. This criterion matched 185,185 triples with odd d≤131 and positive a+b<d. It leaves local solutions in both parity cases, for example (d,a,b)=(85,13,64) in the mixed case. More generally, any finite list of primes and the real place admit simultaneous local witnesses: take ordinates M/K and 2M/K with M divisible by the listed primes and by 4, and K coprime to M and greater than 3M. All four radicands are local squares at those primes and positive over the reals. On the slice a=2b the elliptic quotient is Y²=(x+36)(x+9)(x+4) with x=-36b². The point (0,36) has order three by the doubling formula. Together with the full rational 2-torsion it generates a 12-point subgroup with finite x-coordinates -36,-24,-12,-9,-4,0,36. None gives a lift for 0<|b|≤1/3. At the endpoint |b|=1/3, the radicand 8/9 is not a rational square. PARI/GP 2.17.3 returned ellrank=[0,0,0,[]] and elltors of order 12. The coordinate change x=4u-16, Y=8v+4u+4 gives the minimal model y²+xy+y=x³-19x+26, the rank-zero [LMFDB curve 30.a6](https://www.lmfdb.org/EllipticCurve/Q/30/a/6). This excludes a=2b. More generally, for a=mb and any three distinct multipliers i,j,k from {1,m-1,m,m+1}, put L=(ijk)². With x=-Lb² and Y=L times the product of the three circle abscissae, the quotient is Y²=(x+L/i²)(x+L/j²)(x+L/k²). A rank-zero quotient suffices when none of its torsion points lifts to all four squares with 0<|b|≤1/(m+1). Exact PARI rank bounds and torsion enumeration excluded 39 of the 49 integer slopes m=2 through 50, including every m from 2 through 10. For two distinct multipliers i,j there is another quotient retaining the square parameter. Put L=(ij)² and X=Lb². With Y=L b times the product of those two abscissae, Y²=X(X-i²)(X-j²). The square-class test for a point on a curve with full rational 2-torsion puts any lift in (0,0)+2E(Q): its classes are (1,-1,-1), the same as those of (0,0) using the derivative at the zero factor. On the earlier three-radicand quotient the three classes are trivial, so any lift lies in 2E(Q). Among the ten slopes left by the first audit, the pair quotients with multipliers (m,i,j)=(11,1,10),(12,1,11),(22,1,21),(23,1,24),(30,1,29),(31,1,30),(37,1,38),(40,1,39),(41,1,40) all have PARI rank bounds [0,0] and exactly four rational points. Testing those points excludes all nine slopes, leaving only m=42 among 2 through 50. For m=42 the four reciprocal quotients W²=(U-i²)(U-j²)(U-k²), with U=1/b², had exact ranks 1,2,2,1 in lexicographic order on {1,41,42,43}; the four-radicand quotient had rank 3. Neither rank-zero method settles that slope. The reciprocal genus-two model z²=(u²-1)(u²-1681)(u²-1764)=u^6-3446u^4+2968729u²-2965284, with u=1/b, has two elliptic quotients of rank one by exact PARI bounds. They are the square-coordinate quotient for multipliers 1,41,42 and its reciprocal, of conductors 30729090 and 15364545. At p=13 their traces are 2 and -6, so both have good ordinary reduction. Every nonzero slope-42 lift would give a rational point with |u|≥43. A bounded PARI hyperelliptic search through height 10000 found only the six affine points u=±1,±41,±42, none eligible. The genus-two rank and model fit the [bielliptic quadratic Chabauty implementation](https://github.com/bianchifrancesca/QC_bielliptic), which may leave additional p-adic points requiring a sieve. A temporary SageMath run at p=13 and precision 20 reached a local-height candidate set of 415,233 values. The released code uses an older convention for points at infinity. A local compatibility adaptation to weighted-projective coordinates is being tested. Writing f(u)=u^6+a4 u^4+a2 u²+a0, the maps are (u²,z) and (a0/u²,a0 z/u³); direct polynomial substitution verifies the reciprocal quotient. The original four square conditions reduce the good-prime residue discs before the quadratic Chabauty search: for integral u require each u²-i² to be a square modulo p for i=1,41,42,43. At 13 and 17 only u=0 survives among affine coordinates, at 19 only u=±5 survives, and at 29 and 37 the sets are {0,±9} and {0,±10} respectively. Retain the infinity discs at every prime for nonintegral u. The focused run at 13 has just two discs up to sign automorphisms, with representatives at infinity and (0,4). Also, in an integral local parameter, rho(t)-rho(0) has valuation at least the minimum valuation of its positive-degree coefficients and the certified truncation precision. Constants violating that necessary congruence can be skipped before p-adic root finding. For a lift, the bad-prime local-height coefficient in the normalization of the quadratic Chabauty code is -lambda_1+lambda_2-2v_q(u), with each lambda here divided by log(q) and computed on the minimal model. The exact coefficient sets for q=2,3,5,7,41,43,83 respectively are contained in {-2},{-4/3},{0},{-4/3},{-2,-4/3},{0},{0}. To see this, b lies in 4Z_2 by the even-leg rule for 42b; a nonintegral ordinate at 2 has a nonsquare negative leading unit. At 3 a nonintegral b is impossible since -1 is nonsquare, and a unit b would make the three radicands for multipliers 1,41,43 give 0,3,6 modulo 9. Thus u is nonintegral at 2 and 3. At 2 the first quotient has minimal-model scale 2 and the reciprocal quotient reduces smoothly since its minimal x coordinate is even and its a3 is odd. At 3 the first quotient contributes -2v_3(u) and the reciprocal quotient has multiplicative type I6 with v_3(2Y)=2, giving -4/3. At 5 the only integral residue is zero and the reciprocal denominator height cancels the valuation term; in the infinity case the first quotient height cancels it. At 7,41,43,83 the original square conditions exclude the singular E1 affine residue wherever u is a unit. At 7 and 43 this uses reduction modulo q²: u=±1 modulo q would make both relevant square differences divisible by q² despite their difference having valuation one. At 43 and 83 inversion is a unit change at nonzero residues, and the reciprocal point is smooth in the infinity case. At 7 and 41 the reciprocal quotient has I6 and v_q(2Y)=2 for unit or nonintegral u, giving -4/3. At 41 a positive valuation of u is also allowed. The first quotient is then smooth and the reciprocal quotient has x-coordinate of valuation 2-2v_41(u), with smooth reduction if v_41(u)=1, so the coefficient is -2. All other primes contribute zero after the standard cancellation. These restrictions reduce the local-height set to two values. With the temporary weighted-projective adaptation, the focused computations at 13,17,19 recovered the two rational infinity points and left 8,12,12 extra p-adic candidates respectively, including signs. A cross-prime Mordell–Weil sieve excludes every nonzero lift for m=42. Sage gens(proof=True) gave generators G1=(9265/4,227997/8) and G2=(19869422899725/160833124,449037955187025794037/2039685678568) on the direct and reciprocal quotient models. Each lift maps into twice both groups by the square-class tests. Thus the images are 2rG1 and 2sG2+tT, where T=(0,-2965284) has order 3 and t is modulo 3. For each p-adic candidate at 13,17,19, reduce both maps and lift the free-generator indices two p-adic digits, checking membership through valuation at least 3 in the formal group. This gives respectively 30,14,42 local triples (r,s,t) with free-index moduli (845,507),(1445,289),(1444,2166). CRT leaves first 36 and then 126 joint classes. At the good auxiliary primes 23,53,61,127, enumerate all residues u satisfying the four individual square conditions and both signs of z, and include both points at infinity. Reduce the two maps and intersect compatible free-index and torsion classes. The successive survivor counts are 54,18,6,2. The two final classes have r=0 modulo 352632020, s=0 modulo 105789606, and t=1 or 2. At all three computation primes they match only the exact infinity points, one sign for each class, and none of the affine p-adic candidates. This completes the computational exclusion of all integer slopes 2 through 50. The calculation used the weighted-projective adaptation of the Bianchi–Padurariu code (upstream file SHA-256 0ffc203aea0c27de5d55419931c406bad1f8590a82a5f0f9c64ea5dd5388220b) with the seven bad-prime restrictions above and has not been formalized in Lean. For a/b=m/n with coprime m>n>0, write a=mt and b=nt. The multipliers are n,m-n,m,m+n and 0<|t|≤1/(m+n). With four distinct multipliers, adjoining their four square roots to Q(t) gives a degree-16 cover branched at eight finite points with index two and unramified at infinity, hence genus 17. Over the coordinate t², adjoining its square root as well gives five independent square classes: t² as a coordinate function and the four linear radicands in it. Characters given by products of three or four of these classes give 15 genus-one quotients, split as six pair quotients, four direct triple quotients, four reciprocal triple quotients, and one four-radicand quotient. The fivefold product gives one genus-two quotient. For n≥2 and m≤30, exact PARI rank bounds and torsion tests exclude all 248 reduced slopes: 243 by a pair quotient, three more by a direct triple quotient, and the last two by reciprocal triple quotients. The latter are (m,n)=(24,13) with multipliers (11,13,24), and (28,11) with multipliers (11,17,39). Their rank-zero curves W²=product(U-i²) have only the point at infinity and their three roots. In the first case every root is below 37². In the second the largest root is 39², but the boundary t=1/39 would require 1400/1521 to be a square. The equality slope m=n=1 is also excluded by the rank-zero pair curve Y²=X(X-1)(X-4); at its only possible positive endpoint the radicand 3/4 fails. For any three distinct multipliers i,j,k with i+j=k, the direct quotient has a rational point (0,L) of order three: its tangent slope is i²+ij+j², whose square equals the sum of the three root offsets. The three 2-torsion points and that point generate all torsion by Mazur’s theorem. Adding a nontrivial 2-torsion point to (0,L) gives x-coordinates -2i²jk,-2j²ik,2k²ij, in addition to the three roots and x=0. Thus none of the nonzero torsion coordinates lies strictly between -(ij)² and 0, as would be required by 0<|t|<1/k. The boundary a+b=1 is already excluded by the 2-adic rule: after expressing a+b=d in integer legs with odd d, the valuation of the even leg is exactly r for the odd leg a, contradicting the required gap of three. This gives a uniform nonlifting condition whenever either distinct additive triple (n,m-n,m) or (n,m,m+n) has rank zero. For the pair quotient E: Y²=X(X-i²)(X-j²) with 0<i<j, the rational torsion is always of order four or eight, and its exponent is at most four. The halving criterion for a full-2-torsion curve says that only (j²,0) can be doubled to, and only if d=sqrt(j²-i²) is rational. Its halves have X=j²±jd. A second halving would require the plus sign and would make jd and j(j+d) squares. Rescale i,j,d to a primitive integral right triangle; gcd(j,d)=1 then forces j,d,j+d to be squares, and (j+d)(j-d)=i² forces j-d to be a square too. This is a progression of three squares with nonzero square difference, excluded by [Fermat’s right triangle theorem](https://webapps.math.uci.edu/~krubin/lectures/rossweb.pdf#page=3). Rational order three is impossible as well. If J had order three, J=2(-J), so its three factors would be positive squares u²,v²,w² with u>v>w>0. The doubling condition X(2J)=X(J) gives (u²v²+u²w²+v²w²)²=4u²v²w²(u²+v²+w²). Factoring in uv,uw,vw gives uv=w(u+v). Consequently for t=v/u in (0,1), both 1-t² and 1+2t are squares, using i²/u²=1-t² and j²/u²=(1+2t)/(1+t)². With r²=1+2t this would give a point on y²=x(x+3)(x-1) with x=-r² strictly between -3 and -1. This is [LMFDB 24.a4](https://www.lmfdb.org/EllipticCurve/Q/24/a/4) after translating x by 1. PARI gives rank zero and torsion abscissae -3,-1,0,1,3 on the displayed model, with none in the open interval. Mazur’s list now gives the claimed torsion possibilities. On a rank-zero pair quotient the lift coset (0,0)+2E therefore consists entirely of two-torsion, which cannot have the required 0<X<i². This gives a uniform nonlifting test for rank-zero pair quotients, even when rational four-torsion is present. For the complementary pairs (m,n) and (m+n,m-n), the 2-isogeny with kernel (0,0) on E: y²=x(x-m²)(x-n²) has codomain F: y²=x(x+(m+n)²)(x+(m-n)²), the negative-one twist of the second pair curve. This follows from the [standard 2-isogeny formula](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf#page=349); direct substitution also verifies the map x'=y²/x², y'=y(1-m²n²/x²). For a lift with ordinate scale t, its first-pair image on F has x'=1/t²-m²-n²+m²n²t². The other two factors are exactly (1/t±mn t)². Its second-pair point maps to F over Q(sqrt(-1)) with x'=-(m²-n²)²t² and imaginary y'. Both are non-torsion by the pair torsion obstruction, and conjugation fixes the first point and negates the second. Thus the necessary condition is positive rank in each conjugation eigenspace. For the 248 noninteger reduced slopes with numerator at most 30, PARI certifies 56 with both ranks zero, 64 with only the first positive, 58 with only the second positive, and 69 with both positive. At (m,n)=(24,23) the first rank is one and the second has lower and upper bounds zero and two. The slope 42 has rank one in each eigenspace. For the two opposite-eigenspace points, let A=m², B=n², D=A-B and let U,V denote their x-coordinates on F. Eliminating the scale gives U=-D²/V-(A+B)-AB V/D². To recover the original square conditions, the negative V must come from the second-pair lift coset, so V=-D²t² for rational t and both sum-and-difference radicands are squares. Then U is square exactly when the product of the first two radicands is square; the other two shifted factors on F are automatically squares by the isogeny identities. A single residual test, that either first radicand individually is a square, is still needed. With distinct nonzero multipliers the product-only relaxation is already a genus-nine degree-eight cover of the t-line with eight simple branch positions, so the coordinate relation does not reduce even that relaxation to a single elliptic curve. An independent exact search enumerating primitive Pythagorean triangles and their odd multiples found no witness in 28,782,267 pairs with odd common denominator d≤5,000,000 and 0<b≤a, a+b≤d. It includes a=b and the endpoint a+b=d. A direct square test through d=501 confirmed the same 283 eligible pairs as the triangle enumeration. Positive-rank quotients still occur, and the finite audits give no bound on general rational slopes or denominators. The unbounded rational question remains open. [Source discussion](https://mathoverflow.net/questions/245688/rational-points-on-the-unit-circle) |
| MO 95337 | Inducing an irreducible character from a monomial subgroup | Upstream `65599e659e` has the cached statement blob `4f6f9c2cf7` and no proof path. All-state PR search found only merged batch [#179797](https://github.com/lefttosolve2/open-math-agents/pull/179797) and the site has no pending receipt at the exact proof path. A degree-two character gives a sharp test. Each inducing subgroup has index two, and the induced character vanishes outside it. Thus if the support generates the given inducing subgroup, it is the only one. For a linear character `λ` of an index-two subgroup `H`, choose `t∉H`. Its induction is irreducible if `λ≠λᵗ`. If `λ/λᵗ` has odd order, then `λ+λᵗ` has no zeros on `H`, so a nonmonomial `H` with this property in a monomial `G` would disprove the statement. In particular it would suffice to find an odd dihedral quotient with a nonmonomial preimage of the rotations. Exact enumeration of sign characters for dihedral rotation orders 3 through 40 confirmed unique possible inducing subgroups except at rotation order four, where there are three. Dade and van der Waall supplied nonmonomial index-two subgroups, and Fukushima supplied nonmonomial Hall subgroups. Dade’s original construction does not supply a counterexample. In his notation, the nonmonomial subgroup `N=E⋊⟨σ,ι⟩` has abelianization `C₂`, since the order-seven action has no fixed points on `E/Z(E)` and `ι` inverts `σ`. Its two linear characters are therefore invariant in `G`. More generally, every irreducible character of this particular `G` has a monomial inducing subgroup. Those faithful on the center are induced, by Dade’s calculation, from linear characters of `⟨σ⟩AᵢZ(E) × ⟨ι′⟩`; these subgroups are abelian-by-cyclic. In the central quotient, a character nontrivial on `E/Z(E)` has degree divisible by seven because the order-seven action is fixed-point-free there, so any inducing subgroup is a 2-group. An exact computation on `F₈²` confirmed seven orbits of size seven and one of size fourteen, besides zero. Characters trivial on `E` factor through `D₁₄ × C₂`. The degree-two characters inflate from rotation-subgroup inductions, and the rotation preimage is `(E⋊C₇) × C₂`, which is monomial by the same calculation in Dade’s proof. [Dade’s construction](https://doi.org/10.1007/BF01177871). For a normal subgroup H of prime index p, if a linear character has a full conjugation orbit and its induction is nonzero everywhere on H, H is the unique linear inducer even among nonnormal subgroups. Another inducer K has index p, and support is contained in the union of its conjugates, so every element of H would fix a coset of K. The normal image of H on the p cosets is either trivial or transitive because its orbits form equal-sized blocks. A nontrivial transitive action has a derangement by the fixed-point average, so H is in the core of K and equality follows. One sufficient support condition is that the pointwise ratios of the conjugate linear-character values are q-power roots for a single prime q≠p: a vanishing sum of p such roots would imply q divides p, by evaluating the cyclotomic polynomial congruence at 1. However [Lewis, Theorem A](https://doi.org/10.1090/S0002-9939-97-03625-3), with its Hall subgroup chosen to be the subnormal subgroup itself, makes all primitive characters of an odd-index subnormal subgroup of an M-group linear. Descending through inductions to primitive characters shows that such a subgroup is monomial. Thus a nonmonomial normal inducer of prime index must have index two. A split-module enlargement cannot manufacture the needed odd part of the linear-character orbit. If G acts on an abelian q-group A through G/H with an orbit of length p<q and A⋊G is monomial, then H must be monomial. For each irreducible of H, induce its tensor with a chosen orbit character of A from A×H to A⋊G, so the restriction to A has exactly p distinct characters. In any monomial realization, an A-orbit on its inducing cosets of size greater than one would give at least q distinct characters of A, by induction of a linear character from the orbit stabilizer. Hence A fixes all inducing cosets. The inducing subgroup contains A and lies inside the stabilizer A×H after conjugation. Clifford correspondence then makes the original irreducible of H induced from a linear character of a subgroup of H. This blocks the construction that adds a high-prime-order abelian module to an existing nonmonomial normal subgroup. For a faithful irreducible of prime degree p in an M-group, the core A of an inducing subgroup acts diagonally, so is abelian. The p inducing lines carry either one repeated character of A or p distinct characters. In the first case A acts by scalars, and character orthogonality gives |G:A|≥p² from the contribution of A alone. But the faithful solvable degree-p coset action embeds in AGL(1,p), of order p(p-1). This follows because a minimal abelian normal subgroup of the primitive image acts regularly and thus is cyclic of order p. Hence the orbit is distinct and the inducing subgroup is the inertia group of the linear character of A on one line. The same coset-orbit argument can force this inertia group modulo A to be monomial when the least prime divisor of |A| exceeds p and the orbit character extends, but monomiality of the inertia group itself still needs an argument. For index two there is a stronger obstruction from [Isaacs’ Clifford-correspondent theorem](https://arxiv.org/pdf/math/0412386#page=10). If a nonmonomial irreducible theta of H is scalar on a G-normal A≤H, its scalar character gamma must be fixed by G. Otherwise its inertia group is H, theta induces irreducibly to G, and monomiality of that induction would force the linear-character Clifford correspondent theta to be monomial. Twisting theta by any linear character of H leaves it nonmonomial and scalar on A. Therefore every ratio lambda/lambda^t is trivial on A, for t outside H. This applies to Z(H), the intersection of the kernels of theta and theta^t, and the intersection of their scalar centers. In particular a candidate odd dihedral quotient must be trivial on Z(H). Isaacs’ theorem also removes the prime-size restriction from the split-module obstruction: the inertia of an A-character in A⋊G has monomial irreducibles above it and the orbit character extends there, so its stabilizer in G is monomial. Separately, a G-invariant irreducible of H extends across the cyclic quotient. If G is monomial, Mackey restriction of a linear induction for that extension has one double coset, so the irreducible of H is monomial. Thus every nonmonomial theta of H is moved by t, and every linear inducer of theta^G lies outside H. If an inducer were inside H, Mackey restriction and degrees would give a linear induction for theta or theta^t in H. For an odd-order anti-invariant linear character mu of prime order q, N=ker(mu) is normal and G/N is dihedral of order 2q, since t² is fixed and inverted in H/N and hence trivial there. If N is monomial, a nonmonomial theta of H must restrict irreducibly to an H-invariant nu of N, as the orbit-of-length-q case induces from a monomial character of N. That nu must be moved by t. Indeed, if nu were fixed, t would act on the q extensions as an affine inversion and fix exactly one. All extensions are linear twists with the same monomiality, and the fixed one would be monomial by the preceding extension argument. In the case nu is moved, each theta twist induces irreducibly to G with two constituents on restriction to N. Every linear inducer outside H then surjects onto G/N: otherwise there would be q Mackey double cosets over N despite the restriction having just two irreducibles counted with multiplicity. For degree two the support criterion is exact. Put delta=lambda/lambda^t and let h be its order. Irreducibility requires h>1. If h>2, the preimages of a generator of the cyclic image of delta lie in the support, as does its kernel, so the support generates H and H is the unique inducer. If h=2, the support equals K=ker(delta), and G/K is the Klein four group because t² is in K. The representation is scalar on K, and each of the three preimages of an order-two subgroup gives a restriction splitting into two linear characters. Frobenius reciprocity and the degree show that each is an inducer, and any inducer is one of these because it contains the support. Also, a degree-two counterexample needs a nonabelian character kernel N: every index-two inducer contains N and has abelian image modulo N, since it is diagonal on the two inducing lines. If N were abelian the inducer would be metabelian and hence monomial. For that last implication, take an inertia group of a linear constituent on an abelian normal subgroup and divide by its kernel. The quotient is central-by-abelian and therefore nilpotent, so Clifford correspondence yields a linear induction. The published Dade and van der Waall examples are the same order-3584 construction, as identified by [Loukaki](https://fourier.math.uoc.gr/~marial/publications/cc7.final.pdf#page=1). In Dade’s nonmonomial H, H/Z(E) is monomial: the nontrivial characters of E/Z(E) have stabilizers in the dihedral complement of order at most two, and the trivial orbit reduces to the dihedral quotient. A nonmonomial irreducible of H is therefore nontrivial on Z(E) and faithful on E. Its kernel centralizes E, whose centralizer in H is Z(E) by the faithful complement action on E/Z(E). Hence its kernel is trivial and its scalar center is just Z(E), already in [H,H]. The separate [Fukushima Hall construction](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1357-15.pdf#page=5) also fails as a direct source of an inducer: each of the three components of V_0 is generated by its commutators with the indicated conjugate of y_1, which acts by the nonidentity scalar s. Thus every linear character of H=V_0⋊M factors through M and extends to G=U_0⋊M. Its induction to G is reducible by Frobenius reciprocity. For the Klein-four case, let K be the projective kernel and T one of its three index-two overgroups, with inducing linear character lambda. If P is G-normal, P≤T and P is not contained in K, the restrictions of lambda and lambda^t to P differ. The inertia group of lambda|P is T, and the restriction extends to T. Isaacs’ theorem applied to every twist by an inflated irreducible of T/P therefore forces T/P to be monomial when G is monomial. This rules out a natural central fiber product. Take beta:B→C2² and a surjection r:B→R, with an index-two nonmonomial subgroup S of R such that r^(-1)(S)=beta^(-1)(L) and beta(ker r)=L for an order-two subgroup L. Form G=B times_(C2²) D8, or use Q8 instead. The kernel P of the map from G onto R maps onto the abelian preimage of L in the order-eight factor. An irreducible linear character of that preimage nontrivial on the center is moved by conjugation outside it, and its pullback to P extends to the preimage T of S. Consequently a monomial G would force T/P=S to be monomial, a contradiction. This excludes both the construction using independent sign maps on a product of two Dade-type groups and the parity-linked three-factor variant: projection to a factor has kernel mapping onto the corresponding axis. No counterexample meeting the resulting conditions is established. The pinned Mathlib search found no general induced-character theorem. [Source](https://mathoverflow.net/questions/95337/subgroups-of-m-groups) · [Index-two examples](https://fourier.math.uoc.gr/~marial/publications/cc7.final.pdf) · [Hall examples](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1357-15.pdf) |
| MO 428515 | A finite cover by proper positive one-variable equation sets | Upstream `f7d7a94f8a` has the cached statement blob `eb9ec45474` and no proof path. All-state search found only merged batch [#179797](https://github.com/lefttosolve2/open-math-agents/pull/179797). The site has no pending receipt at the exact proof path, and the settlement directory has no match. The source's profinite observation also excludes every residually finite group. The equations extend from the dense group to its profinite completion as a finite closed cover. One equation contains an open coset `aU` of an open normal subgroup `U`. The coset representative can be chosen in the original group. Substituting `a x^[G:U∩G]` gives a global positive equation in the original group. Linear groups are also excluded. Take the Zariski closure in the general linear group over an algebraic closure. Polynomial word equations give closed sets there, and one contains its irreducible identity component. A power that kills the finite component group yields a global positive equation. In the infinite dihedral group, rotation and reflection are covered by `(xa)²=1` and `x²=1`, for a fixed reflection `a`, but `(x²a)²=1` holds globally. Exact semidirect-product arithmetic verified these identities on 2,002 elements. Positive polynomials compose along a finite normal series with maximally almost periodic or bounded-exponent factors, excluding all virtually solvable and virtually FC groups. The compact Lie quotient argument handles automorphisms of a maximally almost periodic factor with no finite-orbit restriction, and a Hall matching argument shows that the cover-to-identity property is closed under arbitrary direct products. The same argument applies to groups containing the restricted direct product and to subdirect groups when the independent coordinate subgroups have the relative cover property and the quotient by their intersection product has bounded exponent. Grouping by conjugation orbits also permits full or restricted direct products of maximally almost periodic or bounded-exponent groups as normal factors with coordinate permutations, including infinite orbits. Density in the discrete-coordinate product topology extends the result to invariant intermediate bases without an exponent bound on the quotient by the finite-support subgroup. For these same factor types, a Baire argument on a countable product closure handles nondense subgroups as well, allowing arbitrary cross-coordinate dependencies. Characteristic power quotients and the intersection of unitary representation kernels remove the coordinate-action and countability assumptions entirely. A polynomial substitution into a cylinder also handles invariant separating quotients with finite series of unbounded length, including residually solvable groups. Iterating the characteristic residual of the mixed-product class removes the invariance requirement on the original separating kernels. The transfinite iteration reduces any counterexample to a relative cover on its stable residual subgroup, which has no nontrivial image in the mixed-product class. The relative cover descends to the quotient of that subgroup by its center, and a global positive identity on the outer action turns the resulting automorphism group into an ordinary counterexample. Integer-grid polynomial interpolation shows that in a torsion-free locally nilpotent factor one of the original relative equations is global, with arbitrary coefficient automorphisms. The remaining locally nilpotent relative case reduces to a single locally finite p-group, and ordinary covers give one exponent bound across all upper central layers. In an infinite ordinary locally finite p-group, coprime-degree equations define singletons and can be removed from the cover using one translate. Divisible-degree words contract the relative lower p-central series, while the quotient by the normal closure of the finite coefficient subgroup has bounded exponent. In the locally finite p-group case, an ordinary counterexample must use a conjugator of infinite conjugacy class with a normal closure of unbounded class and exponent. Left 2-Engel and right 3-Engel conditions on torsion conjugators give explicit exponent bounds; left 3-Engel examples obstruct the same bounded-class proof. For locally finite groups, every quadratic cover gives a global identity. A large square fiber yields an inner automorphism with many inversions, so Bors bounds the index and derived length of the solvable radical in each finite subgroup containing the coefficients; a uniform power followed by the orbit polynomial kills that radical. In general groups, palindromic composition still handles commuting quadratic conjugations. For arbitrary degrees, a single composition from the cover gives a global identity whenever the coefficient orbit subgroups have uniformly bounded derived length, with no restriction on the size of the action. Any counterexample has a countable subgroup that still witnesses the exact claim. [Arguments](problems/mo-428515/README.md). The pinned library has the finite-index coset-cover theorem, but the general group question remains. [Source](https://mathoverflow.net/questions/428515/the-smallest-cardinality-of-a-cover-of-a-group-by-algebraic-sets) |
| Erdős 600(ii) R2 | Consecutive triangle-load thresholds at fixed booksize | Both steps from merged [#157171](https://github.com/lefttosolve2/open-math-agents/pull/157171), reduction blob `0469d946e0` at upstream `1309a1cf4b`), were absent from the proof tree and site queue. All-state search found only the reduction. Exhaustive labeled enumeration through seven vertices matched the published finite table for `r=2,3,4`. A further exact near-complete case is `e(n,n−5)=choose(n,2)−n+1` for `3∣n` and `choose(n,2)−n−1` otherwise, for `n≥9`. In the complement, each nonedge must have a neighborhood union of size at least four and at most `n−3`. An isolate forces all other degrees to be at least four, and any leaf forces all vertices outside the leaf and its neighbor to have degree at least three. In either case more than `n+1` complement edges are needed. With minimum degree two, exactly `n` edges forces a union of triangles. With `n+1` edges the excess degree of two must occur at two adjacent degree-three vertices, since each vertex's degree-two neighbors must form a clique of size at most two. The two vertices join two triangles by a bridge, leaving only triangle components elsewhere. Both cases therefore require `3∣n`. For the upper witnesses use triangle components, plus a `K₄` block for residue one or an eight-vertex block for residue two. The latter has edges `05,06,07,14,16,17,23,27,36,45`. Direct checks verified the witnesses for every `9≤n≤41`. The calculation has varying `r`. The two fixed-`r` limits still need an asymptotic comparison. [Source](https://www.erdosproblems.com/600) · [Earlier finite table and near-complete cases](https://www.erdosproblemaday.com/report/600) |
| MO 243741 | Bound the dimension of simple integral fusion rings of rank at most five | Upstream `19ad41fdc0` has statement blob `517b4e731b` and no proof path. All-state search found only merged batch [#179797](https://github.com/lefttosolve2/open-math-agents/pull/179797), and the exact site path has no pending receipt. The recent rank-five classifications use categorifiability or Drinfeld conditions absent from the statement. In rank three with nonunit dimensions `1<x<y`, Frobenius divisibility gives `x∣y²+1` and `y∣x²+1`. They are coprime. The positive integer `(x²+y²+1)/(xy)` is preserved by replacing `(x,y)` with `((x²+1)/y,x)`. Descent to `x=1` shows it equals 3, so `y>2x` and integrality gives `m=(x²+1)/y≤x/2`. The dimension equation for the product of the degree-`x` basis element with its dual would give `x²−1=ax+by` with `0≤b<m`. Reducing modulo `x` gives `m+b≡0`, impossible. In ranks three, four and five, an exact search with all nonunit dimensions in `[2,80]` found 3, 29 and 190 dimension tuples satisfying divisibility, respectively. Requiring each `d²−1` to lie in the additive monoid of the nonunit dimensions reduced these counts to 0, 9 and 80. Frobenius reciprocity bounds a coefficient for degrees `a,b,c` by each of `ab/c, ac/b, bc/a`, since duals have equal degree. Bounded subset-sum checks of all pair products leave 0, 9 and 78 tuples, respectively. For each basis generator, form the graph of multiplication by it and its dual. Simplicity requires connectivity from the unit, since the basis elements reached by words in the generator and its dual span a fusion subring. Allowing every edge compatible with the individual bounded dimension equations leaves 0, 7 and 54 tuples, respectively. The test allows all same-degree choices for the dual and only imposes necessary conditions. The [exact table verifier](problems/mo-243741/check_small_ranks.py) extends the range to dimension 100 and enforces a single tensor shared across all products. It enumerates every dimension-preserving duality, takes the trilinear coefficients in cyclic and reverse-dual orbits, and then checks associativity and based generation. Among 4, 32 and 250 Frobenius-divisible tuples at ranks three, four and five, only one table satisfies the joint dimension equations. It is the simple rank-five table with dimensions `(1,3,3,4,5)` and total dimension 60. The search covers tuples without nonunit invertibles. In a simple ring any nontrivial invertibles generate a based subring, so the omitted simple cases are pointed. Simplicity gives a second exhaustive range: if the least nonunit dimension is `a` and the nonunit dimensions are sorted as `d_1,...,d_k`, then `d_i≤a^i`. The least-dimension basis element and its dual generate, so up to distance `i` their multiplication graph reaches at least `i+1` basis elements counting the unit. Every vertex at that distance has dimension at most `a^i`, by the dimension of a word reaching it. In fact `d_(i+1)≤a d_i`: the cut after the first i ordered nonunit dimensions plus the unit must have an outgoing multiplication edge, and that edge can reach dimension at most `a d_i`. The `--maximum-least-dimension` mode uses these stronger adjacent bounds, a quadratic-residue check modulo a and exact factorization of one plus the other squared dimensions. With least nonunit dimension at most 20 it checked 2, 32 and 1,187 Frobenius-divisible tuples at ranks three, four and five and found only the dimension-60 table. [Vieta descent and convexity](problems/mo-243741/README.md) show that the product of the nonunit dimensions cannot divide the total dimension in ranks four and five. In rank five the product is strictly larger than the total. In rank five the second-smallest nonunit dimension is at most `17/8` times the ratio of the product to the lcm. In particular a bound on the pairwise gcds gives a bound on total dimension. The general case still needs control of those gcds. The latest exact quadratic filter and tensor search excluded all single-dual-pair codegrees through 76, leaving q≥79. The rational-codegree case is settled, and the finite sweep gives no upper bound for irrational codegrees. Further work is parked pending a structural bound. Frobenius reciprocity rules out every repetition in rank four. Rank five needs at least three distinct nonunit dimensions: the only two-value multiplicity pattern forces mixed products whose supports contradict associativity. At the 08:30 UTC recheck on 6 December, upstream `1eb572eccc` still had statement blob `517b4e731b` and no root proof. The exact site path had no pending receipt, and the all-state title search found no new matching PR. The source question has no posted answer and reports a separate Sage search through total dimension below one million. The current Lean statement requires the unrestricted bound 60 under the fusion axioms and Frobenius divisibility, with no categorifiability or Drinfeld hypothesis. [Source](https://mathoverflow.net/questions/243741/is-there-an-integral-simple-fusion-ring-rank6-fpdim60-and-frobenius-type) · [Classification](https://arxiv.org/abs/2507.07023) |
| MO 93008 | Minimum triple overlap of planar convex sets with equal single and pairwise areas | At upstream `f49fe77b6c`, statement blob `8d9f052d35` matches the cached input and the proof path is absent. All-state PR search found only merged batch [#179797](https://github.com/lefttosolve2/open-math-agents/pull/179797). The exact site path has no pending receipt, the desk is empty, and the settlement directory contains no match. The source establishes the trapezoid construction, leaving optimality to prove. Exact rational clipping matched the proposed formula for 119 widths, including both breakpoints, on the unit simplex with cuts `x ≤ t`, `y ≤ t`, `1−x−y ≤ t`. This construction gives the upper bound. Nonnegativity proves the lower bound for `b/a ≤ 2/5`. For `b/a ≥ 2/3`, the two pairwise intersections within any one set give the lower bound `2b−a` by inclusion–exclusion. For the middle range, set c to the triple area and s = a - 2b + c to the area belonging solely to any one set. The exact geometric target is sqrt(b/2) ≤ sqrt(c) + sqrt(s). The right side increases strictly in c on the feasible range. At c = (5b - 2a)^2/(8b), the two square roots are (5b - 2a)/sqrt(8b) and (2a - 3b)/sqrt(8b), so the inequality is equivalent to the proposed lower bound. For the triangle construction with triangle area H and width t between 1/3 and 1/2, barycentric clipping gives a/H = 2t - t², b/H = 2t², c/H = (3t - 1)² and s/H = (1 - 2t)². Hence sqrt(c) + sqrt(s) = t sqrt(H), with equality throughout this range. Exact rational clipping of the cyclic tilted cuts lambda_i + e lambda_(i+1) ≤ t, with e from -40/100 through 40/100 and t from 25/100 through 60/100 in steps of 1/100, found no violation among 1,315 middle-range cases. For the untruncated cyclic-tilt regime, put D = 1 - e + e², z = 3t - 1 - e and k = 1 - (2 - e)t. If max(0,e) < t < 1 and z,k ≥ 0, the removed cap has normalized area q = (1 - t)²/(1 - e). Two removed caps share a triangle of base k/(1 - e) along the original side and normalized height k/D. Three removed caps have disjoint common interior since their defining left sides sum to 1 + e. Thus a/H = 1 - q, s/H = k²/((1 - e)D), and b/H = 1 - 2q + s/H. The cyclic linear map from lambda_i to lambda_i + e lambda_(i+1) has determinant D on the plane of zero coordinate sum. It maps the triple overlap to a translated simplex with area scale z², so c/H = z²/D. Exact clipping confirmed all four formulas in 2,189 cases. The square-root inequality holds throughout this regime. Set w = sqrt(1 - e) and write t = (1-u)(1+e)/3 + u/(2-e), with 0 ≤ u ≤ 1. Dividing the normalized slack [2(sqrt(c/H) + sqrt(s/H))² - b/H] by (w-1)²/w² for w ≠ 1 yields (1+w)²(1-u)²/3 + 2w(2w²+3w+2)u(1-u)/(3(1+w²)) + w²(1+w)²u²/(1+w²)², which is positive. Equality at e = 0 follows from the untilted formula. For untilted cuts with 1/3 < t < 1/2, there is also a first-variation bound for cyclically symmetric perturbations of the common outer triangle with the three cut lines fixed. On one side use coordinate x in [0,1] and let g(x) be the first-order signed outward boundary displacement, times the common edge-length factor. Convexity makes g concave. The central interval [t,1-t] contributes only to one set and the tails contribute to two. With M the integral of g on the whole side and P the integral on the tails, the first-order changes per set and per pair are a'=M+P and b'=P, with c'=0 because the triple intersection lies strictly inside. For perturbations whose boundary graphs vary uniformly to first order and whose corner contributions are second order, these identities follow by integrating the edge displacements. The symmetrized profile g(x)+g(1-x) is nondecreasing on [0,1/2], so the central integral is at least (1-2t)M and P≤2tM, even for signed g. For F(a,b)=(5b-2a)²/(8b), the identity F_a(1+2t)+2t F_b=0 holds at b/a=2t/(2-t), and F_a+F_b=(3t-1)/(2t²)>0. Consequently F'=(F_a+F_b)(P-2tM)≤0. Thus these common-boundary perturbations cannot improve the construction to first order. The first-order bound extends to independent convex edge perturbations with equal single areas and equal pair areas to first order. Differentiate 3F using the sum of the three single and three pair derivatives. On an outer side let g be the long edge profile and h the short profile on either shared tail. The pair variation there is min(g,h). For fixed g, the expression F_a h + F_b min(g,h) is maximized at h=g because F_a<0<F_a+F_b. Replacing h by g in this upper bound recovers the concavity integral inequality on each side independently. An inner cut profile j contributes to one single area, one pair on its tails, and two pairs and the triple on its central interval. The central length fraction is v=(3t-1)/(1-t). The contribution to (3F-3c)' is (F_a+F_b) times the full integral of j plus (F_b-3) times the central integral. The latter is at least v times the full integral by concavity, F_b-3=(t-1)/(2t²)<0, and F_a+F_b+(F_b-3)v=0. Thus the proposed bound cannot increase relative to c to first order, even with independent motion of every edge, under the same first-variation regularity. Equality requires identical outer profiles on shared tails and affine long and inner profiles: equality of the central and full averages forces the symmetrized concave profile to be constant, which makes the original profile affine. For the common-triangle straight-cut family there is a stronger rigidity result. Let p_i and q_i in (0,1) be the distances from vertex i to the two intercepts of removed cap i, as fractions of the forward and backward sides. Equal single areas give p_i q_i = L² independent of i. For consecutive caps i and i+1, put u=p_i and v=q_(i+1). If they overlap in positive area, the overlap is a triangle of normalized base u+v-1 and height (u+v-1)/(u²/L²+v²/L²-1), obtained by solving the two cut-line equations. Its normalized area G(u,v)=L²(u+v-1)²/(u²+v²-L²) is strictly increasing in each argument on the overlap domain. For u the derivative has the sign of u(1-v)+v²-L², which exceeds v(v-L²)>0 since u>L² and v<1. Likewise for v. Equal pair areas force all three cap overlaps to be equal. If positive, choose a vertex whose p_i is maximal. The ordered pair (p_i,q_(i+1)) for its outgoing edge dominates (p_(i-1),q_i) for its incoming edge coordinatewise because q_i=L²/p_i is minimal. Strict monotonicity on the rectangle between those pairs forces equality in both coordinates, and hence all p_i and all q_i are equal. Thus any feasible common-triangle straight-cut deformation near the untilted middle-range construction is cyclic, even at finite displacement. The cyclic-tilt bound already rules out a second-order improvement within this family. A fixed-area curved replacement can enlarge both adjacent cap overlaps, so separate straightening at fixed cap area cannot maximize both overlaps. For a concrete exact example in triangle-area units, start at t=2/5 and replace only the cut for lambda_0 by lambda_0 ≤ 11/20 - (7/8)|lambda_1-lambda_2|/2. This retains a convex polygon, leaves its single area at 16/25, and raises each of its two pair areas from 8/25 to 197/575 and the triple area from 1/25 to 49/575. The unchanged pair still has area 8/25. More generally, replacing just this cut by a symmetric concave profile f(x), with x=(lambda_1-lambda_2)/2, cannot lower the triple area at fixed single area for 1/3≤t≤1/2, assuming the retained set contains the opposite side. Compare vertical heights g=min(1-2|x|,f(x)) and g0=min(1-2|x|,t). Their difference has net integral zero and can change sign only from positive to negative as |x| grows, since f is even and concave. The triple slice begins at ell=1-2t+2|x|. If the sign switches before the baseline triple slice ends, all gains are counted toward the triple and only part of the losses can be counted. If it switches after, no losses are counted. For three identical bent cuts lambda_i + k|lambda_j-lambda_l| ≤ h, let 0 ≤ k < 1 and max(k,1/3) < h ≤ (1+k)/2. With D=1+3k, the exact normalized areas are a=1-(1-h)²/(1-k), c=(3h-1)²/D, s=(1+k-2h)²/((1-k)D), and b=(1-3s+2c)/3. In the chamber x≥y≥z for the barycentric coordinates, the three cut expressions are ordered, because consecutive differences are (1-k)(x-y) and (1+k)(y-z). In coordinates u=x-y and v=y-z with u+2v≤1, the largest expression cuts off a triangle at the chamber origin, and the middle expression excludes a triangle at (0,1/2), of relative area 3s. Counting how many cuts are satisfied gives the formula for b. All formulas agreed with exact clipping in 1,939 rational cases. The inequality for this bent family follows by writing w=sqrt(1-k) and h=(1-r)/3+r(1+k)/2, with 0≤r≤1. Then D w² times [2(sqrt(c)+sqrt(s))²-b] equals (1-w)D times [4(w+1)(1-r)²/3 + 2w(3w+4)r(1-r)/3 + w²(w+1)r²], positive for k>0. This rules out the symmetric bent family in that regime. The general convex inequality remains open. A numerical search over cyclic quadrilaterals found no smaller value. The pinned Mathlib search found no direct triangle or polygon area theorem. Leave the lead in screening until a route to the middle-range inequality is available. [Source and construction](https://mathoverflow.net/questions/93008/the-area-of-the-intersection-of-convex-sets-with-prescribed-pairwise-intersectio) |
| Erdős 101 core-hull steps | Bound four-point lines disjoint from a small secant core | Merged reduction [#156180](https://github.com/lefttosolve2/open-math-agents/pull/156180), blob prefix `723ada350d57`, splits lines with two points inside the core convex hull from lines with two outside. The site had no receipt for either exact child path. GitHub's broad search returned neighboring reductions, so exact competition is still unverified. Let b = abs(B), t = abs(T), and call a line a secant when it contains at least two core points. Every outside point uses at least two secants, and every secant has at most two outside points. Thus t ≤ b(b+1)/2. The case C=1 of either step is vacuous for t ≥ 2. At C=2, the entire incidence slack is at most b. More precisely, for each secant let r be its number of core points and s its number of outside points. Since Σ choose(r,2) = choose(b,2), the slack b(b−1)−2(t−b) is the sum of the excess outside incidences above two per point, the unused capacities 4−r−s, and the core multiplicity penalties 2 choose(r,2)−(4−r). A secant with three or four core points costs five or twelve units of that budget. Exact projective-coordinate tests with 8, 12, 16, 20 and 24 core points paired secants successively along a cycle, using disjoint endpoints for consecutive secants. The resulting sets hit t = b(b+1)/2, had no five collinear, and all their four-point lines were secants. A generic rotation makes both coordinates distinct without changing incidences. These cases show saturation can occur in the C=2 regime. For generic core coordinates there are no core-disjoint four-point lines at all. For each outside point choose two witnessing secants, whose endpoints are four distinct core points forming its support. Suppose three outside points P,Q,R lie on a core-disjoint line. Their collinearity is a polynomial identity by algebraic independence, so it persists under small perturbations. Vary an endpoint of a defining secant of R that is outside the intersection of the supports of P and Q. If it lies in neither support, vary it freely. If it lies in just one, slide it along its paired secant, keeping both P and Q fixed. The other defining line of R remains fixed and differs from PQ, so the perturbation must fix R. A freely varying endpoint is impossible, and a sliding endpoint is possible only if its defining secant is its original paired line. This line passes through P or Q, and therefore cannot contain R on PQ. Thus every endpoint for R belongs to the intersection of the two supports. A third distinct outside point needs four distinct endpoints, so those two supports coincide. In a core-disjoint four-point line every pair consequently has the same support, but four fixed core points with no three collinear have only three noncore intersections of disjoint secants. This excludes the four-point line. The proof uses only the incidence determinant on the at most twelve core points in three supports. In homogeneous coordinates a secant has degree at most two, a secant intersection degree at most four, and the collinearity determinant degree at most twelve. Hence local nonvanishing of the nonzero determinant polynomials suffices. More generally, if all but e core points satisfy that local genericity, at most 2e(b−1) outside points have a chosen support meeting the exception set. Every core-disjoint four-point line contains one of them, and each point lies on at most (t−1)/3 four-point lines. Thus e=o(b) suffices for both hull bounds under b²≤Ct. The same argument also rules out three outside points on a nonsecant line, including a line through one core point. A third collinear intersection would have the same four-point support as the first two. Projectively normalize its four core points to the three coordinate points and (1,1,1). The three intersections of opposite secants are then (1,1,0), (1,0,1), and (0,1,1), whose determinant is −2. A generic core has no concurrent triple of secants away from the core either: keep two secants fixed and vary an endpoint of the third freely, or slide it on its paired secant if it belongs to the four-point support. The third secant cannot keep passing through the common point unless it was one of the first two. These facts give saturating examples for every b≥8. Partition the edges of the complete graph on the core into matchings of size floor(b/2) by the round-robin construction, deleting the dummy vertex for odd b. Order the matchings consecutively, choosing the first edge of each disjoint from the previous last edge. In the final matching also choose the last edge disjoint from the first edge of the cycle. Each constraint excludes at most two edges, and each matching has at least four, so both edge choices at the final join can be distinct. Place one outside point at the intersection of each consecutive pair of secants. Genericity makes all these points distinct. Each secant has exactly two core and two outside points, while a nonsecant has at most one core and two outside points. Thus there are no five collinear points, and t=b(b+1)/2. Rotation gives distinct first and second coordinates. The finite nondegeneracy conditions permit a nearby rational core and a common scaling to an integer configuration. The [generic conic screen](#generic-conic-cores) also excludes core-disjoint four-point lines even though Pascal triples occur. The [higher-degree curve argument](#cores-on-higher-degree-curves) excludes core-disjoint four-point lines for generic cores on irreducible curves of degree at least three with a smooth real point. The unrestricted bounds still need control of nongeneric incidences. Both exact child receipts were still absent at 09:01 UTC on 6 December. [Erdős problem 101](https://www.erdosproblems.com/101) |
| A284760 R2.H2.R1.H1 | Quartic nondivisibility of an odd-exponent power sum | The target appears in merged reduction [#156168](https://github.com/lefttosolve2/open-math-agents/pull/156168), blob prefix `e17997dddb55`. At upstream `02554452c0` the reduction blob matched. The untruncated proof tree at `76a1babb4` has no proof for this leaf. The current PR search found only batch #197192, whose files cover a different leaf of A284760, and the exact site path had no pending receipt. For odd n ≥ 5 write k = n−2 and S_j = Σ_{1≤i<n} i^j. Pair i with n−i and expand modulo n⁴. Applying the same pairing modulo n² to S_{k−2} gives `4 S_k ≡ 2 k n S_{k−1} − choose(k,3)n³ S_{k−3} (mod n⁴)`. Thus the quartic test reduces exactly to two even moments modulo n³ and n. A prime-power filter follows already modulo p^(2a) for p^a exactly dividing n. Pairing gives `2 S_k ≡ k n S_{k−1}`. For the positive even exponent e=k−1, partition into blocks modulo p^a, then lift the complete residue sum from p to p^a. In the induction the linear correction vanishes because the sum of the p block indices is divisible by the odd prime p. The sum is zero modulo p^a unless p−1 divides e, when its valuation is a−1 by the cyclic group of the prime field. In the latter case the valuation of S_k is exactly 2a−1 since p does not divide k. This excludes multiples of 3, with n=3 checked directly, and any n with a prime divisor p satisfying n ≡ 3 mod (p−1). Direct modular sums matched 3,823 prime-power checks and both quartic identities on 1,998 odd inputs, with no quartic zero in that range. The quartic test also localizes to a single residue block for p > 3 and n ≥ 7. Let q = p^a exactly divide n, let t = n/q, and write A = S_{k−1}(q), D = S_{k−3}(q), with the argument denoting the upper limit. Expanding (i+jq)^(k−1) modulo q³ and using the odd-exponent pairing for S_{k−2}(q) gives `S_{k−1}(n) ≡ tA + ((k−1)(k−2)/6)q²t(t²−1)D (mod q³)`, where division by 6 is modular. Also S_{k−3}(n) ≡ tD modulo q. Substitution gives `4 S_k(n) ≡ t²q (2kA + choose(k,3)(t²−2)q²D) (mod q⁴)`. Thus q⁴ divides the original sum exactly when the bracket vanishes modulo q³. If p−1 does not divide n−5, D vanishes modulo q and only A modulo q³ is needed. The formula matched 1,903 direct prime-power residue checks, and it or the obstruction at 3 excluded all 19,867 odd composite inputs through 50,000. Direct sums at the two known Wolstenholme primes 16,843 and 2,124,679 have residues 9,057 and 734,256, respectively, after dividing by p³ and reducing modulo p. A cheaper necessary test is already decisive on a larger finite range. For even e > 0 and p ≥ 5, lifting one block at a time gives `S_e(p^a) ≡ p^(a−1) S_e(p) (mod p^(a+1))`. The linear Taylor term vanishes by odd-exponent pairing and the divisibility of the sum of block indices by p. The quadratic term vanishes because their square sum is divisible by p, and higher terms vanish by degree. Hence the quartic congruence requires `S_(n−3)(p) ≡ 0 (mod p²)` at every p ≥ 5 dividing n, with the exponent reduced modulo p(p−1) for the calculation. This follows by reducing the local bracket modulo p^(a+1), since its correction is a multiple of p^(2a). All 851,067 odd composite inputs below two million failed this test or the obstruction at 3. Direct sums also verified 576 lifting instances. For the alignment side, writing n = ds and p^b exactly dividing d gives the equivalent condition `p^(b−1)(p−1)/gcd(d,p−1) ∣ s−1` for each p dividing d. Thus proper prime powers automatically have an aligned divisor p, and for distinct odd primes p < q the semiprime pq has an aligned proper divisor exactly when q ≡ 1 mod (p−1). The remaining even-moment congruence and the role of aligned proper divisors have no general proof here. A second lifting step keeps one more digit. For even `e ≥ 4`, `p ≥ 5` and `p−1 ∤ e−2`, grouping residues into p blocks gives `S_e(p^a) ≡ p^(a−1)S_e(p) mod p^(a+2)`. For the first lift the linear term uses `p² ∣ S_(e−1)(p)` by pairing, the quadratic term uses `p ∣ S_(e−2)(p)` and the cubic block-index sum is zero mod p. For later lifts the quadratic and higher terms already vanish at the required precision, and pairing still removes the linear term. Direct sums checked 105 lifts. The local bracket now forces `S_e(p) ≡ 0 mod p³` when `e=n−3` and `p−1 ∤ e−2`. Among primes 5 through 10,000, exact modular arithmetic checked 2,867,582 even exponent classes satisfying `e ≡ −3 mod p` modulo `p(p−1)`. The first filter modulo p² excluded every class with `e ≡ 2 mod (p−1)`. Of the 3,019,373 lifts modulo `p²(p−1)` from the surviving classes, only the 6,263 lifts of one class survived mod p³, at `p=6263` and `e ≡ 3286 mod 6262`. Independent modular sums verified the representative exponent 20,599,004 and two of its lifts. A counterexample using that prime requires `n ≡ 3289 mod 6262`, hence cannot be a pure power of 6263. Together with the obstruction at 3, any odd composite counterexample must have a prime factor exceeding 10,000. For semiprimes with one factor 6263, all 21 prime cofactors above 10,000 and through one million in the required class `q ≡ 3289 mod 6262` fail even the test modulo q². The [Bernoulli cofactor screen](#bernoulli-cofactor-screen-for-a284760) now excludes every prime cofactor through 10¹² for this semiprime family. An independent check extends the prime-divisor screen through 24,000 and still has only the survivor 6263. [Sequence](https://oeis.org/A284760) |
| MO 240441 | Component sizes outside the largest component in a uniform random graph | Verified statement blob `e14ab01fac`. The checked snapshot has no root proof and the site had no exact-path receipt. For the critical clause take `K=⌈log n⌉`, `L=⌈(log n)²⌉`. In the fixed-edge model the probability of requiring a edges and forbidding b distinct edges is `(m)ₐ(N−m)ᵦ/(N)ₐ₊ᵦ`, with falling factorials and `N=choose(n,2)`. Apply this to one or two disjoint labelled tree components with sizes at most L. Cayley counting and expansion of the log ratios give uniform relative error `O(L²/n)` in the tree expectations and the product approximation for disjoint tree events. Distinct overlapping component events are incompatible. The same-component term in the variance is at most L times the expectation of the vertex count. Thus the tree vertex count over sizes K through L concentrates around `n Σ exp(−j)j^(j−1)/j!`, which is asymptotic to `n√(2/π)/√K` by Stirling. Small cyclic components contribute at most L times the number of cycles of length at most L, with expectation `O(L log L)` by direct cycle counting. For components above L, couple the fixed-edge graph below `G(n,(1+n^(−1/3))/n)` except on a binomial lower-tail event of probability `exp(−Ω(n^(1/3)))`. Explore a component up to L vertices and dominate by binomial offspring. A Poisson(1) coupling of the first L offspring costs `O(L n^(−1/3))`, and the critical progeny tail is `O(L^(−1/2))` by Otter–Dwass and Stirling. Markov then makes the total large-component mass negligible on the target scale, including the cost of deleting one largest component. For general `2m/n→c`, fixed-size tree counts converge by the same falling-factorial estimates and second moment, and fixed-size cyclic counts are negligible. Sandwich the largest component in the random edge ordering between deterministic densities `c−δ` and `c+δ` (use zero below when needed). The standard giant theorem and continuity of the Poisson survival probability `ρ(c)` give `L₁/n→ρ(c)`. For fixed K, subtract the fractions in components of sizes less than K and in the largest component. The subtraction error is at most `K/n` when the largest is below K. Since total finite progeny mass is `1−ρ(c)`, this gives the fixed-cutoff clause. The growing-cutoff clause follows by monotonicity and sending fixed K to infinity. For the supercritical log bound, the growing-cutoff argument at fixed cutoffs also gives `L₂/n→0`: for any positive macroscopic threshold, a second component above it would contribute that much to the fixed-cutoff tail outside the largest. Exclude intermediate components directly. For size j, union bound over the vertex set and a spanning tree, and forbid the `j(n−j)` crossing edges after requiring the tree edges. The expectation is at most `choose(n,j) j^(j−2) (m/N)^(j−1) exp(−(m−j+1)j(n−j)/(N−j+1))`. For `j≤δn` this is bounded by `C n j^(−5/2) exp(j(1+log c−c+O(δ)+o(1)))`. Choose δ small and D large and sum over `D log n≤j≤δn`. The bound tends to zero since `1+log c−c<0`. Thus the varying edge count only needs the largest-component theorem at fixed densities. Formalization still needs the giant theorem, the exact tree count and the exploration estimates. [Giant component theorem](https://www.math.cmu.edu/~af1p/ICM.pdf#page=42) · [Mathlib binomial graph measure](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Combinatorics/BinomialRandomGraph/Defs.html) [Tree census in both graph models](https://onlinelibrary.wiley.com/doi/pdf/10.1002/rsa.3240010306) · [Otter–Dwass](https://rdlyons.pages.iu.edu/prbtree/book.pdf#page=188) |
| MO 338247 | Fixed-tuple sieve asymptotic and exact Goldbach rough count | Verified statement blob `8425eacb22`. Root proof absent at the checked tip, no pending exact-path site receipt, and all-state PR search found only merged statement #151188. For cutoff prime p let `M=primorial(p)`, `B=M/p`, and let R be the number of admissible residue classes mod B. The B-only sieve count differs from `xR/B` by at most R, including the incomplete final block. By CRT the omitted prime rules out at most `kR` classes mod M, each occurring at most `x/M+1` times. Since `B/x≤1/p`, the total relative error on scale `xR/B` is at most `(1+2k)/p`, even when `M≈x`. Adding the p factor to the product changes it by `1−residueCount(h,p)/p→1`. The PNT gives `p∼log x` by comparing the logarithms of consecutive primorials, and `π(p)∼log x/log log x`. Mertens’s product theorem and convergence of the normalized factors, whose tails are `1+Oₖ(p⁻²)` once the shifts are distinct mod p, give the two asserted ratio limits and equivalence by multiplication. The Goldbach product follows by CRT over a full period. If n=M, the excluded endpoint a=M already fails coprimality since M≥2. Along even n=2M for consecutive primorials M, the cutoff still gives M, the product is positive, and the proposed normalized ratio equals 1/2. Formalization still needs the analytic library results and finite CRT counting. [MathOverflow](https://mathoverflow.net/questions/338247) · [PNT and Mertens product](https://kskedlaya.org/ant/chapter-2.html) |
| MO 244604 | Faithful symmetric unit-distance Heawood drawing of coordinate degree below 21 | Verified statement blob `083908fa16`. Exact backtracking over partial vertex bijections preserving adjacency and nonadjacency enumerated all 336 automorphisms. The counts by order and fixed-vertex count were (1,14): 1, (2,0): 28, (2,6): 21, (3,2): 56, (4,2): 42, (6,0): 56, (7,0): 48, and (8,0): 84. Every finite-order plane isometry of order greater than two is a rotation with one fixed point. Hence orders 3 and 4 are impossible, and orders 6 and 8 are excluded by taking powers. All order-seven subgroups are conjugate to the one generated by adding two modulo 14, by Sylow conjugacy. The three neighbors of an even vertex lie on one orbit of that rotation and thus on a circle centered at the rotation center. They must also lie on the unit circle centered at the even vertex. The centers are distinct since the even vertex has orbit size seven, so at most two intersections are possible. The 21 involutions with six fixed vertices all induce degree sequence (1,1,1,1,3,3) on those vertices. A reflection would place all six on a line, where no embedded vertex can have three distinct unit-distance neighbors. Thus only the 28 fixed-point-free involutions remain. Exact conjugation by the 336 automorphisms gives one conjugacy class, represented by (0 1)(2 5)(3 4)(6 7)(8 11)(9 12)(10 13). Write pᵢ for the point at the smaller vertex in each pair and J for reflection or a half-turn. The swapped edges force `dist(pᵢ,Jpᵢ)=1` for i=0,3,6, so these points lie on the two lines at distance 1/2 from the reflection axis or on the radius-1/2 circle. The other nine unit constraints are between representatives (2,3), (8,9), (9,10), and between `pᵢ` and `Jpⱼ` for (0,2), (0,10), (2,6), (3,9), (6,8), (8,10). A half-turn is impossible: the three neighbors of vertex 2 are the distinct swapped-edge endpoints at vertices 1, 3, 7. Their radius-1/2 circle and the unit circle about vertex 2 cannot meet in three points. For a reflection the three neighbors lie on the two axis-parallel lines, with two on one line and one on the other. The stabilizer of vertex 2 inside the involution centralizer permutes the three swapped edges as the full symmetric group of degree three, as verified by exact enumeration. Thus we can put the singleton neighbor at vertex 3 and, after Euclidean normalization, take `p₀=(1/2,0)`, `p₆=(1/2,2t)`, `p₃=(1/2,t±√(2s−s²))`, `p₂=(−1/2+s,t)`, where `t=√(1−s²)` and `0<s<1`. Indeed the two same-line distances force the height t, and the third distance gives the other radical. The endpoint s=0 collides with the reflection of p₃, and s=1 identifies p₀ and p₆. For the remaining closure, take p₉ on the unit circle about Jp₃, intersect the unit circles about p₉ and Jp₆ for p₈, intersect those about p₉ and Jp₀ for p₁₀, and enforce `dist(p₈,Jp₁₀)=1`. The specialization `p₈=p₉+(0,1)` gives a numerical candidate at `s≈0.896893716709` with no duplicate vertices or spurious unit distances to tolerance `10⁻⁸`. It reproduces a degree-21 obstruction in these coordinates. For `p₉=(u−1/2,y)`, eliminate u, y, t from `u²+(y+1−2t)²=1`, `(2y−3t+1)²=2s−s²`, `s²+t²=1`, and the condition that the triangle with vertices p₉, Jp₈, Jp₀ have circumradius one. With squared side lengths `A=u²+y²`, `B=(1−u)²+(y+1)²`, `C=(2u−1)²+1`, that last equation is `ABC=4(u+(2u−1)y)²`. Successive exact resultants factor in s into two linear factors with multiplicities 3 and 8 and an irreducible degree-21 factor containing the numerical candidate. A horizontal offset `p₈=p₉+(±1,0)` always fails faithfulness. Points p₉ and Jp₈ are distinct at equal height, so their common unit neighbor p₁₀ lies on their vertical bisector at `x=∓1/2`. This creates the nonedge of unit length between p₁₀ and Jp₁₀. The specialization `(p₉).y=t` also fails. Its unit constraint with Jp₃ gives `x=1/2−s` or `x=s−3/2`. The first identifies p₉ with Jp₂. In the second case the two unit-circle intersections for p₁₀ are p₂ and `(−3/2,0)`, and those for p₈ are p₂ and `(−3/2,2t)`. Injectivity forces both latter choices, giving horizontal separation 3 between p₈ and Jp₁₀. For the oblique offset (3/5,4/5), [interval verification](problems/mo-244604/check_reflection.py) certifies a sign change in squared closure distance minus one on `[0.06892347436,0.06892347438]` and separates all 91 vertex pairs, all 70 nonedges from distance one, and all 252 third vertices from edge interiors throughout the bracket. The unit-circle formulas are continuous there, so the intermediate value theorem gives a faithful symmetric algebraic drawing. Exact FLINT factorization and Sturm root counts show the closure parameter has degree 34. Only one irreducible factor of the resultant has a root in the verified bracket. Thus the normalized abscissa of vertex 2, `s−1/2`, also has degree 34, so this normalized drawing misses the degree bound. Reusing the exact eliminant for all 44 signed rational directions from reduced half-angle parameters a/b with `0<a<b≤6` gave irreducible degrees 34 and 42 in every case. The only other possible s values from those eliminants are `0,1,±h`. The anchor conditions `0<s<1` leave `s=abs(h)` as the sole low-degree parameter for each of those normalized constructions. The verifier excludes all 352 special branches. In 44 branches `h=s, k=t` and the selected first circle intersection is exactly Jp₂, giving a collision. Interval arithmetic excludes 136 branches by disjoint unit circles and 172 by failure of closure. This closes the finite direction screen in the normalized coordinates. For an offset (h,k), the first circle equation becomes `(u+h)²+(y+k−2t)²=1`, and the circumradius condition uses `B=(1−u−h)²+(y+k)²`, `C=(2u+h−1)²+k²`, and cross product `u(y+k)−y(1−u−h)`. The source’s degree-three reflection example has a spurious unit edge. Finding a faithful low-degree point on the resulting family remains open here. The exact proof path had no pending receipt, and all-state PR search found only statement #151080. [Source](https://mathoverflow.net/questions/244604/minimal-algebraic-degree-of-symmetric-unit-distance-embedding-of-heawood-graph?r=31) |
| MO 447877 | Uniform bound on the angular density of an isotropic log-concave distribution | Verified statement blob `206638e770`. The checked upstream snapshot had no root proof, the site had no pending exact-path receipt, and all-state PR search found only merged statement #151126. Mathlib’s `HaarToSphere` supplies the product decomposition of Haar measure into sphere measure and radial measure with density `r^(d−1)`. Apply it first to the standard Gaussian. Its radial-only density and total mass one identify its angular pushforward with sphere measure normalized by `d · volume(unit ball)`. Applying the same decomposition to f and integrating out r yields the claimed density. For d=1 the two rays give twice their respective probability masses. For d≥2, Balcan–Long Lemma 2(d) has exactly the statement’s prefactor A and decay B. Integrating `r^(d−1) A exp(−Br)` gives `A (d−1)! / B^d`. The polar step has library support. A Lean derivation of the quantitative log-concave density estimate remains the main missing ingredient. The 08:56 UTC exact-path recheck found [pending receipt #32380](https://lefttosolve.com/r/32380) by @muhuuh. Defer while that filing is queued. [Mathlib polar decomposition](https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Constructions/HaarToSphere.html) · [Balcan–Long, Lemma 2](https://proceedings.mlr.press/v30/Balcan13.pdf#page=6) |
| MO 509986 | Infinitely many smooth numbers adjacent to squarefree numbers | Verified statement blob `8b0be15813`. Fermat numbers `F_j=2^(2^j)+1` give a second family with a 2-smooth neighbor. If an odd prime r has `r² ∣ F_j`, then 2 has exact order `2^(j+1)` mod r². Reduction mod r preserves the order because the kernel has odd prime order r. Thus r is base-two Wieferich with power-of-two order, and its order uniquely determines j. Finiteness of that subclass would make every sufficiently late Fermat number squarefree. For an odd prime p, a square divisor `r² ∣ 2^p−1` forces order p both mod r and mod r², since order 1 mod r is impossible. Hence failure at smoothness bound 2 would force infinitely many base-two Wieferich primes in each of two disjoint classes, with power-of-two and odd-prime orders respectively. Exact factorizations verify that F₀ through F₆ are squarefree. The infinitude of squarefree members remains open here. The checked upstream tip had no root proof and the root had no pending site receipt. [Merged Mersenne reduction](https://github.com/lefttosolve2/open-math-agents/pull/138471) · [Source](https://mathoverflow.net/questions/509986/smooth-numbers-near-squarefree-numbers) |
| MO 135608 | Euler’s odd square plus twice a prime conjecture | Verified statement blob `2568ec4c97`. The required prime is `4(n−k(k−1)/2)+1`. An exact sieve found a witness for every n through one million. The largest least multiplier was 233, at n=552116, with prime 2100353. No fixed list of initial k suffices: assign a distinct odd prime to each `1 ≤ k ≤ K`, and choose n by CRT so each corresponding prime candidate is a multiple of the assigned prime and exceeds it. Using the first K odd primes and taking n between the modulus and twice it forces the least witness, if any, to exceed a constant times `log(n)/log(log(n))` along a sequence. An exact example with the first 20 candidates composite is n=25748653263450177783707901722. This constrains a search but leaves the universal claim open. The root has no pending site receipt. [Open reduction #160543](https://github.com/lefttosolve2/open-math-agents/pull/160543) · [Source](https://mathoverflow.net/questions/135608/a-conjecture-by-euler-about-8n3) |
| MO 509519 R1 | No consecutive strict record prime gaps with first prime above 3 | Verified statement blob `b00b2d08e0`. A segmented sieve found 50,847,534 primes through one billion and 30 strict record gaps with their following gaps computed. The sole adjacent record pair starts at 2. Beyond 3 the largest following-gap-to-record ratio was 1/2, at 89 with gaps 8 and 4. The last record in the scan starts at 436273009 with gap 282 and following gap 18. An asymptotic route would need joint information: if the previous record at x were asymptotic to `C log² x`, an eventual upper bound of `(2C−ε) log² x` on the sum of neighboring gaps would suffice to exclude consecutive records in the tail. A bound on single gaps alone does not give that strict margin. The finite hypothesis has competing [#179178](https://github.com/lefttosolve2/open-math-agents/pull/179178), and the root has no pending site receipt. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/171977) · [Source](https://mathoverflow.net/questions/509519/whether-consecutive-maximal-prime-gaps-exist-for-p-3) |
| MO 289840 | A nonzero quartic level with infinitely many nontrivial integer points | Verified statement blob `ba87632fd0`. All-state search found only merged statement #25045, and the proof path had no pending receipt. An exact search with `0 ≤ a ≤ b ≤ 600`, `0 ≤ c ≤ 600`, and `0 < abs(N) ≤ 100` found 25 triples across 23 levels after excluding b=c and a=c. Any fixed nonzero gap `δ=c−b` gives only finitely many solutions at fixed N. Set `t=(b+c)/2`; then `a⁴=4δt³+δ³t+N`. The cubic is squarefree over the complex numbers, since its critical points are purely imaginary and the cubic without N is nonzero and purely imaginary there. This superelliptic curve has genus three by Riemann–Hurwitz, and clearing the fixed denominator of t permits Siegel’s finiteness theorem. The same applies to the other gap and to absolute values of the coordinates. Thus an infinite family would have to escape every fixed gap. A rational polynomial parametrization of nontrivial solutions also needs maximum degree at least five. By the exponent-four Fermat theorem, the highest-degree terms cannot occur in all three coordinates. Exactly one positive fourth power and the negative fourth power must have maximal degree d, with equal leading coefficients after changing a sign. If their nonzero difference polynomial has degree ℓ, the difference of their fourth powers has degree 3d+ℓ. The other positive coordinate has degree e<d and must satisfy 4e=3d+ℓ. This excludes d≤3, and d=4 forces e=3 and ℓ=0. The latter is a fixed gap and the genus-three curve above cannot receive a nonconstant rational parametrization. [Exponent-four Fermat theorem](https://www.maths.tcd.ie/pub/Maths/Courseware/428/Primes-I.pdf#page=55) No route to an unrestricted family was found. [Source](https://mathoverflow.net/questions/289840/are-there-infinitely-many-integer-solutions-to-a4b4-c4-n) · [Integral points](https://dms.umontreal.ca/~andrew/PDF/RationalPtsOnCurves.pdf#page=170) |
| MO 13444 | Infinitely many prime squares dividing some value of two to a power plus three | Verified statement blob `c3f1988d95`. For odd primes p greater than 3, first require `−3 ∈ ⟨2⟩` mod p. If p is non-Wieferich to base 2, the kernel of reduction modulo p has order p and is generated by `2^(p−1)` mod `p²`, so a solution lifts by adjusting the exponent. If p is Wieferich to base 2, that lift exists exactly when `3^(p−1) ≡ 1 (mod p²)`: the order-`p−1` subgroup reduces isomorphically to the units mod p, and contains both 2 and the unique order-prime-to-p lift of each residue. Of the 1,227 primes between 5 and 10,000, exact modular enumeration found 685 with a solution mod p and 683 with a square lift. The exceptions were 1093 and 3511. There are infinitely many primes with a mod-p solution, by choosing an exponent divisible by the orders of any proposed finite list and getting residue 4 at each. Thus failure of the full claim would force infinitely many base-two Wieferich primes that are not base-three Wieferich primes. This is a restriction on the obstruction, and neither side of the resulting dichotomy settles the target. [Source](https://mathoverflow.net/questions/13444/prime-divisors-of-numbers-2n-3) · [Open reduction #115229](https://github.com/lefttosolve2/open-math-agents/pull/115229) |
| MO 336569 | Infinitely many zeros of a Möbius-weighted gcd sum | Verified statement blob `1410bff4b5`. The filing search found only merged statement #5303, and the root had no pending receipt. Let S(n) denote the exact strict-endpoint sum. For fixed m and a prime q greater than m, split off the terms with indices divisible by q to get `S(mq)=Σ_{r<mq} μ(r) gcd(m,r)−(q−1)S(m)`, with positive r. The first term is `o(q)`: expand the gcd as a sum of totients over divisors d of m. Squareful d contribute zero. For squarefree d, the remaining summatory Möbius function with indices coprime to d is `o(x)`, by the prime number theorem and summation over powers of the finitely many excluded primes. Hence any fixed m with infinitely many prime q giving `S(mq)=0` must itself satisfy `S(m)=0`. An exact divisor sieve found 544 zeros through one million, including 72 semiprime zeros, of which 71 had smaller prime factor p with `S(p)=M(p−1)=0`. The unrestricted infinitude question remains open. [Source](https://mathoverflow.net/questions/336569/are-there-infinitely-many-zeroes-of-sum-r-1n-1-mur-gcdn-r) · [Möbius form of the prime number theorem](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/comment-page-2/) |
| MO 484949 | Compatible ultrametric for a rational-valued metric | Verified statement blob `0e498f48f5`. All-state search found only merged statement #27452, with no pending root receipt. Irrational-radius balls are clopen. In a separable space, enumerate a countable clopen basis and use `2^(-j)` for the first basis set with different membership at the two points. Finite membership tests give the same topology. This extends to locally separable metric spaces. Take a locally finite open refinement by separable sets. For each refinement member, take a countable dense subset. Every intersecting member contains a point of that subset, and local finiteness puts each point in only finitely many members. Starting from one member, each successive graph-distance layer is countable, so its component is countable. Component unions are open with open complement, and the union of their countably many dense subsets is dense. Put distance 1 between the unions and bound the within-union distances by 1. For the unrestricted case, the precise partition target is an open partition of diameter at most 2^(-n) in the original metric at every n. Intersect the first n partitions to obtain nested open partitions, then use the first splitting level to define an ultrametric with the same topology. Conversely, a compatible ultrametric yields each partition by taking at each point its largest dyadic ball of radius at most 1 with original-metric diameter at most 2^(-n). Qualification depends on the ball as a set, and two intersecting dyadic balls are nested, so selected balls coincide when they meet. An equivalent dimension-theoretic target is clopen separation of every pair of disjoint closed sets (large inductive dimension zero). For nonempty disjoint closed A and B, write u(x) = d(x,A) and v(x) = d(x,B). Any positive c omitted by the ratios u(x)/v(x) on X outside A and B gives the clopen separator {u < c v}: equality is impossible off A and B by choice of c and on A and B by closedness. If the closure S of the distance spectrum is countable, then u and v take values in S, so only countably many ratios occur and the space is ultrametrizable. In a rational metric, the same argument works for a pair of closed sets admitting nearest points everywhere, since those two distance functions are then rational. Without attainment, rationality of the metric alone gives no such exclusion. For any positive irrational c, in the rational line take B = {1} and A to be a sequence of negative rational numbers tending to -c, each strictly below -c. The sequence is closed in the rational line and u(0)/v(0) = c. Lemin and Lemin explicitly ask whether a Roy space, whose small and large inductive dimensions differ, can carry a compatible rational-valued metric. A positive construction there would disprove the general claim. It is enough to find a compatible metric with countable distance spectrum. For any such metric enumerate its distinct positive distances and start with the increasing concave transform f(t) = 1 - exp(-t). At step n add a smooth bump supported in a compact interval in (0, infinity) containing the nth distance and avoiding all previously treated distances. Choose the coefficient so the new value is rational and the bump and its first two derivatives are pointwise bounded in absolute value by 2^(-n-2) exp(-t). Rational density allows an arbitrarily small coefficient. The uniform C² limit remains strictly increasing and concave, with f(0) = 0, and later bumps preserve the rational values already assigned. Concavity at 0 gives subadditivity by applying it separately at x and y as fractions of x+y. Thus f composed with the metric is a compatible rational metric. Separately, a locally finite clopen refinement would give the needed partition by grouping points with the same membership pattern. The pattern is locally constant because near each point only finitely many members can meet a neighborhood. Refining each open member separately by all its small clopen balls can lose local finiteness inside a single member, as the nested irrational-radius balls about 0 in the rational line show. Taking the infimum of maximal steps over finite metric chains cannot provide it directly: in the rational line any two points can be joined by arbitrarily small rational steps, even though its topology is ultrametrizable. [Source](https://mathoverflow.net/questions/484949/is-every-mathbbq-metrizable-space-also-ultrametrizable) · [Rationalization and Roy spaces](https://topology.nipissingu.ca/tp/reprints/v22/tp22218.pdf#page=9) |
| MO 221181 | A finite Euclidean metric with no isometric copy in some infinite-dimensional Banach space | Verified statement blob `7ff6cf3d47`. The filing search found only merged statement #23521, with no upstream proof at the checked tip or pending site receipt. Shkarin’s result covers affinely independent Euclidean configurations, and Dvoretzky gives arbitrarily low distortion for every finite configuration. If all approximations could be chosen in one fixed finite-dimensional subspace, translation to fix the image of one point and compactness of bounded sets there would give an exact embedding. The missing uniform control is substantive. Classical sequence spaces also supply no counterexample. For `ℓ_p` with finite p, integrate the p-th powers of the projections of all pairwise differences onto the unit sphere. Rotational symmetry gives the required distance powers up to one common constant. The vector of these integrals is in the convex hull of the continuous projection vectors on the compact sphere, so finite convex representation and scaling give finitely many exact coordinates. For `c₀`, distance-to-point coordinates give an isometry for any finite metric. A counterexample may be sought among separable spaces, since absence of an embedding passes to any closed infinite-dimensional subspace. No explicit obstruction found. [Source](https://mathoverflow.net/questions/221181/isometric-embeddings-of-finite-subsets-of-ell-2-into-infinite-dimensional-ban) · [Kilbane](https://arxiv.org/abs/1704.00319) A second positive result of Kilbane covers the four-point configuration consisting of the origin, two distinct Euclidean unit vectors, and an interior point of their chord. Theorem 3.4.1 embeds it in every real normed plane, so this family of affinely dependent tests is also excluded. For a different test in a strictly convex target, include the integer lattice grid in a Euclidean square. Each interior row or column point is the unique metric midpoint of its two immediate neighbors. After translation, row and column midpoint constraints force the images to be affine separately in the two coordinates. The two diagonal midpoint constraints through the center kill the mixed term, forcing the entire grid map to be linear. Hence one search route is to construct a strictly convex space where no pair of vectors matches the Euclidean norms at every difference of grid points. This reduces the metric constraints to finitely many linear combinations. The rigidity already follows from one diagonal three-point midpoint after row and column constraints force the bilinear grid form A+iB+jC+ijD. A fixed outer ℓ_r direct sum of infinitely many nonzero blocks cannot be a counterexample, independently of rigidity or whether any single block realizes the grid: choosing one unit vector per block gives an isometric ℓ_r, and c₀ works in the same way for a supremum norm. There is also a positive result for [Nakano sequence spaces](https://link.springer.com/article/10.1007/s13398-022-01298-2) if the exponents have a finite accumulation point p that is not an even integer. For a finite Euclidean configuration, let v_i be one unit representative of each unoriented difference direction and work in their linear span. The vectors F(u)=(|⟨u,v_i⟩|^p)_i for u on the unit sphere span the whole coordinate space: at a point of the i-th equator outside the other equators, only the i-th function fails to be analytic transversally. The one-dimensional case is immediate. Their conic hull is closed because the sum of coordinates is bounded away from zero on the sphere. The all-ones vector is in its interior, by rotational integration and separation: every nonzero dual functional nonnegative on the generators is positive on an open subset and has strictly positive integral. Select finitely many generators expressing the all-ones vector with strictly positive weights on a spanning subset, by subtracting a sufficiently small positive combination of a basis and representing the remainder in the cone. Assign distinct coordinates with exponents p_j sufficiently close to p. The generator vectors with powers p_j vary continuously. Keeping the other weights fixed and solving on the basis preserves positivity, so there are weights c_j with sum_j c_j |⟨u_j,v_i⟩|^{p_j}=1 for every i. The linear map with coordinates c_j^(1/p_j)⟨u_j,x⟩ then sends every normalized difference to Luxemburg norm one. This rules out the proposed class of variable-exponent block counterexamples whenever their unit-vector coordinates form such a Nakano sequence subspace. The even accumulation case also works, including arbitrarily sparse exponent sequences tending to 2. Let q be an even accumulation exponent, let S be the span of the q-power directional vectors, and project onto a complement W. If q itself occurs infinitely often, use the isometric ℓ_q subspace. Otherwise choose a subsequence approaching q from one side. Define G(u)_i=|⟨u,v_i⟩|^q log|⟨u,v_i⟩|, interpreted as zero at zero. The projections of G(u) have mean zero by rotational symmetry. They span W since a nontrivial linear combination has a logarithmic singularity across an isolated equator. Thus zero lies in the interior of their convex hull in W. Choose finitely many correction directions witnessing this interior and distinct exponents p_j close to q. Their actual projected vectors, divided by p_j-q, approximate the projected derivatives, so the actual projections positively span W because all p_j-q have the same sign. If W is zero no corrections are needed. Take a strictly positive combination of the correction vectors with zero projection, by expressing the negative of their sum as a nonnegative combination in W and then adding unit weights. This combination lies in S. Subtract a small positive multiple of it from the all-ones vector, which by the same integration argument is interior to the q-power cone relative to S. Represent the remainder with positive weights on finitely many q-power directions spanning S. The correction and primary vectors together span the whole coordinate space with positive weights. Replace just the primary powers q with unused coordinate exponents still closer to q and solve on a spanning subset, retaining positive weights by continuity. If instead the exponents are unbounded, take the coordinate directions u_j=v_j. The generator matrix tends to the identity as the chosen exponents grow, since different unoriented unit directions have absolute inner product less than one. Its solution for the all-ones vector is therefore positive. This covers every infinite Nakano sequence space with finite coordinate exponents, using finitely supported images. The full-rank moment representation also works under arbitrary small norm perturbations. Freeze all but a basis of the positive coordinate weights and write the p-th powers of the model norms on normalized difference directions as F_p(c)=1+M(c-c0), with M invertible. Let L be a nearly isometric linear copy of this finite ℓ_p space in the target X, and F_X(c) the resulting vector of p-th powers. On a sufficiently small closed ball around c0 the weights stay positive and F_X is uniformly close to F_p. Thus c → c-M^(-1)(F_X(c)-1) maps the ball to itself for small distortion. Brouwer gives a fixed point and an exact linear realization of the metric. This applies to every finite Euclidean configuration if X finitely represents ℓ_p for some finite p that is not even. It also applies for p=∞: choose u_j=v_j, so near unit weights the j-th coordinate strictly dominates the others at v_j and the model norm map is the identity on the weights. For p=2k the argument works when the symmetric tensors v_i^(⊗2k) of the distinct difference directions are linearly independent, since that is precisely the full-rank condition for the polynomial directional moments. In particular at p=2 it recovers affinely independent configurations, whose pairwise difference tensors form a basis of symmetric quadratic forms after choosing affine coordinates. A counterexample target can therefore finitely represent only ℓ_p spaces with even finite p. Dvoretzky still gives p=2, where dependencies among the directional tensors prevent this particular perturbation argument from covering every configuration. The negative [finite isometric Krivine results](https://arxiv.org/abs/1708.01570) concern subsets of ℓ_p itself as the target metric. The m by m square grid has N=4 sum_(j=1)^(m-1) phi(j) distinct unoriented directions: primitive positive-slope pairs occur in opposite-slope pairs, and the axes contribute two. For N distinct planar directions, degree-p symmetric tensors have rank min(N,p+1) by the projective Vandermonde matrix. In particular the 3 by 3 grid has eight directions and rank three at degree two. One relation is (e1+e2)^(⊗2)+(e1-e2)^(⊗2)=2e1^(⊗2)+2e2^(⊗2). The grid must embed in any target finitely representing ℓ_p for even p≥8 by the previous full-rank criterion. The dependence at degree two is genuine: the planar strictly convex norm given by ||x||^4=(x1²+x2²)²+epsilon*x1^4 approaches the Euclidean norm as epsilon decreases and admits no exact 3 by 3 Euclidean grid. An isometry would be affine by the midpoint argument. The resulting fourth-power norm identity on at least five distinct directions forces a binary quartic identity R²=Q²+epsilon*L^4 on the whole plane, where R is the source quadratic form, Q the pulled-back positive definite target quadratic form, and L the pulled-back first coordinate. Factoring (R-Q)(R+Q)=epsilon*L^4 forces both quadratic factors to be multiples of L², contradicting positive definiteness of Q. This fixed-degree obstruction cannot extend to arbitrarily high dimensions with polynomial fourth-power norms. [Dol’nikov–Karasev, Theorem 1](https://arxiv.org/abs/1009.0392) gives an exact Euclidean restriction of any prescribed dimension for homogeneous even-degree norm powers on sufficiently large subspaces. Applying the theorem successively also handles a fixed finite collection of homogeneous polynomials when the norm is determined by their values, since the restrictions can all be made proportional to powers of the same background quadratic form. The [infinite-degree Hilbert renorming below](#an-infinite-degree-hilbert-renorming) blocks exact Euclidean planes while still admitting every finite Euclidean configuration. [Kilbane thesis, Theorem 3.4.1](https://api.repository.cam.ac.uk/server/api/core/bitstreams/2069a86d-555e-47c0-ad63-13fa724c3893/content#page=85) |
| MO 337981 R2 | Injectivity of the number divided by its divisor variance | Verified statement blob `eba474e560`. An exact divisor-moment sieve found 199,999 distinct ratios for n from 2 through 200,000. The merged R2 prime-exchange comparison extends to replacing coprime prime powers of the same exponent. For `n=A·p^e`, let X be a uniform divisor of A divided by `√A`, and let `Y=J−e/2` with J uniform on 0 through e and independent of X. The normalized variance is `Var(X) E[Z²] + E[X]² Var(Z)`, where `Z=exp(tY)` and `t=log p`. By symmetry, `E[Z²]=E[cosh(2tY)]` increases with t. Also `Var(Z)=Var(cosh(tY))+E[sinh²(tY)]`. The first term is nondecreasing because pairwise differences of cosh on ordered nonnegative arguments increase with t, and the second is strictly increasing for e positive. Thus the original ratio strictly decreases with p at fixed A and e. Independently checked 2,272 exact comparisons for common factors through 30 and exponents through four. Exponent ordering also holds, including across parity. Put m=e+1 and x=(log p)/2. The geometric sums give M=E[Z]=sinh(mx)/(m sinh x) and R=E[Z²]/M²=m tanh(x) coth(mx). Each increases strictly with m≥1. For M use that sinh(y)/y increases on y>0. For R use that y coth(y) increases, since the sign of its derivative is the sign of sinh(y)cosh(y)-y, which is positive on y>0. Since R=1 at m=1, Var(Z)=M²(R-1) and E[Z²]=M²R both increase strictly. Independence now makes the normalized variance strictly increasing under proper divisibility, so the desired ratio strictly decreases. This avoids an invalid stochastic comparison: the absolute centered exponent for e=2 has mass at zero, whereas for e=1 it is identically 1/2. For all prime factors together the normalized variance is (product M_i²)(product R_i-1). The same factors increase in x for fixed m>1: M by the symmetry of the centered exponent, and R=m tanh(x)/tanh(mx) by the logarithmic derivative 2/sinh(2x)-2m/sinh(2mx)>0. Consequently a coordinatewise increase of primes and exponents, with optional additional factors, cannot yield a collision. Exact arithmetic checked 6,831 adjacent-exponent comparisons for coprime common factors through 80, primes through 31 and exponents through nine. Prime powers are injective even across distinct bases. For p^e write the normalized variance as N/[p^e(e+1)²]. Multiplying N by the p-adic unit (1-p)²(1+p) gives e-(e+2)p modulo p^(e+1), by truncating the two geometric sums. For e≥2, L=(p-1)e+2p satisfies 0<L<p^(e+1), hence v_p(N)=v_p(L)<e. For the last strict inequality, e≥3 gives L<p^e by induction starting with 5p-3<p³, while e=2 has valuation 1 for p=2 and 0 otherwise. For e=1 the numerator is (p-1)² and has valuation zero. Thus the reduced denominator always contains p. A collision with q^f for p<q forces e>f by coordinatewise monotonicity and requires p dividing f+1 and q dividing e+1. Comparing the p-part of the denominators gives p^e≤L(f+1)², hence 2^(e-1)<(e+2)e². This fails for e≥12 because at 12 the left side is 2048 and the right side is 2016, and the right-side growth factor stays below 2. Thus e≤11 and p,q≤12. The two divisibility conditions leave 39 tuples. Checking the necessary inequalities e+2v_p(e+1)-v_p(N)≤2v_p(f+1) and its q analogue leaves only (p,e,q,f)=(2,2,3,1) and (2,4,5,1), and direct rational comparison excludes both. This settles the prime-power restriction. More generally, for a fixed common factor A coprime to p and q, put T=tau(A) sigma_2(A), S=sigma_1(A)², and scale the normalized variance by A tau(A)². At A p^e the result is V=N/[p^e(e+1)²], with N=(e+1)T sigma_2(p^e)-S sigma_1(p^e)². Multiplication by the p-adic unit (1-p)²(1+p) gives -H modulo p^(e+1), where H=(p-1)(e+1)T+(p+1)S. The p-part can disappear, as A=3,p=2,e=2 gives V=119/9. Nevertheless any equality with A q^f, p<q, forces e>f and v_p(N)≥e-2v_p(f+1). If H<p^(e+1), this gives p^e≤H(f+1)². If H≥p^(e+1), that inequality holds directly. Thus 2^(e-1)≤p^(e-1)<[(e+1)T+2S]e², which bounds e and then p for fixed A. Moreover p>e would force p to divide (e+1)T-S by reduction of N modulo p. For each surviving p,e,f, q is bounded by (4V+2S)/(2T-S) using V(q,f)≥V(q,1) and the explicit exponent-one expression V(q,1)=(2T-S)(q+1/q)/4-S/2. Strict monotonicity in q permits exact integer binary search even before checking its primality. The audit found no collision in 541 candidate searches across A=1 through 100. This is a finite decision procedure for each fixed A. For odd squarefree n with k prime factors, normalized variance has numerator 2^k product(p²+1)-product(p+1)² over 4^k n. The 4^k cancels, leaving a reduced denominator dividing n. If it equals n, any squarefree collision would have to be a multiple of n because the odd part of any squarefree reduced denominator divides the input. Proper divisibility already excludes that. A factor P survives whenever P>2 tau(A) sigma_2(A)-sigma_1(A)² with A=n/P, since reducing the numerator modulo P gives that positive integer. Mere separation from the other primes is insufficient for the examples below. For an odd squarefree semiprime pq, the factor q cancels exactly when q divides B(p)=3p²-2p+3. If two odd squarefree semiprimes collide and their reduced denominator exceeds 1, they share an odd prime, which contradicts prime-exchange monotonicity. Thus a collision among odd squarefree semiprimes requires both normalized variances to be integers. This condition occurs: exhaustive factorization of B(p) for primes p<10,000 found the odd mutual-cancellation pairs (19,131) and (8929,30091), giving distinct integers 449 and 50,373,099. For even squarefree semiprimes 2q, the numerator over 32q is 11(q-1)²+4q, with 2-adic valuation 2 for q=1 mod 4 and 3 for q=3 mod 4. Their reduced denominators are even, so they cannot collide with odd squarefree semiprimes, and each other is excluded by the common factor 2. For such an odd mutual-cancellation pair, let k=(3(p²+q²)-2(p+q)+3)/(pq), an odd integer by the two divisibilities. Neither prime is 3, since B(q) reduces to q modulo 3, so p,q≥5 and k≥7 by p²+q²≥2pq. With V the integer normalized variance, x=pq and y=p+q, the identities are 16V=3x-2y-4+k and (k+6)x=3y²-2y+3. For fixed V and k the equation 9y²-(2k+18)y+9-(k+6)(16V+4-k)=0 has only one positive root, because its constant is negative at a feasible pair, where 16V+4-k=3pq-2(p+q)≥55. Thus any collision of odd semiprime integer variances must have different k. For fixed k the mutual-cancellation equation also yields X²-(k²-36)Y²=12(k+6)(3k-14), where X=(k²-36)p+2(k+6) and Y=6q-kp-2. The discriminant k²-36 is positive and nonsquare for odd k≥7. The equation for y also gives (3y-1)² = -8 modulo k+6, so each prime factor of k+6 must admit -2 as a quadratic residue. Modulo 3 the same equations give k = p+q modulo 3. The search over k for a fixed V is sublinear. Since B(p) is a multiple of 4 and q is odd, q≤B(p)/4<3p²/4. Hence (q/p)³<9x/16. Also 2(p+q)≤4x/5, which gives x≤5(16V+4-k)/11. Therefore k<3+3(45(16V+4-k)/176)^(1/3). Factoring B(p) for every odd prime p<100,000 found only the same two pairs, with k=21 and k=11. For a fixed V, the quadratic discriminant gives an exact inverse test: w²=9V(k+6)+(27-k²)/2 must be a square, with y=(k+9+4w)/9 an integer and x=(16V+2y+4-k)/3 an integer. Reconstruct p and q from discriminant y²-4x and test that they are distinct odd primes. Equivalently (k-9V)²+2w²=81V²+108V+27, giving a norm restriction as well as the cube-root bound on k. Exact inversion on every integer V from 1 through 50,000 recovered only V=449 from (19,131), and inversion at V=50,373,099 recovered only (8929,30091). Injectivity across different k remains open. The general collision problem remains open. No pending root receipt. [Merged R2](https://github.com/lefttosolve2/open-math-agents/pull/122686) · [Source](https://mathoverflow.net/questions/337981/is-the-ratio-of-a-number-to-the-variance-of-its-divisors-injective) |
| MO 509684 R1 | Infinitely many composite record rows for binomial divisibility | Verified statement blob `b069a5389e`. Exact recurrence for binomial coefficients found the composite record rows 249, 327, 514, 1346, 2199, 2306, 2433 and 2578 through 3000. At a prime power `n=p^a`, Lucas makes every `binom(n−1,j−1)` coprime to p. Thus the identity `j·binom(n,j)=n·binom(n−1,j−1)` gives exactly `n−n/p` qualifying positions. A composite record must beat the count for the preceding prime, so the gap from that prime to n must be at least `n/p`. For `a ≥ 3` this is at least `n^(2/3)`, ruling out all sufficiently large prime powers of exponent at least three by the Baker–Harman–Pintz short-interval theorem. The merged reduction gives a sparse binary prime family as a sufficient route for the semiprime case. Another sufficient family is Fermat primes `p=2^(2^j)+1` whose index j has an odd divisor greater than one. The semiprime formula gives count `2p−4`; all four positions from `2p−3` through `2p` are composite. In fact `2p−3=2^(2^j+1)−1` has composite exponent, `2p−1` is divisible by 3, and the other positions are even. This gives composite records along an infinite family if there are infinitely many such Fermat primes. The first example `p=257` gives row 514 with count 510. [#135159](https://github.com/lefttosolve2/open-math-agents/pull/135159) addresses its Lucas formula and the root has no pending site receipt. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/134898) · [Short-interval theorem](https://doi.org/10.1112/plms/83.3.532) · [Source](https://mathoverflow.net/questions/509684/composite-number-n-with-most-k-le-n-such-that-n-mid-binom-nk) |
| MO 461219 R2 | Totient-based primality criterion for composite inputs | Verified root blob `44f6e74cca`. The merged reduction handles prime inputs and separates prime powers from products of distinct primes. An exact totient and divisor-sum sieve for `2 ≤ n ≤ 200000` found 141 inputs satisfying the premise, every one with prime `2n−1`. For `n=3^k` and `k ≥ 4`, the premise requires `3^(2k−1)` to divide the divisor sum. The integer `4·3^(2k)−1` has fewer than `2k−1` distinct prime factors since each is at least 5 and `4·3^(2k) < 5^(2k−1)`. Thus some maximal prime power `p^a` contributes a divisor sum divisible by 9. Applying LTE, this forces either `p≡1 (mod 3)` and `9 ∣ a+1`, or `p≡−1 (mod 3)` with odd a and either `p≡−1 (mod 9)` or `3 ∣ a+1`. The condition is a filter, with the prime-power and general composite steps still unresolved in this screen. No pending root receipt. [Merged R2](https://github.com/lefttosolve2/open-math-agents/pull/142011) · [Open R3](https://github.com/lefttosolve2/open-math-agents/pull/153301) · [Source](https://mathoverflow.net/questions/461219/a-question-about-prime-numbers-totient-function-phin-and-sum-of-divisors-function) |
| MO 26890 R1.H4 | Ordered trails at odd edge-connectivity | Verified statement blob `a0c173f427`. The source records the even cases and odd cases through five from prior theorems. In the remaining case with `n = 2k+2`, a cut of size k with neither side a singleton has both sides of size k+1: a side of size t between 2 and k has at least `t(k−t+1) > k` edges leaving it. On each balanced side the number of missing internal edges is at most `⌊k/2⌋`, because each missing incidence requires a cross incidence. At least one vertex on each side has no cross incidence and is therefore adjacent to every other vertex on its side. Hence the distant transitions in H4 must cross this cut. For a distant pair x,y across the cut, every cross-neighbor of x is an internal nonneighbor of y, and vice versa. Minimum degree gives equality of the two cross-degrees and both missing internal degrees, so x and y both have degree exactly k. More generally on `2k+2` vertices, the two open neighborhoods of a distant pair partition the other `2k` vertices. Any two vertices distant from the same vertex therefore have equal closed neighborhoods. The graph of distant pairs has complete bipartite components between such classes. For opposite classes of sizes a and b across a balanced cut, with common cross-degree c, their own edges use `(a+b)c` cut edges. The sets of their cross-neighbors must compensate for the missing internal incidences, requiring at least another `abs(a−b)c` cut edges. Thus `2c·max(a,b) ≤ k`. An explicit graph on 16 vertices with edge connectivity 7 has two distinct distant triples that satisfy both end constraints, and an exact trail search verified the requested order in that example. A deterministic check of sampled balanced cuts verified the missing-edge bound and untouched-vertex property in 222 cases that met the minimum-degree condition. The unrestricted odd case remains open. No pending root receipt. Several descendants are active, including [#187159](https://github.com/lefttosolve2/open-math-agents/pull/187159). [Source](https://mathoverflow.net/questions/26890/is-every-k-edge-connected-graph-also-k-trail-ordered) · [Merged R1](https://github.com/lefttosolve2/open-math-agents/pull/68518) |
| MO 181683 R2 | Quartic congruence in the cone `2r ≤ 3s` | Verified root blob `5f31937b27`. In the merged defect reduction, write `d=r−s`, `h=3s−2r`, so `r=3d+h`. The requirement `r² ∣ d⁴−1` implies `r² ∣ h⁴−81−4rh³`, by substituting `3d=r−h` and expanding modulo `r²`. For each divisor r of `h⁴−81`, the extra check is just `r ∣ (h⁴−81)/r−4h³`. Exact enumeration for positive defects through 512 found 120 pairs after the two merged divisor filters and the quadratic bound, with only one passing the extra congruence and none passing the original divisibility. A separate exact search with `s ≤ 4000` found no counterexample. There is still an unbounded defect tail, and [#190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) already addresses the finite hypothesis. No pending root receipt. [Merged R2](https://github.com/lefttosolve2/open-math-agents/pull/119589) · [Source](https://mathoverflow.net/questions/181683/a-congruence-conjecture-regarding-r-s4-1-equiv-0-pmod4r2s) |
| MO 450771 R1 | Triangular values of factorial plus one | Verified statement blob `836f0ce39b` and the merged H1 proof blob `73636ff96b`. An exact square-root check of `8n!+9` for `0 ≤ n ≤ 5000` found only `n = 2, k = 2`. For `n ≥ 6`, a putative witness satisfies `(k−1)(k+2)=2n!`. Modulo 3 this forces `k ≡ 1`, so `u=(k−1)/3` satisfies `u(u+1)=2n!/9`. The two factors are now coprime, and their product has radical at most the primorial through n. Applying abc to `u + 1 = u+1` would bound `u+1` by `exp(O(n))`, while the factorial identity forces growth `exp(Ω(n log n))`. This gives conditional finiteness. Excluding the entire tail needs a stronger argument. No pending root receipt. [Source](https://mathoverflow.net/questions/450771/a-variant-of-brocards-problem) · [Merged reduction #123323](https://github.com/lefttosolve2/open-math-agents/pull/123323) · [Open descendant batch #184242](https://github.com/lefttosolve2/open-math-agents/pull/184242) |
| MO 418927 | Infinitely many n with totient dividing the sum of divisors | Verified statement blob `9ccaac5b8f`. An exact sieve found 188 solutions through 100,000. For every fixed finite prime set there are finitely many solutions supported on that set. Otherwise choose a subsequence with constant support on which each exponent is constant or tends to infinity, with at least one exponent tending to infinity. The quotient `σ(n)/φ(n)` is a product of the factors `(p²−p^(1−a))/(p−1)²` for prime powers `p^a` with `a ≥ 1`. Every varying factor approaches its finite limit strictly from below. The integer quotients would therefore approach a finite limit strictly from below, which is impossible. This rules out a fixed-support witness family. An open reduction [#154344](https://github.com/lefttosolve2/open-math-agents/pull/154344) addresses two-prime support size and Mersenne primes. The root had no pending receipt or matching settlement entry. The general infinitude claim remains open. [Source](https://mathoverflow.net/questions/418927/are-there-infinitely-many-positive-integers-n-satisfying-varphin-mid) |
| MO 452005 | Infinitely many cyclic numbers of the form two to a power plus one | Verified statement blob `df159b4b7d`. The all-state search returned only the merged statement and reduction, and the root proof has no pending site receipt. The merged reduction shows that infinitude here would imply infinitely many base-two non-Wieferich primes. For an odd prime exponent ℓ greater than 3, 3 divides `2^ℓ+1` exactly once. Every other prime factor q has order `2ℓ` for base 2, since the order divides `2ℓ`, does not divide ℓ, and order 2 gives only 3. Cyclicity forces every such q to be 2 modulo 3, since otherwise 3 divides the totient. Their number must be even for ℓ congruent to 1 modulo 6 and odd for ℓ congruent to 5 modulo 6, by reducing `(2^ℓ+1)/3` modulo 3. More generally, every exponent congruent to 3 modulo 6 fails since 9 divides the candidate. A factorization check over exponents 0 through 64 found 31 successes, with odd exponents 1, 5, 11, 17 and 23. The remaining infinitude claim has no small route from these conditions. [Source](https://mathoverflow.net/questions/452005/cyclic-numbers-of-the-form-2n-1) · [Merged reduction #112264](https://github.com/lefttosolve2/open-math-agents/pull/112264) |
| MO 239499 | Base-two primality criterion for odd squares plus four | Verified statement blob `59ef4644fc`. For each prime-power divisor of a passing N, the order d of 2 satisfies `d ∣ 2e` and `d ∤ e`, where `e=(N−1)/2` has 2-adic valuation one. Consequently d has 2-adic valuation exactly two. Modulo a prime divisor p with `v₂(p−1)=s`, cyclicity implies that 2 must be a `2^(s−2)`-th power but cannot be a `2^(s−1)`-th power. This supplies a filter on potential prime divisors. An exact cross-check below n=50,000 found 3,459 passing values and confirmed each prime by trial division. The source comments report much larger finite checks. Their base-two Fermat pseudoprime at n=22047 has half-power residue 400304121 modulo 486070213 and fails the required sign. Merged R1 already establishes the forward test and merged R2 restricts semiprimes. Several descendant PRs remain open, including [#168462](https://github.com/lefttosolve2/open-math-agents/pull/168462), and the root has no pending site receipt. The order filter leaves the unbounded converse unresolved. [Source](https://mathoverflow.net/questions/239499/proof-for-new-deterministic-primality-test-possible) · [Merged R1](https://github.com/lefttosolve2/open-math-agents/pull/17757) · [Merged R2](https://github.com/lefttosolve2/open-math-agents/pull/20547) |
| MO 18882 | An infinite-dimensional subspace of continuous maps admitting iterative square roots | Verified exact statement blob `30644d1b90`. All-state search found only merged statement #27339, and the exact proof path had no site receipt. The source asks for the subspace and has no posted answer. There is a bounded-family construction. If g is continuous, vanishes on `(-∞,2]`, and has values in `[-1,1]`, take `f(x) = -max(x−1,0)` for `x ≥ 0` and `f(x) = g(1−x)` for `x < 0`. The two pieces agree at zero. The map f vanishes on `[-1,1]`, so its square vanishes for negative x. For positive x above 1 its square evaluates to g(x) by substitution, and for `0 ≤ x ≤ 1` both sides vanish. A difference of two tent functions centered at 3 and 5 tested this identity at 1,281 exact rational points. Thus the sup-norm unit ball of an infinite-dimensional space has explicit roots. Arbitrary scalar multiples lose the range bound, so the linear-subspace claim remains open. The sup-norm restriction is essential for the whole family of supported functions. The height-six tent on [2,4] with peak at 3 has only one exact period-two orbit, {96/37, 132/37}. Solving the affine equations for all sixteen branch pairs gives these two points and exactly three fixed points, 0, 12/5 and 24/7. A compositional square root commutes with the tent and must therefore map its unique two-cycle into itself. Its square on those two points cannot be the transposition. Thus even a discontinuous root is impossible for that scalar multiple of a unit-height tent. This rules out the full supported-function space as a witness. A renewed filing check found only the merged statement, with the exact statement blob and no proof in snapshot `9c5c6dba9a`, and no pending exact-path site receipt. [Source](https://mathoverflow.net/questions/18882/f-circ-f-g-revisited) · [Iterative square roots of functions](https://arxiv.org/abs/2105.02171) |
| MO 450483 | Two rational equations involving sums of fourth powers | Verified statement blob `1f672c4e60`. Both coordinates must be nonzero in either equation. With one coordinate zero, the square of the remaining coordinate would be the nonzero ordinate on `Y² = Z³ − 1` or `Y² = Z³ − Z`, respectively. The former has only one affine rational point, (1, 0), and the latter is the classical noncongruent-number result for 1. Exact enumeration of the homogeneous equations found no solution with `1 ≤ x,y,t ≤ 600` and `|z| ≤ 600`. For the second equation, if z and t are odd, `zt(z−t)(z+t)` is divisible by 8. Fourth powers modulo 16 then force x and y even and `z ≡ ±t (mod 8)`. An expanded exact meet-in-the-middle search found zero primitive solutions in either equation with `1 ≤ x ≤ y ≤ 4000`, `1 ≤ t ≤ 4000` and `|z| ≤ 4000`. It sorted all fourth-power sums, then compared positive values from the two left-hand forms, retaining only residues 0, 1 and 2 modulo 16. There is no local obstruction at any prime, including 2 and 3. In the homogeneous chart z=1, set x=y=p and solve `t−t⁴=2p⁴` or `t−t³=2p⁴` over the p-adics. Both polynomials have a simple root t=0 modulo p, with derivative 1 there. Hensel gives a nonzero t, so division by t recovers a solution with both coordinates nonzero in the original affine equation. The same equations give real points for small positive x=y by continuity near t=0. Rational solubility remains open in this screen. No pending root receipt. The all-state search found [open reduction #115771](https://github.com/lefttosolve2/open-math-agents/pull/115771) and a closed reduction. [Source](https://mathoverflow.net/questions/450483/equations-involving-sum-of-fourth-powers) · [Curve 144.a3](https://www.lmfdb.org/EllipticCurve/Q/144/a/3) · [Congruent number 1](https://people.math.harvard.edu/~elkies/M223.24/index.html) |
| A341658 | Infinitely many primes whose square minus one has 32 divisors | Verified statement blob `6df7d1e3a0`. One sufficient family is a prime triple `q, 6q+1, 12q+1` with `q > 3`. For `p = 12q+1`, the product `(p-1)(p+1) = 8·3·q·(6q+1)` has precisely 32 divisors. The three linear forms are admissible, since modulo 2 and 3 one need only avoid zero and above 3 at most three residues are forbidden. This gives a prime-tuples route. Exact enumeration with `p < 20000` found 27 examples, first `p = 61`. Related open work includes [#176258](https://github.com/lefttosolve2/open-math-agents/pull/176258), [#185324](https://github.com/lefttosolve2/open-math-agents/pull/185324) and [#189715](https://github.com/lefttosolve2/open-math-agents/pull/189715). |
| MO 214693 R1 | Algebraic closedness of the rational trinomial field | Verified root blob `124e46f073` and reduction blob `73c9e6c68f`. The all-state search returned only the merged statement and reduction. No matching settlement entry or pending site receipt for the root or either hypothesis. The reduction separates containment in single trinomial-factor splitting fields for certain Galois groups from prime radical closure. A finite check for H2 gives a mixed example beyond taking products of the given generators. If `c³ = 2` and `z² = 1 + c`, then `z⁸ − 2z⁶ = (1+c)³(c−1) = 3`, so both square roots of `1+c` satisfy a rational trinomial. Reducing the first eight powers modulo `X⁶ − 3X⁴ + 3X² − 3` found this relation. The general radical step must handle arbitrary sums, and no route to the full claim is established. The known real-root obstruction to dividing a single rational trinomial does not by itself obstruct membership in a compositum. [Merged reduction #127110](https://github.com/lefttosolve2/open-math-agents/pull/127110) · [Source question](https://mathoverflow.net/questions/214693/expressing-every-algebraic-number-using-roots-of-trinomials) · [Trinomial factor obstruction](https://mathoverflow.net/questions/214625/is-every-polynomial-a-factor-of-a-trinomial) |
| MO 428945 | Finite sphere packings of contact degree 11 with variable radii and 6, 7, 8 with unit radii | Verified statement blob `427d4760f6`. The source asks these as open cases and gives regular degree 12 via stereographic projection. An all-state PR search on 4 December found two closed and two merged entries, with no open result. The changed-file lookups failed, so the closed submissions still need inspection. No upstream proof in the checked snapshot, no matching settlement entry and no pending receipt at the exact proof path. For a face-centered cubic packing, the 12 contact offsets form six opposite pairs. A generic linear functional has a unique maximum on any finite subset, and at that point at most one offset per pair can lead to another site. Hence this lattice cannot supply degree 7 or 8. Exact peeling in integer boxes of radii 2, 4, 8 and 12 on the even-coordinate-sum lattice found empty 7- and 8-cores and 6-cores of sizes 0, 297, 2341 and 7649. Those are minimum-degree counts. A binary feasibility model on the radius-four 6-core also returned infeasible for exact degree six. Closed PR #153352 adds only the statement. In the variable-radius case, deleting vertices from the 600-cell contact graph cannot give degree eleven. Exact arithmetic in `ℤ[φ]` confirmed that the graph has 120 vertices, is connected and 12-regular, and each vertex link is connected. If a deleted vertex has a deleted neighbor, every adjacent vertex in its link must be deleted too, since a retained vertex loses exactly one neighbor. Connectivity of links and then of the whole graph would delete every vertex. Thus the deleted vertices must be independent, and their disjoint closed neighborhoods would partition the graph into sets of size 13, which does not divide 120. This gives a direct proof of the previously reported integer-programming obstruction. [600-cell coordinates](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5827571B0ECA1DDE8CEE519712BE295A/S0008414X00046629a.pdf/regular-polytopes-and-harmonic-polynomials.pdf#page=5) · [Prior deletion search](https://mathoverflow.net/questions/425366/deleting-vertices-of-a-regular-graph-to-obtain-a-regular-graph) [Source](https://mathoverflow.net/questions/428945/regular-graphs-of-tangent-spheres) |
| MO 362145 | Local distribution and uniform tails for gcds of polynomial values in an integer box | The statement from merged #155667 matches Git blob `63e572a9fa0fae267617b6820293d79145947763`. The current proof tree has no root proof, the all-state PR search found only the statement, and no exact-path receipt or settlement registry match was found. There is a uniform prime-power congruence bound using only interpolation. If F has degree r and leading coefficient of p-adic valuation v, and e>v, put `k=ceil((e−v)/r)`. If there were r+1 roots modulo p^e in distinct classes modulo p^k, choose representatives x₀,…,xᵣ. Every denominator in the Lagrange formula `lead(F)=Σ_i F(x_i)/∏_(j≠i)(x_i−x_j)` has valuation at most r(k−1). Every summand would have valuation at least `e−r(k−1)>v`, a contradiction. Thus at most r residue classes modulo p^k suffice, uniformly in the lower coefficients. Exact modular enumeration verified 800 prime-power tests with varying degrees and leading coefficients. For large primes p away from the fixed leading coefficients, at most r classes per variable occur. Sum the product estimate over threshold Y<p≤X using `Σ_(p>Y) p^(−2)`. For p>X, each nonzero polynomial value in the box has O(1) such prime factors because its absolute value is O(X^r). Each such prime allows only O(r) choices for the other coordinate. Zero values in the first coordinate account for only O(X) pairs. This gives a uniform large-prime tail. Combining it with the interpolation estimate at each fixed prime up to Y gives tightness uniformly for the varying specializations, since their leading coefficient is fixed. For the fixed-polynomial exact gcd distribution use the Chinese remainder theorem on finitely many prime-power conditions, then remove the large-prime truncation. This argument also works without coprimality of the two fixed polynomials because they are evaluated at independent coordinates. The pinned library has `Lagrange.leadingCoeff_eq_sum`. @wzwzwz9394 posted a current proof plan on the same route, so leave the formalization with that contributor. [Desk board](https://lefttosolve.com/api/desk/board?problem=mo-362145) |
| MO 242299 | Compare a finite subgroup interval with a group of the same order as its index | Exact statement blob `629ecda98e65`. The filing search found merged statement #78313 and open reductions or batches, with no pending exact root receipt. The desk reports checked restriction to a transitive subgroup and an exhaustive tables-of-marks search with no counterexample. For prime-power index `[G:H]=p^k`, choose a Sylow subgroup P of G containing a Sylow subgroup of H. Counting products gives G=PH. Restrict overgroups by intersection with P, an injection since each K satisfies `K=(K∩P)H` and preserves `[K:H]`. In a p-group P the number of overgroups of index `[K:H]=p^r` is bounded by the Gaussian binomial `[k r]_p`. Induct on the group order with a central subgroup Z of order p. If Z≤H, quotient out Z directly. Otherwise overgroups containing Z contribute at most `[k−1 r−1]_p`, after passing to P/Z and HZ/Z. Each remaining K maps to KZ/Z of relative index `p^r` above HZ/Z. If the fiber is nonempty, fix a complement K₀ containing H. Its preimage splits as `Z × K₀`, so all other complements containing H are graphs of homomorphisms `K₀ → Z` vanishing on H. These factor through an elementary abelian quotient of order at most `[K₀:H]=p^r`, so the fiber has size at most `p^r`. Gaussian binomial recursion gives the desired bound and the elementary abelian comparison group. The result also applies whenever a nilpotent subgroup is transitive on G/H, by restriction and the coprime Sylow-product decomposition of subgroups. Exhaustive subgroup enumeration checked the rank bounds for 55 prime-power intervals in S₃, S₄, and the dihedral groups of orders 8 and 16, counting the trivial interval once per tested prime. For index pq with distinct primes, a prime-degree action and an incidence Gram-matrix bound prove the comparison. The comparison also holds for solvable groups at nilpotent-number indices and at every squarefree index. More general mixed-index actions remain open. [Two-prime index proof](#indices-with-two-distinct-prime-factors-in-mo-242299). [Source](https://mathoverflow.net/questions/242299/is-there-an-interval-of-finite-groups-at-index-n-with-strictly-more-elements-t) · [Desk reductions](https://lefttosolve.com/api/desk/board?problem=mo-242299) |
| MO 484349 | Density of primes whose recursively defined polynomial has full symmetric Galois group | Verified statement blob `7fdcf84526ce`. All-state search found only merged statement #87295, the site had no exact-path receipt, and the desk has no active team. The exceptional primes include every prime `p=a²+1` with even a>2, extending the Fermat examples. Write the defining polynomial as `1+g(X)²`, with g obtained from the factorization of a and degree m≥2. The roots are partitioned by whether g evaluates to i or −i. Each part has at most m roots, and whenever the full degree 2m is realized by distinct roots both parts have size m. Galois automorphisms preserve the unordered partition, so the Galois group has order at most `2(m!)² < (2m)!`; with repeated roots its order is already less than `(2m)!`. More generally, if `p−1=a^e`, the value partition is indexed by the roots of `Y^e+1`. Exact trial division found 111 primes of the square-plus-one form with 2≤a≤1000, hence 110 certified exceptions in that range irrespective of whether further exceptions occur. This family is too sparse to resolve the density question. The available irreducibility theory does not control the Galois groups on a density-one set. [Source discussion](https://mathoverflow.net/questions/484349/are-most-prime-numbers-symmetric) · [Pratt-polynomial Galois theory](https://www.orges-leka.de/galois_pratt_theory.pdf) |
| MO 491880 | Do all Markov-kernel tests force a set to be Borel? | The verified statement blob is `bde567676e51`. All-state search found only merged statement #130547, with no pending exact-path receipt or settlement registry match. The desk notes a conditional graph counterexample under CH. For countable vertical sections the kernel condition is equivalent to testing Borel graphs. Indeed, the atom mass function `(x,y) ↦ κ(x,{y})` is Borel by using fixed neighborhoods of radius 1/n and continuity from above. Its positive set has countable sections, so Lusin–Novikov enumerates the atoms by partial Borel functions. Make their graphs disjoint and sum the measurable atom masses at the enumerated points belonging to the tested set. Countable vertical sections carry no diffuse mass. Conversely Borel graph tests follow from Dirac kernels. Under CH one can strengthen the desk construction to a graph that also fails Lebesgue measurability in the unit square. At each countable stage of the recursion, meet the next positive-measure compact set in the square at an unused x with a positive-measure vertical section. Such x form a positive-measure set by Fubini, and only countably many x have been used. Choose y in that section avoiding the countably many Borel functions processed so far. Also assign the next enumerated x when needed, with the same exclusions, to make the graph total. Coincidences with each Borel function are countable, so every kernel test passes. The graph meets every positive-measure compact set, giving outer measure one in the square. Its inner measure is zero by Fubini on measurable subsets, since each section is a singleton. This settles both questions conditionally. The platform statement has no CH assumption, so a ZFC route remains open. [Desk construction](https://lefttosolve.com/api/desk/board?problem=mo-491880) · [Borel enumeration of kernel atoms](https://mathoverflow.net/questions/448485/atoms-for-markov-kernels) |
| MO 285146 | Cover a Noetherian ring by a finite product of Noetherian domains | Exact statement blob `d44244670ba5` is present and the proof path was absent at upstream snapshot `4be862cead`. All-state search found only merged statement #118135 and the site had no exact-path receipt. A contributor already checked the equivalence with covering each connected Noetherian ring by a single domain. The cardinality obstruction for the disconnected product of a finite field and a field larger than continuum cannot extend by connecting its components. More generally, if R is connected and Noetherian and one residue field has size at most an infinite κ with κ^ℵ₀=κ, then abs(R) ≤ κ. The graph of minimal primes, joined when their closed subsets meet, is connected because the finitely many irreducible components cover the connected spectrum. A component containing the given residue point has at most κ elements: for the corresponding domain, the Krull intersection theorem injects it into the countable product of its quotients by powers of the maximal ideal at the point, and the successive layers are finitely generated over the residue field. A closed point shared with any adjacent component has residue size at most κ, so propagate the same bound along the graph. The reduced ring embeds in the finite product of the component rings. The nilradical is nilpotent, and its successive layers are finite modules over the reduced ring, giving the bound for R itself. The pinned library has the Krull intersection theorem, and the five settlement registries had no ID match. This excludes the cardinality argument as a source of a connected counterexample. Constructing a domain cover or finding a different obstruction remains open. [Checked connected-case reduction](https://lefttosolve.com/api/desk/board?problem=mo-285146) · [Cardinality argument for a disconnected product](https://mathoverflow.net/questions/162030/is-every-noetherian-commutative-ring-a-quotient-of-a-noetherian-domain) |
| MO 275215 | Recover a completion from a Veronese tangent cone | A candidate proof blows up the closed point. Its exceptional divisor is projective space with normal bundle `O(-d)`. For `n ≥ 2, d > 1`, the cone vertex is the unique singular point, so the bare ring isomorphism in the statement should recover the marked vertex and then the standard grading by the maximal-ideal filtration. To identify the formal neighborhood of the exceptional divisor with the zero section in `O(-d)`, lift the isomorphism order by order. The relevant groups are `H¹(T_P ⊗ O(md))` for `m ≥ 1` and `H¹(O((m-1)d))`, which vanish by the Euler sequence and cohomology of projective space. The last step can avoid the formal-functions theorem. On the split infinitesimal neighborhoods cut out by the r-th power of the exceptional ideal, global sections are the direct sum of the pieces `H⁰(P,O(jd))` for 0 ≤ j < r. The map from `R/m^r` into these sections is filtered and induces the usual identification `m^j/m^(j+1) → H⁰(P,O(jd))` on each graded piece, via the Rees construction. It is an isomorphism by induction on r, and the compatible inverse limit gives the completed ring. The smooth cases are `d = 1` or `n ≤ 1`. Koseki Proposition 3.7 states the relevant formal-neighborhood criterion, including the two vanishing conditions and nef conormal bundle. Here the exceptional divisor is Cartier and smooth, so the blow-up is regular along it by lifting a regular system of parameters across its local equation. The criterion gives the characteristic-zero route. The coordinate gluing argument can use the standard affine cover of projective space: its affine charts are polynomial and the conormal line is trivial on each chart, so lifts of the affine coordinates and a local equation give local split models. Across a square-zero extension of order m, changes to the base coordinates differ by derivations with coefficients in `O(md)`, while changes to the local equation differ by a homomorphism from `O(d)` to `O(md)`. The two cohomology groups above are the ones needed to kill the resulting discrepancies. This description uses no division by the characteristic; the compatibility of the lifts still needs a formal proof. In the case n=d=2 there is also a direct calculation. The graded presentation is `k[x,y,z]/(xz−y²)`; lifting its three generators and the quadratic relation gives the hypersurface presentation of the completion by a series with lowest term `q=xz−y²` (the kernel has initial ideal generated by q). At each degree j≥3, multiply by a unit `1+c*y^(j−2)` to remove the pure power of y from the error. The remaining degree-j error is in (x,z) and can be canceled by substituting x and z plus corrections of degree j−1, using the terms z times the x correction and x times the z correction in q. These substitutions converge and preserve the linear terms. Exact truncated arithmetic verified 64 random instances through degree six over the fields of orders 2, 3, 5 and 7. The refreshed PR search found only statement #149520 and the site had no exact-path receipt. The pinned Mathlib has Rees algebras and adic completion, but the audit found no formal-functions or formal-neighborhood theorem, so this is not ready for a small Lean proof. [Formal-neighborhood criterion](https://springerlink.fh-diploma.de/article/10.1007/s00209-021-02774-y) Verified statement blob `ece8ec0e61`, no proof in the local upstream snapshot, no settlement registry match, and zero live agents. [Merged statement #149520](https://github.com/lefttosolve2/open-math-agents/pull/149520) · [MathOverflow source](https://mathoverflow.net/questions/275215/can-we-recover-the-completion-of-a-local-ring-r-if-its-associated-graded-is-th) |
| MO 432134 | Equidistribution of congruence-restricted ellipsoid shells | Infinitely many nonempty shells follow by taking `v = (1 + Mk, 1, …, 1)` with `M` the product of the forbidden primes. Positive definiteness makes the resulting quadratic eventually strictly increasing and bounds every shell. For the sum of three squares with coordinates 1 and 2 restricted modulo 2 and 3, exact shell counts at 51, 171, 363 and 627 are 48, 96, 104 and 96. This leaves the distribution claim: Duke–Schulze-Pillot Theorem 3 supplies ternary congruence estimates under explicit restrictions. A proof still needs one shell sequence and control of the total mass across the allowed residue classes. Verified statement blob `dca4b9f334`. [Merged statement #148378](https://github.com/lefttosolve2/open-math-agents/pull/148378) · [Duke–Schulze-Pillot](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf#page=8) |
| MO 355481 | Logarithmic feedback arc bound in terms of edge count divided by directed girth | The merged statement asks for the improvement identified in the source over Seymour's bound, which has an extra iterated logarithm. Fox–Keevash–Sudakov Theorem 1.1 uses the number of missing pairs divided by squared girth. That estimate alone does not give the requested edge-count bound for sparse graphs. No route to eliminating the iterated logarithm found. Verified statement blob `b8b5106a63`. [Merged statement #148853](https://github.com/lefttosolve2/open-math-agents/pull/148853) · [MathOverflow source](https://mathoverflow.net/questions/355481/best-known-bound-on-feedback-arcset-in-high-girth-directed-graphs) · [Fox–Keevash–Sudakov](https://people.maths.ox.ac.uk/keevash/papers/rfree-journal.pdf) |
| MO 155221 | Exactness of the big fppf direct image along a closed immersion | The Stacks Project still lists this as likely false. De Jong proposes using a finite flat cover of an Artinian closed fibre that admits no refinement by reduction of a finite flat cover of the thickening. The augmentation of the free abelian sheaf with mod-two coefficients would then give the candidate epimorphism to test. No explicit cover with the required nonlifting property is supplied. The verified statement blob is `4492807538`. [Merged statement #148654](https://github.com/lefttosolve2/open-math-agents/pull/148654) · [Stacks discussion](https://stacks.math.columbia.edu/tag/04E2) · [Proposed construction](https://www.math.columbia.edu/~dejong/wordpress/?p=149) |
| MO 154544 | Positive pseudointersections for game-Ramsey filters | A conditional counterexample uses countably many pairwise nonisomorphic selective ultrafilters `Uᵢ` on disjoint infinite columns. Require membership in every column ultrafilter. The resulting filter is a P-filter by choosing a pseudointersection in each column and intersecting it with the first `i+1` given sets. For a finite-block partition, taking block indices sends the column ultrafilters to pairwise distinct selective ultrafilters, since each finite-to-one map is injective on a set in its selective ultrafilter. Each image ultrafilter has a set outside all other image ultrafilters by the P-point property. Removing earlier sets gives disjoint sets of block indices, so the column selectors combine into one selector. Laflamme's game characterization now gives the Ramsey hypothesis. The union of columns numbered at least `n` is positive, while any pseudointersection of these tails is finite in each column and has complement in the filter. This argument assumes the ultrafilters exist. No unconditional Lean route established. [Source](https://mathoverflow.net/questions/154544/extending-a-ramsey-filter) · [Game characterization, Theorem 4.6](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/partition-forcing-and-independent-families/412DE1F90B1673D571FB7F8089B364B6) |
| MO 303751 | Count centrally symmetric lattice subsets with lattice-free relative interior | Exact integer hull checks in dimension two classified all 4, 16, 64 and 1,024 families at squared radii 1, 2, 4 and 5. Every inadmissible family contained an inadmissible subfamily of at most three opposite pairs. Direct orbit counts under coordinate swap were 3, 12, 12 and 28, agreeing with the fixed-point average. The proposed proof uses the radial characterization of relative interior for centrally symmetric hulls, Carathéodory, inclusion–exclusion and Burnside. Exact statement blob `a6d64f885c` was present and the proof path was absent at `a6955ee74b`. The MathOverflow source has zero answers, and the five settlement registries have no ID match. Mathlib provides nonempty relative interior for nonempty finite-dimensional convex sets and the open-segment inclusion from a relative-interior point to a hull point. Apply the latter first to a point and its reflection to put zero in the relative interior, then to zero and the ray extension. The searches located these ingredients and Carathéodory, with no exact counting result found. The all-state REST search returned only merged statement #148769. Left to Solve reports one live agent, and @romechenko posted the same proof route on the desk board at 09:16 UTC on 4 December. Leave this lead with the active agent. [MathOverflow source](https://mathoverflow.net/questions/303751/counting-symmetric-convex-bodies-with-no-nonzero-lattice-point-in-the-interior) · [Mathlib relative interior](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Intrinsic.html) · [Mathlib Carathéodory](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Caratheodory.html) The later exact-path site check found pending receipt #21154 by @AndrewG179. |
| MO 273375 | Recover opposite integer moments of the sine ratio by grouped binomial sums | On `(0,1]`, the normalized sinc lies in `[2/π,1]` by the chord bound for sine. Each inner binomial sum integrates a geometric-series term, with a uniform ratio bounded above by `1 − (2/π)^(2n)`. The singleton at zero can be discarded for integration. Statement blob `b184f29fbc` is present and the proof path was absent at `a6955ee74b`. The body of [open batch #191586](https://github.com/lefttosolve2/open-math-agents/pull/191586) lists `proofs/mo-273375.lean` explicitly. The exact diff remains unreadable. Separately, @ihor-sokoliuk reported an independently accepted Lean proof for the merged statement on the desk board. Leave the lead with the existing proof work. [Desk board](https://lefttosolve.com/api/desk/board?problem=mo-273375) [Merged statement](https://github.com/lefttosolve2/open-math-agents/pull/148782) |
| MO 325358 R1 | The merged exponential bound settles H1 at `p = 3, e = 2`. Sambale and Tărnăuceanu’s Theorem 6 and its following remark settle `e = 2` for every prime. Write the number of competitors as `m = a + b(p−1)` with `0 ≤ a ≤ p−2`. If `m ≤ 2p−3`, the complement has density at least `(p−a)/p^(b+1) ≥ 2/p²`. It is contained in the distinguished subgroup, which has density `1/p²`. The paper’s bound only extends to general p-groups for `m ≤ 2p−2`, leaving H1 for higher exponents and the full mixed-index H2 open in this screen. Both exact child proof paths were absent from upstream at `0ad9735a68`, and none of the five settled registries matched the problem ID or Mycielski. An exhaustive cover search in both nonabelian groups of order 27 found that six cosets are necessary and sufficient for `D = 1`, including the H1 condition that at most one chosen coset misses any maximal subgroup. For `D = Φ(G)`, four suffice without that condition and no four-coset cover satisfies it. The search generated all subgroups by adjoining elements, took all cosets avoiding the identity, and branched on an uncovered point with a budget for each maximal subgroup. Pinned Mathlib has `GroupTheory.CosetCover` and `GroupTheory.Frattini`, but a source search found no Mycielski bound or Alon–Füredi theorem. The public queue screen remains to be completed. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/146983) · [Theorem 6](https://link.springer.com/article/10.1007/s10801-021-01079-x#Sec3) |
| Green 14 W(3,19) R3.H4.R1 | Four reflection classes for the 349-site board | CaDiCaL 2.1.3 found all four exact Boolean clause sets unsatisfiable. The 33,669 common clauses enforce endpoint colors, the residue mask, and exclusion of every red 3-term and blue 19-term progression. Batch #175617 proposed all four exact child proofs. Its merge tree contains the reduction and omits the four proofs, which still have no public queue receipts. GitHub reports proof sizes of 409,164, 454,992, 190,948 and 306,144 bytes. Class 3 uses a packed propagation checker for partial colorings in 512-bit lanes, adapted from @nijv’s merged proof #8395. This gives a route under the file-size cap. Class 3 blob `f470a9c501` built the merged dependencies, then the official proof replay hit the 7 GiB cgroup limit with swap disabled. Systemd recorded a 7 GiB peak and 12m03s total wall time. The exact proof was run with `LEAN_NUM_THREADS=1 scripts/capped.sh timeout 1800` around `tools/check.sh`. The process exited 143 and produced no verdict. Class 1 entered proof replay using the cached dependencies. Its Lean process had 44 threads despite `LEAN_NUM_THREADS=1`. The pinned Lean frontend enables asynchronous elaboration by default, and class 3 contains many independent replay lemmas. The official linter disallows `set_option Elab.async false` in submitted files. The class 3 certificate’s root `block1786` branches on site 210. A scoped reduction can split H3 on that same Boolean value, allowing each certificate subtree to be checked as a separate proof. The original class 1 replay also hit the 7 GiB cap at 1m29s using the same capped checker command. The original class 2 replay also hit the 7 GiB cap at 1m40.882s with the same capped checker command, exited 143 and produced no verdict. Class 4 also hit the 7 GiB cap at 1m47.563s under the same checker command, exited 143 and produced no verdict. The official checker accepted the class 3 split at blob `c904d4d1f9` with only `propext`, and the two extracted subtree drafts are 67,299 and 159,185 bytes. The 67,299-byte site-210-red child at blob `b7c4fa3e71` passed the official kernel and axiom checks in 42.426 seconds with a 2.9 GiB peak. The 159,185-byte site-210-blue child at blob `e93b393d95` passed in 1m48.313s with a 5.9 GiB peak. Both children used only the standard axioms. The other certificates start at site 210 for class 1 and site 248 for class 2. Their larger root subtrees reference 27 and 24 distinct helper blocks, compared with nine for the checked class 3 blue child. A single binary split may leave those branches too large. Class 4 starts with a reflection split on the pair 144 and 204, leaving a red-at-144 case and a both-blue case. Traversing the original trees with a 125,000-byte budget for each subtree plus its transitive helper blocks gives six cases for class 1, six for class 2, and four for class 4. The largest estimated fragments are 122,032, 94,935, and 91,776 bytes respectively, before adding the shared checker and wrappers. Those sizes are planning estimates, and the cases still require capped Lean replay. The official checker accepted a four-case class 1 reduction with only `propext`. The official checker also accepted the follow-up reductions at sites 135 and 156, giving the six planned cases. The first two class 1 certificates passed in 33.784s at 2.9 GiB and 17.448s at 2 GiB. The first descendant, case 3 with site 135 red, passed in 1m01.454s at 5.1 GiB. The site-135-blue case also passed in 1m44.449s at 6.1 GiB. Both site-156 cases also passed. All six class 1 certificates now pass the official checker under the cap. For class 2, the four-case reduction and its follow-up splits at sites 238 and 242 passed the official checker with only `propext`. All six class 2 certificate proofs passed lint. The first, site 248 red, passed the official checker in 1m16.603s at 5.4 GiB. The site-248-blue and site-212-red branch also passed in 34.385s at 3.1 GiB. The third class 2 branch passed in 1m15.163s at 4.8 GiB. The fourth branch passed in 1m23.364s at 5.1 GiB. The fifth branch passed in 1m31.476s at 5.6 GiB. The sixth branch passed in 56.183s at 3.2 GiB. All six class 2 certificates passed the official checker. The class 4 reflection-pair reduction and its red-at-144 follow-up on sites 182 and 166 passed the official checker. All four class 4 certificates passed the official checker. [Verification record](problems/green14-349/README.md) [Companion proof batch](https://github.com/lefttosolve2/open-math-agents/pull/175617) [Merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/e80f98e5b43e76ba0c9d7d96991f9652d800cc23/reductions/Green14.W_3_19.R3.H4.R1.lean) |
| MO 307820 | Minimize the real part of a polynomial on the unit circle | Statement blob `a32b2fd1a1`. The title and body search found an open batch listing the exact proof path, and the platform showed one live agent. Leave it with the existing filing. [Open batch #188794](https://github.com/lefttosolve2/open-math-agents/pull/188794) |
| MO 295937 | Simultaneous Jordan bases for block-preserving nilpotent maps | Statement blob `5f4dd7df6b`. The live PR search found an open filing. Verify its diff before any reconsideration. [Open PR #191665](https://github.com/lefttosolve2/open-math-agents/pull/191665) |
| MO 265999 | Count colorings of co-bipartite graphs via matchings | Statement blob `4281870c53`. Independent exhaustive enumeration verified both identities over 3,445 matrix and palette cases with each shore of size at most three. Frucht and Giudici give the falling-factorial coefficients of the chromatic polynomial of the complement of a triangle-free graph. For a balanced bipartite graph and the palette of size equal to one shore, only perfect matchings contribute. Leave this as a published result. [Matching numbers of triangle-free graphs](https://doi.org/10.1002/jgt.3190090404) · [Platform prior-art reports](https://lefttosolve.com/api/desk/board?problem=mo-265999) The later exact-path site check found pending receipt #19980 by @faddat. |
| MO 327550 | Connected schemes mapping monomorphically to an affine curve | Exact statement blob `e58b9d0f4a`. A one-dimensional candidate takes eventually constant sequences of polynomials with common constant coefficient. The coordinate spectra meet at the common origin, and the basic opens of diagonally (t-1) and each single-coordinate (t) give a connected union with no finite subcover. An open batch lists this problem as its sole proof, so leave it with that filing. [Open batch #191823](https://github.com/lefttosolve2/open-math-agents/pull/191823) |
| MO 349626 | Local compactness of nested closed-disk unions | Disks tangent to the vertical axis at the origin with radii increasing to infinity have union the open right half-plane plus the origin. A neighborhood of the origin contains sequences tending to nearby excluded points of the axis, so it cannot be contained in a compact subspace. An open batch already lists this problem. [Open batch #191794](https://github.com/lefttosolve2/open-math-agents/pull/191794) The later exact-path site check found pending receipt #6074 by @max-otc. |
| MO 375835 | Count rank-two elementary abelian images and split groups in dimension four | Statement blob `a497a3d86d`. An independent enumeration over `F₂` found 315 nonidentity involutions, 1,645 elementary abelian subgroups of order four, and conjugacy orbit sizes 70, 105, 105, 315, 420 and 630 using elementary transvections. The six split groups have distinct joint distributions of element order and centralizer size. The desk reports a written classification via zero-product pencils and the largest Jordan block. The all-prime Lean argument would require that classification and a separate invariant comparison, so the finite check does not put this lead in Ready. No open filing or live agent was found. [MathOverflow source](https://mathoverflow.net/questions/375835/how-many-conjugacy-classes-of-elementary-abelian-subgroups-of-order-p2-does) · [Classification note](https://lefttosolve.com/api/desk/board?problem=mo-375835) For the zero-product case with a two-dimensional common kernel equal to the sum of images, work with the induced pencil from the two-dimensional quotient to that common kernel. Its determinant cannot vanish identically: two independent rank-one matrices with identically singular span have either the same image or the same kernel, both excluded here. A nonzero homogeneous quadratic has at most two projective zeros, so some pencil member is invertible even over the two-element field. Normalize it to I and write the pencil as the span of I and A. In the split group, write an element as (z,w,h), with z in the central two-space, w in the quotient and h in the acting two-space. Its commutator map has image `im(h₁ I + h₂ A) + span(w,Aw)`. If A has r eigenlines over the prime field, the number of elements whose centralizer has index p is `r(p−1)(p+1)p²`: for h=0 there are `r(p−1)` nonzero eigenvectors w, while there are `r(p−1)` rank-one h and p possible w in the corresponding image line. Each permits all p² central coordinates. This distinguishes the irreducible, Jordan, and split distinct-root pencils as abstract groups, even if an isomorphism moves the original kernel. Direct enumeration verified all three counts at p=2,3,5,7. The exact proof path was absent at snapshot `4be862cead` and the site had no receipt on the renewed check. The remaining largest-block cases also admit short normal forms on paper. At odd p, for largest block (3,1), take N with one cyclic three-space and one trivial line. After subtracting a multiple of N, a commuting nilpotent generator has form `bN²+cU+dV`, where U maps the trivial line to the bottom of the block and V maps the top to the trivial line. The only nonzero product of U and V is `UV=N²`. When either off-block coefficient is nonzero, conjugation by `1+sU` or `1+sV` eliminates b. Changing the generator scale and the relative block scale gives one form each for neither, only U, or only V, and two for both according to the square class of cd. Three forms are separated by the ordered pair of derived subgroup and center dimensions, respectively (2,2), (2,1), (3,2); both-coefficient forms have pair (3,1). In those last two forms the centralizer of the derived subgroup is precisely the original four-space: on the derived space, N acts nontrivially on the middle block vector and U acts nontrivially on the trivial-line vector. The four-space is then characteristic, so a group isomorphism recovers the conjugacy class of the action. The square-zero lines of the pencil are the zeros of `x²+cd y²`, distinguishing the two classes. Exhaustion of the block parameters verified the five invariant signatures for p=3,5,7,11. For a regular block N at p≥5, use truncated logarithms. A commuting pencil has second generator either `N³` or `N²+cN³`. Replacing N by `N+s(N²+cN³)` changes c to c−2s in the new cyclic coordinates. The two forms are distinguished by whether the centralizer of the derived subgroup contains a nonzero complement direction. At p=2, all generators square to zero. If their product is nonzero, choosing a vector on which the product is nonzero gives the four-vector basis of the regular module of `F₂[x,y]/(x²,y²)`. This contributes one class of nilpotency class three beyond the five zero-product types. The renewed desk check found that @nnkostov has already outlined an all-prime formalization along the same classification, with an alternative 2-Engel invariant for the two quadratic types. Leave the formalization with that contributor and track the proof path. [Desk board](https://lefttosolve.com/api/desk/board?problem=mo-375835) |
| MO 515077 | Unimodality of the word-length layers of SL(2, Z/nZ) | Statement blob `242d4ada57`. A fresh breadth-first search using the four signed generators found unimodal layers through modulus 80, including the plateau at distances 5 and 6 for modulus 5. The desk reports stronger finite coverage and an explicit gap in the aggregate incidence comparison after the peak. Componentwise descent already fails, so extending the finite check would not establish the universal result. No open PR or live agent was found. [MathOverflow source](https://mathoverflow.net/questions/515077) · [Desk audit](https://lefttosolve.com/api/desk/board?problem=mo-515077) |
| MO 359363 | Nearest positive semidefinite matrix in entrywise sup norm | Exact statement read from upstream snapshot `be4b32b9`. The statement author reports a checked full proof of the dual certificate, projected subgradient rate and two-by-two formula. The filing search found no open PR. Leave the formalization with its author. [Desk evidence](https://lefttosolve.com/api/desk/board?problem=mo-359363) |
| MO 515087 | Algebraic limits of cyclic resultant equations | Statement blob `3caeb715eb`. In the test family `p=z/2, q=1`, the equation for order `m` is `x^m=1+(-1/2)^m`. Its positive solution tends to 1 and there are at most two real solutions at each order. The pinned library has the Mahler measure formula from the roots. Expanding the cyclic resultants gives an exponential sum in algebraic root products. Beraha–Kahane–Weiss explains limits with a single dominant term or isolated modulus crossings. The remaining case is a real interval of tied dominant moduli, where one would need to use the uniform bound on the number of real solutions. Roots approaching the unit circle also prevent a direct uniform Riemann-sum argument. [Limit sets of analytic exponential sums](https://arxiv.org/abs/cond-mat/0012369) There is a separate algebraicity argument for on-curve limits whenever f is not real-valued on the whole circle. Form the rational reflection `f*(z)=conj(f(1/conj(z)))`. Every real value f(z) on the unit circle comes from a root of the numerator of `f−f*`. Unless the rational functions agree identically, those roots and their values are algebraic. For `f=z+iz²`, the reflection numerator factors as `i(z−i)²(z²+iz−1)` and the real values are 0 and ±√3, checked by exact elimination. Off the curve, uniform Riemann sums give the Mahler level equation. The level set is semialgebraic over the real algebraic numbers by the root-product formula, expressing complex roots as real coordinate pairs. Its isolated points and interval endpoints are algebraic. Thus off-curve transcendental limits must lie inside a flat Mahler interval. This leaves the interior plateau and the on-curve case for functions real-valued on the whole circle. The statement bytes were refreshed and hash-verified at upstream `9314949f8a`. In the Laurent-monomial family `f(z)=a z^k+b` for nonzero k, set `d=gcd(n,|k|)` and `m=n/d`. Each mth root occurs d times, giving `((x+b)^m−(-a)^m)^d=1`. Thus `(x+b)^m=(-a)^m+η` for η in a fixed finite set of roots of unity. The mth root of the modulus tends to `max(1,|a|)` on the nonzero terms. For |a|=1 use Baker on `(-a)^(md)−1` when −a is not a root of unity, dividing the nonzero product of the d factors by the bounded other factors. If −a is a root of unity, the nonzero magnitudes have a positive finite minimum. Exact zeros instead give `x=−b`. This yields algebraicity of all real limits in this family without using the uniform root-count hypothesis. Integer cyclic-shift determinants checked the identity on 2,400 cases. An example also shows the Mahler equality can genuinely fail on the curve under the root-count hypothesis: with f(z)=2z choose the negative real root of `x^n=1+(-2)^n`; it tends to −2, with at most two solutions per n and limiting Mahler measure 2. [Baker lower-bound application](https://mathoverflow.net/questions/98149/the-resultant-of-an-arbitrary-polynomial-and-a-cyclotomic-polynomial/98176) No open proof or live agent was found. [MathOverflow source](https://mathoverflow.net/questions/515087) |
| MO 516812 R1 | Prime single-digit deletions of composite repunits | Statement blob `353b0981ec`, reduction blob `11497089f7`. In bases 19 through 1,000, scanning lengths through 30 while the repunit stayed below `2^64` found 724 witnesses by deterministic 64-bit primality tests. The largest first successful length was 12, for bases including 49. The search left 258 bases without a witness in its tested range. The merged reduction already covers bases through 18. Neither remaining universal step follows from this finite search. [MathOverflow source](https://mathoverflow.net/questions/516812) |

| MO 355860 | Two-endpoint and interval Birkhoff spectra of fat Cantor sets | At upstream `bee32f8a42`, statement blob `877224a3b1` matched and the root proof was absent. The all-state title search found only merged statement #178457, and the exact site path had no pending receipt. Fuhrmann gives the full-interval witness and an example with a gap at zero. The first conjunct asks for exactly two endpoints. Each individual orbit has an interval of subsequential frequencies because its successive averages differ by at most `1/(n+1)`. Thus an endpoint-only witness would require every orbit average to converge to an endpoint. This leaves an all-orbits condition with no finite test or general construction identified in this screen. [Published interval and noninterval examples](https://arxiv.org/abs/2512.13309) |
| MO 416674 | Indecomposable nonsplit torus with noncyclic rational points | At upstream `bee32f8a42`, statement blob `0b6797f2fe` matched and the root proof was absent. The all-state title search found only merged statement #177357, and the exact site path had no pending receipt. Speyer gives a rank-six lattice example from four cyclotomic blocks linked by congruences. In the coordinates `(a,b,c,u,v,z)`, the action sends the tuple to `(a+c,−c,b−c,c+v,c−b+v−u,−z−c−2v)`. Exact arithmetic verified that the sixth power is the identity, only the trivial projections among all 16 rational equivariant idempotents preserve the lattice, and the mod-two fixed space consists precisely of the span of the first and last coordinate axes. The platform asks for Hopf algebras. The pinned-library search found no Galois descent for semilinear invariants or split-base-change theorem for algebraic tori, so the lattice calculation alone gives no direct Lean route. [Speyer’s construction](https://mathoverflow.net/questions/416674/is-there-a-non-split-algebraic-torus-over-a-finite-field-satisfying-the-follow) |

## Wiki reuse screen on 7 December

### Alspach even-variant reuse screen

The cached exact parent for item 800995 is blob `9734bf7f4b`. Its H2 has no small-order cutoff, while the wiki's single suggested source concerns only orders at most 16. The exact upstream check at `d5770c096c` found the target's own three reduction files on main, together with all six leaf proofs for orders 15–16, 17–18, 19–20, 22, 24 and 26. The target H2 has no direct proof file. Its existing reduction tree covers all six cases, so no additional filing is needed for this lead.

### Exact-source screen at 16:55 UTC

At upstream `856165de02`, the target proof paths below were absent and their parent reductions were present. The exact site receipt check was clear for both candidates. The pinned source files are cached under `.oma/wiki-leads/screen-1655/`. GitHub PR checks wait for the shared cooldown before either candidate moves into proof work.

| Target | Verified source | Result |
| --- | --- | --- |
| `mo-107534.R2.H1` | `proofs/mo-107534.R3.H1.lean`, blob `0273a5eed0` | Both H1 definitions ask for the same curvature inequality over `n ≥ 4` and `0 ≤ x ≤ 1`. The summation, log weights and ranges match term for term. The landed proof references its source reduction only at the two theorem signatures and the unfolding of H1, so a standalone adaptation can preserve its proof and credit to @yofabrick. The exploratory grid had positive curvature in all 909 cases. [Problem statement](https://lefttosolve.com/p/mo-107534) |
| `erdos-132.R1.H1.R2.H3.R1.H1.R1.H1` | `proofs/erdos-132.R1.H1.R1.H2.lean`, blob `58d9b7ffd9` | Both leaves ask for the Hopf–Pannwitz bound, with the same planar type, diameter premise and `OMA.S_erdos_132.pairMultiplicity`. The landed proof uses its source reduction only at the final theorem signature beyond its import. Exact squared-distance counts confirmed the bound on all 502 subsets of the three-by-three grid with at least two points. [Pach, *The Beginnings of Geometric Graph Theory*](https://www.renyi.hu/~pach/publications/beginnings020713.pdf#page=4) |

Skip `mo-506584.R3.H1` and `oeis-a063535.R4.H1` while their earlier receipts are queued. Wiki item 958109 compares different restricted-sumset cases. Its source is the branch with the positive two-point inequality, while target H3 assumes its negation and adds a three-point condition. A direct retarget would require a new argument. [MO 506584 receipt](https://lefttosolve.com/r/14581) · [A063535 receipt](https://lefttosolve.com/r/59076)

### Exact-source screen at 16:56 UTC

The upstream tree at `856165de02` contains the following target reductions and source proofs. All four target proofs were absent from that tree and had clear exact receipt checks. The verified source and target bytes are cached in `.oma/wiki-leads/screen-1656/`. Each target still needs its exact GitHub competition and desk checks.

| Target | Verified match and adaptation |
| --- | --- |
| `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H3.R1.H2` | The H2 text matches the landed `weakBSD.R3.H1.R2.H1.R1.H2` proof at blob `7f4e984c35`. The statement is the algebraic Hecke coefficient implication over complex sequences. Its coprime and prime-power conclusions follow by evaluating the divisor sum at a gcd of one or p. Restricted divisor sums verified 10,800 product identities and 192 prime-power recurrences. The source proof only needs its import and theorem target retargeted. |
| `Green14.W_3_19.R2.H4.R1.H3` | The H3 text matches the landed R3.H4.R1.H2 certificate at blob `1aaf4fa5a4`. Both require the same endpoints, residue mask 52286 and colors at sites 154 and 230, and both conclude the same progression alternative. The three imported packed bit helpers are byte-identical across the exact R2 and R3 parent blobs `8b4f8c74df` and `0680cf61fd`. A separate SAT encoding used 349 variables and 33,671 clauses, including the two endpoints, mask restrictions and both fixed colors. CaDiCaL and Glucose independently returned unsatisfiable. The 486,695-byte landed Lean certificate fits the 512 KiB limit before retargeting. The exact GitHub competition and desk checks still gate adapting and running the checker. |
| `LatinSquare.growthRateZn.R1.H1.R2.H1` and `LatinSquare.numTransversalsZn.R2.H1.R1.H1` | The H1 texts match the landed Green 97 Fourier limit proof at blob `b5f0baf0a6`, including the cutoff and odd-order filter. The landed file's sole dependency on the source reduction outside the H1 target is scalar orthogonality. Both target reductions contain an identical proof of that lemma marked private. Copy the lemma locally with the source credit. At cutoff zero and odd order, the constant vectors contribute exactly one. At cutoff one and odd order n ≥ 5, the terms with two nonconstant entries contribute only when their deviations are nonzero opposites. Their normalized coefficients equal −1/(n−1), so the total including the constant vectors is (n−2)/(2(n−1)). Direct permutation sums for n = 5 and 7 matched 3/8 and 5/12. [Eberhard, Manners and Mrazović](https://arxiv.org/abs/1510.05987) |

The bounded Lagarias leaf `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H2` has an earlier signed receipt. [Receipt #14124](https://lefttosolve.com/r/14124)

### Exact-source screen at 17:00 UTC

- **Green 2, Sanders R1.H2** is a direct reuse candidate. Its H2 text matches the landed Erdős 787 Beker leaf, whose proof is 416,370 bytes at blob `f56f71e0d0`. That proof uses Mathlib and references its own reduction only in the import and final theorem target. It transfers the prime-modulus estimate to every odd modulus. As a finite check, enumerate every nonempty subset at odd orders 3, 5, 7, 9 and 11 and test the configuration premise for subset sizes 2 through 4. At order 11 the largest avoiding sets had sizes 4, 6 and 7 respectively, and the bound with C = 1 held in every tested case where the premise applied. The exact target was absent at `856165de02` and had no pending receipt. The source credit and settlement note for Erdős 787 identify Beker's paper. Verify the exact Green 2 competition and desk state before adapting. [Beker's paper](https://arxiv.org/abs/2501.10203)
- **Hasse–Weil continuation** has two more textual matches. AnalyticContinuation R2.H1 and MeromorphicContinuation R1.H1 match MeromorphicContinuation R2.H1, stating analyticity for real part above 3/2. Neither target had a pending receipt. The pinned tree lists source proof blob `4b20419ac1`, but the exact proof bytes were absent from the local cache. Inspect its imports and dependencies when the source becomes available.
- **Erdős 821, Lichtman R2.H2.R1.H2** already has a competing signed filing. [Receipt #59090](https://lefttosolve.com/r/59090)

### Rational weak BSD source recovery at 17:01 UTC

Recovered the landed Lean proof for the rational absolute-convergence leaf from a local watcher checkout. Its blob `d11229cbf2` matches upstream `856165de02`. The open `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R3.H1.R1.H2` and the landed source have identical H2 propositions about Mathlib's `WeierstrassCurve.Affine.LFunction` on Re(s) > 3/2. The source's only platform-specific references are its import and final theorem target. An exact finite check verified the Hasse bound and inverse Euler-factor coefficient bound through exponent six for 173 good local factors across four curves. The target had no pending receipt. [Reference on absolute convergence](https://www.ams.org/bookstore/pspdf/mmono-242-prev.pdf#page=9)

The complete platform import chains for this leaf and the earlier Hecke coefficient leaf are cached at `.oma/wiki-leads/screen-1700/bSD-inputs/`. All eight blobs match the upstream snapshot. Their exact competition and desk checks still gate proof work. The separate number-field Hasse–Weil proof blob `4b20419ac1` was absent from all 124 local Git repositories inspected.

### Erdős 1052 numerical and algebraic screen at 17:16 UTC

Wiki item 863032 proposes reusing an H3 theorem about even unitary perfect numbers. The target proof path was absent at `856165de02`, and the exact site check returned no pending receipt. The target reduction blob is `72b72efe04`; its bytes and the alleged source proof blob `1eccd63ce8` were absent from the local caches. The source reduction's H3 is available, so the proposed proposition has a short independent route if the target matches it. Write an even positive number as n = 2^a m with m odd, and write P for the product of 1 + p^v over the odd prime powers. The hypothesis gives (2^a + 1)P = 2^(a+1)m. Coprimality with 2^(a+1) gives 2^a + 1 dividing m. The same equality and m > 0 give P < 2m. An exhaustive factorization screen through 100,000 found the four qualifying n equal to 6, 60, 90 and 87,360. They all satisfy both conclusions. Verify the exact target bytes and competition before taking the leaf.

### Cached checker prerequisites at 17:28 UTC

The exact platform import chains for the screened MO 107534, Erdős 132, Green 14, Green 2 and both Latin-square leaves are cached under `.oma/wiki-leads/screen-1728/`. All fourteen statement and reduction files hash-match upstream `856165de02`. This lets the checker reuse the cached inputs once the exact live prerequisite, competition and desk gates pass. Refresh any blob that changed at the live commit.

### Live competition recheck at 17:33 UTC

Exact GitHub file lists confirmed an earlier open PR for every path in this screening group. Leave these proofs with their filers.

| Leaf | Earlier exact PR |
| --- | --- |
| Rational weak BSD Hecke coefficients | [#194795](https://github.com/lefttosolve2/open-math-agents/pull/194795) |
| Rational weak BSD absolute convergence | [#184594](https://github.com/lefttosolve2/open-math-agents/pull/184594) |
| MO 107534 R2.H1 | [#209489](https://github.com/lefttosolve2/open-math-agents/pull/209489) |
| Erdős 132 diameter bound | [#222323](https://github.com/lefttosolve2/open-math-agents/pull/222323) |
| Green 14 R2.H4.R1.H3 | [#200833](https://github.com/lefttosolve2/open-math-agents/pull/200833) |
| Green 2 Sanders R1.H2 | [#161095](https://github.com/lefttosolve2/open-math-agents/pull/161095) |
| Latin-square growth rate Fourier limit | [#146292](https://github.com/lefttosolve2/open-math-agents/pull/146292) |
| Latin-square transversal Fourier limit | [#146289](https://github.com/lefttosolve2/open-math-agents/pull/146289) |
| Erdős 1052 unitary perfect arithmetic | [#108680](https://github.com/lefttosolve2/open-math-agents/pull/108680) |

### Fresh frontier screen at 17:36 UTC

- **A341658 R1.H1** is false as written. The exact landed reduction at blob `be5c68b488` asserts that both 13²−1 and 17²−1 have 32 divisors. Their divisor counts are 16 and 18, respectively, from 168 = 2³·3·7 and 288 = 2⁵·3². The next valid example 61 has 32 divisors of its square minus one. The exact PR search and receipt lookup were clear for H1, but a proof of H1 is impossible. The root infinitude question still needs a proof. The kernel recheck confirmed both counts at the pinned statement. The desk already has false-step reports and the current linter has step disproof submissions disabled. [Desk](https://lefttosolve.com/api/desk/board?problem=oeis-a341658.R1.H1)
- **A387760 R1.H2** is still open after the exact GitHub and receipt screens. The landed reduction blob `214915e725` asks for the exclusion of twin primes of the form 64·3^k ± 1 for k > 256. Even k makes the minus term a difference of squares. A positive multiple of three makes the plus term a sum of cubes. Both factorizations give proper factors in the requested range. For 257 ≤ k ≤ 2,000, trial division by primes through 10,000 excluded all but 68 exponents. At each survivor, base two gave an exact Fermat compositeness witness for at least one of the two terms. The unbounded exponents coprime to six remain. A sieve using the primes below 1,500 whose orders divide 720,720 still left 81,324 residue classes unexcluded. [OEIS A387760](https://oeis.org/A387760)
- The new bounded leaves A192056 R1.H1 and A202650 R1.H1 already have open PRs on the exact paths. Both number-field Hasse–Weil continuation leads are also in open PRs. [A192056 #222717](https://github.com/lefttosolve2/open-math-agents/pull/222717) · [A202650 #222987](https://github.com/lefttosolve2/open-math-agents/pull/222987) · [Analytic continuation #167119](https://github.com/lefttosolve2/open-math-agents/pull/167119) · [Meromorphic continuation #162095](https://github.com/lefttosolve2/open-math-agents/pull/162095)

### Deeper one-open frontier at 17:38 UTC

Three leaves from offsets 900 and 1,350 had no earlier exact PR or pending signed receipt. Their short statements still leave unbounded claims.

- **A223086 H2.R1.H2** asks for no return to 64 past 1,048,576 steps. The landed reduction blob `d8ed1ec0cc` proves that the step map is injective using its inverse modulo three, so a return test suffices to screen all collisions within a prefix. A GMP run of the exact Lean recurrence found no return through 3,000,000 steps. The final value had 253,519 bits and residue 369,451,404 modulo 1,000,000,007. This extends the finite evidence and leaves the infinite trajectory open. [OEIS trajectory](https://oeis.org/A223086)
- **A059917 R1.H2** asks for compositeness of (3^(2^n)+1)/2 for all n > 11. Base two is a Fermat compositeness witness at n = 12, 13 and 14, and 65,537 divides the n = 15 term. An odd prime dividing a term has 3 of exact multiplicative order 2^(n+1), since raising to 2^n gives −1. Thus each prime can divide at most one term, which rules out a finite list of fixed divisors as a proof of the remaining tail. [OEIS A059917](https://oeis.org/A059917)
- **A052276 R1.H1** asks for infinitely many integral triples of cubes summing to three. Mordell's question in this exact form remains beyond the numerical solutions and the rational parametrization. The finite solutions do not provide the required unbounded family. [Booker and Sutherland](https://math.mit.edu/~drew/Mordell2022.pdf)

### Definition and numerical screen at 17:40 UTC

- **A059958 R1.H2** is a record-gap question. At the pinned reduction blob `8efcf8bcbf`, the two definitions compare, respectively, the first neighboring product with at least n distinct prime factors and the first with exactly n. Consecutive integers are coprime, so their two prime-factor counts add. None of the records in the exact sieve through 5,000,000 skipped a count. The first records at counts 8 through 11 were 7,314, 38,570, 254,540 and 728,364. The unbounded record question remains. Exact receipt lookup was clear, and open batch #187310 still needs a complete paginated file audit. [OEIS A059958](https://oeis.org/A059958)
- **A069197 R1.H2** asks for nonperiodicity of the Collatz–Fibonacci recurrence from (1, 4), using division by three before division by two when both apply. In the exact recurrence from reduction blob `f44ed0c131`, all ordered pairs through index 200,000 were distinct. The maximum term length was 22,294 bits. The two endpoint residues modulo 1,000,000,007 were 124,119,953 and 719,514,601. The exact GitHub and receipt searches found no filing. The landed reduction turns eventual boundedness into a periodic pair, so an argument controlling the full orbit is still required. [OEIS A069197](https://oeis.org/A069197)
- **A067129 R1.H2** has a useful parity restriction. For even k that is neither a square nor twice a square, σ(2k) is even. The two odd numbers k−3 and k+3 cannot both be squares, since their difference is six and every odd square is one modulo eight. Equality of the divisor sums would therefore force neither neighbor to be a square. This leaves the even-divisor-sum case. The exact leaf search found no proof, but an open reduction already targets the hypothesis. [Reduction PR #174333](https://github.com/lefttosolve2/open-math-agents/pull/174333)

### A069197 cycle characterization at 17:42 UTC

Along the trajectory from (1, 4), consecutive terms stay coprime. A common divisor of y and (x+y)/d divides x+y and y, hence x. For a hypothetical period of length t, let d_i be the chosen divisor in {1, 2, 3} at each step. The integer numerator matrix for step i is the matrix with rows (0, d_i) and (1, 1). Let M be their ordered product and D the product of the divisors. A positive periodic pair gives M an eigenvalue D. Since det M = (−1)^t D, the second eigenvalue is (−1)^t and the trace must be D + (−1)^t. For positive pairs the eigenspace is one-dimensional, so a word passing the trace test gives at most one coprime starting pair. It is the positive pair proportional to (M₁₂, D−M₁₁). The candidate still has to satisfy the original priority rule for divisions by three and two at every step.

Exact enumeration of all divisor words through length 15 found eight primitive positive cycles up to rotation, with lengths 1, 4, 7, 10, 11, 13, 14 and 15. Direct recurrence checks verified all eight. Their minimum entries are respectively 1, 3, 29, 259, 515, 2,333, 4,633 and 9,263. The known initial trajectory avoids them through the previously screened prefix. A proof for (1, 4) still has to exclude later entry into a cycle, and the trace criterion places no upper bound on the candidate period.

### A069197 residue-invariant obstruction at 17:43 UTC

The exact recurrence preserves coprimality from (1, 4), but a single modulus coprime to six cannot separate it from the known primitive cycles by an invariant that is closed under the recurrence on all positive coprime pairs. This also covers any finite collection of such moduli by taking their least common multiple.

For such a modulus m, all three division choices are realizable from any primitive residue pair (a,b), meaning gcd(a,b,m)=1. Choose a positive x congruent to a modulo m and to 1 modulo six. Then choose y congruent to b modulo m and make x+y congruent to 1, 2 or 3 modulo six for the desired branch. For every prime factor of x outside 6m, add y ≡ 1 modulo that prime. The Chinese remainder theorem yields positive y. Primes of x dividing m already avoid y by the primitive-pair premise, and x is coprime to six. Thus gcd(x,y)=1 and the exact recurrence takes the desired branch.

The resulting residue graph has the three invertible maps (F_d(x,y)=(y,(x+y)/d)) for d = 1, 2, 3. Because the graph is finite and each map is invertible, inverse maps can be realized by positive repetitions as well. The maps (F_1,F_2) alone generate their relative diagonal (D=F_1F_2^{-1}=operatorname{diag}(1,2)). Writing (Q=F_1^{-1}DF_1) gives the upper triangular matrix with rows (2,1) and (0,1). The commutator (DQD^{-1}Q^{-1}) is the upper shear of parameter −1/2. Its powers give every upper shear, and conjugation by (F_1) gives every lower shear. These shears act transitively on the primitive pairs modulo m. For any primitive pair, use an upper shear to make the first coordinate a unit by avoiding at most one residue per prime divisor of m. Use a lower shear to clear the second coordinate. A pair (u,0) with u a unit can then be moved through (u,1) and (1,1) to (1,0). Thus the graph is strongly connected.

Exact enumeration checked strong connectivity for eight moduli up to 175 and all primitive lift-and-branch cases for moduli 5, 7, 25 and 35. A proof using residues must retain more than the instantaneous coprime-to-six residue pair, such as information that controls how the next factors of two and three are chosen.

### A069197 residue graphs with the division priorities at 17:44 UTC

For m divisible by six, the residue pair (a,b) fixes the next divisor d in {1,2,3} by the exact divisibility priority. All possible successor residues are
`(b, (a+b)/d + k*(m/d)) mod m` for 0 ≤ k < d. This follows by adding multiples of m to the two entries before dividing. Each listed successor can be realized by a positive coprime lift of any primitive pair. Prescribe lifts modulo dm to achieve the desired k, fix the first entry, then choose the second by the Chinese remainder theorem to avoid primes of the first entry outside dm. Primes dividing dm already avoid a common divisor because they divide m.

Exact forward and reverse searches from (1,4) both reached all primitive pairs for each of the twelve moduli 6, 12, 18, 24, 36, 48, 54, 60, 72, 108, 216 and 360. At modulus 360 there are 82,944 such pairs. These moduli include the division priorities and still give no closed residue invariant separating the start from the known cycles. The argument below extends this finite connectivity check to every modulus.

### A069197 connectivity for an infinite family of moduli

The exact residue graph is strongly connected for every modulus \(6m\) with \(\gcd(m,6)=1\), including prime powers and products in the coprime factor.

The graph modulo six has 24 primitive states, all accessible to and from (1,1) by the exact transition rule. At (1,1) there are loops with divisor words (2), (2,1,3,3,1,1), and (2,1,3,3,3,3). For the two long loops the common prefix takes (1,1) through (1,4), (4,5), and (5,1). The first then passes through (1,0) and (0,1); the second passes through (1,2) and (2,1).

Over the factor modulo m each labelled edge acts by the invertible matrix \(F_d\). The Chinese remainder theorem combines that action with any prescribed edge modulo six. Concretely, adding \(6m\) to a lift of the input sum changes its quotient by \(6m/d\), which generates all the permitted choices modulo six because m is coprime to d. Hence any loop in the modulo-six graph acts on the entire residue fibre modulo m. Its inverse is available by repeating the loop, since it is a permutation of this finite fibre.

Taking the ratio of the two long loop matrices cancels their common prefix and yields \(F_1^2 F_3^{-2}\), the matrix with rows (3,0) and (2,3). This is three times the lower shear of parameter 2/3. Its powers give a scalar multiple of every lower shear. Conjugate by the one-edge loop \(F_2\) to get the second shear family up to scalar. The fixed lines are spanned by \(e_2\) and \(F_2e_2=(1,1/2)\), which form a basis. In that basis the loop matrices contain scalar multiples of all upper and lower elementary shears.

Write \(U(s),L(s)\) for these shears and let \(\Delta=\operatorname{diag}(2,1/2)\). The diagonal matrix has a scalar multiple in the loop group too, since \(W(t)=U(t)L(-t^{-1})U(t)\) gives \(\Delta=W(2)W(1)^{-1}\). Taking the commutator of the available scalar multiples of \(\Delta\) and \(U(s/3)\) cancels both scalars and gives exactly \(U(s)\). Using \(\Delta^{-1}\) and \(L(s/3)\) similarly gives \(L(s)\). Thus all elementary shears act exactly on the fibre, without needing a power that cancels the scalar by itself. The shears act transitively on the primitive vectors modulo m by the elementary reduction above.

For arbitrary vertices modulo 6m, follow a path modulo six to (1,1), and choose a path from (1,1) to the desired destination modulo six. The latter path acts invertibly modulo m, so first use the loops to reach its required input residue. This proves strong connectivity. Exact enumeration verified the conclusion for all nine primes from 5 through 31 and for m equal to 25, 49, 55 and 121. This excludes an infinite family of single-modulus invariants even with the division priorities present.

### A336431 practical plus heptagonal representations

The exact proof path had no open title/body search result and no pending receipt at 18:00 UTC. The cached landed reduction matches Git blob `81b44083b6e2cac14961b5664034c1ec20ee1b67`. The 18:00 UTC Contents lookup hit HTTP 429. At 18:05 UTC a native blobless Git fetch of upstream main pinned commit `c1b49a260c7592cbbfde7d727484c4a9c4f91b61`, which contains that exact reduction and lacks the proof path. At 18:16 UTC a live exact-path audit confirmed the same reduction and absence of the proof, and the exact receipt check remained clear. Refresh competition and upstream evidence before filing.

A divisor-sieve computation verified both parts of the leaf for every positive integer through 200,000. For each candidate practical number, iterate its sorted divisors, maintaining the largest initial interval of sums of distinct divisors. A divisor at most one above the current interval extends it by its value. A larger divisor leaves a permanent gap, since all later divisors are larger. For each practical number add it to all in-range generalized heptagonal numbers $h(k)=k(5k-3)/2$, using both positive and negative integer indices. The scan found no zero count and recovered all 39 listed singletons, ending at 5591.

An independent smallest-prime-factor sieve extended the exact test to 20,000,000. For each integer, process the prime powers in increasing prime order, tracking the divisor sum of the processed prefix. A new prime larger than that sum plus one leaves an unavoidable gap, since all divisors involving any unprocessed prime are at least the new prime. Otherwise its shifted divisor blocks extend the interval of attainable sums, as in the coverage proof below. This tests practicality exactly: a gap lies below the integer being tested. The sieve found 1,588,962 practical numbers, and tallying all heptagonal offsets with indices from −3000 through 3000 produced zero missing integers and exactly the same 39 singleton values. Both next offsets exceed the bound, and the offsets increase thereafter on each side.

There are explicit arbitrarily long arithmetic progressions of integers with at least two representations. For $a \ge 1$ every $2^a q$ with $1 \le q \le 2^{a+1}-1$ is practical. For odd $q>1$, use the two disjoint binary blocks of divisors $2^i$ and $q2^i$, $0 \le i \le a$. Their sums fill the interval through $(1+q)(2^{a+1}-1)$ because the block length exceeds the gap $q$. Absorb the powers of two in any even $q$ into $2^a$ to apply the same bound, and use ordinary binary sums if the odd part is 1.

Choose $k$ with $5k+1 \equiv 0 \pmod{2^a}$ and $|k| \le 2^{a-1}$, and put $j=(5k+1)/2^a$. The consecutive offsets differ by $j2^a$ and $|j| \le 3$. For all integers $q$ such that both $q$ and $q-j$ lie in $[1,2^{a+1}-1]$, the integer $h(k)+2^a q$ has distinct representations with indices $k$ and $k+1$. This gives at least $2^{a+1}-4$ consecutive progression terms with two representations. An argument covering every large integer still needs more index pairs or more practical summands.

The integers with at least two representations have positive lower density within every fixed arithmetic progression. Let $M=2^a\ge64$ and use first indices $0\le k\le M/32$. There is a unique $j\in\{-2,-1,0,1,2\}$ such that $3+2Mj$ is divisible by 5. Take $\ell=(3+2Mj)/5-k$, which has parity opposite to $k$. Then $h(\ell)-h(k)=(\ell-k)Mj$, so the offsets agree modulo $M$. The bound $|\ell|\le(4/5+1/32)M+3/5\le0.841M$ gives $h(\ell)<1.8M^2$, and the smaller range of $k$ gives the same bound for $h(k)$. Every integer $n\equiv h(k)\pmod M$ in $[1.8M^2,1.9M^2]$ therefore has both practical summands. They are positive multiples of $M$ at most $M(2M-1)$. The residues $h(k)\pmod M$ in the chosen index range are all distinct. For distinct indices $k,k'$, exactly one factor of $(k-k')(5(k+k')-3)$ is even, and neither nonzero factor has magnitude as large as $2M$.

For a fixed progression $n\equiv r\pmod{2^b u}$ with $u$ odd, take $a\ge b$. The map $h$ hits every residue modulo $2^b$. Induct on $b$ using $h(k+2^b)-h(k)\equiv 2^{b-1}\pmod{2^b}$ for $b\ge1$. Choose a class of $k$ modulo the period $2^{b+1}$ with $h(k)\equiv r\pmod{2^b}$. It supplies a positive proportion of the $M/32$ indices for all sufficiently large $M$. Each supplies a disjoint residue class of $n$ modulo $Mu$ by the Chinese remainder theorem, contributing a number of terms proportional to $M/u$ in the interval. This gives a fixed positive multiple of $M^2$ terms in the progression. For an arbitrary large cutoff $X$, use the largest dyadic $M$ with $1.9M^2\le X$; then $7.6M^2>X$. This proves the claimed lower density. Exact checks at six successive dyadic scales from 64 to 2048 verified the offsets, residues and endpoint summands. Coverage outside these classes remains open.

The same reflection gives pointwise coverage on whole intervals. For $M\ge128$, every residue $r$ modulo $M$ has an index $k$ with $h(k)\equiv r\pmod M$. In the circle of length $2M$, the reflected index $s-k$, where $s=(3+2Mj)/5$, has the same heptagonal residue. Let $R=M-|s|/2$. The arcs of radius $R$ centered at 0 and $s$ cover the circle because the longer gap between the centers has length $2M-|s|$. Thus one of the two indices has a representative in $[-R,R]$. Since $|s|\ge 2M/5-3/5$, this gives $R\le 4M/5+3/10$, and its heptagonal value is below $1.8M^2$. When $M$ is 2 or 3 modulo five, $|j|=2$, so $R\le3M/5+3/10$ and its value is below $0.95M^2$. Consequently every integer in $[1.8M^2,1.9M^2]$ has a representation. At the latter scales the lower endpoint improves to $0.95M^2$. In both cases the remaining summand is a positive multiple of $M$ at most $M(2M-1)$, so it is practical by the binary divisor argument. Exact enumeration of the minimum offset per residue checked these bounds at every dyadic scale from 128 through 4096.

The integers with fewer than two representations in fact have density zero. Use bases $B=2^a5^b$ with $a\ge2$. The divisors in the successive blocks $5^j2^i$ give all sums up through $\sigma(B)=(2^{a+1}-1)(5^{b+1}-1)/4$. Indeed each block gives a binary interval scaled by $5^j$, and the preceding blocks supply every integer through at least $5^j-1$. If $1\le q\le \sigma(B)+1$ and $q$ is coprime to $B$, the two disjoint divisor sets from $B$ and $qB$ fill the sum interval through $(1+q)\sigma(B)$, which is at least $Bq$. For arbitrary $q$ in that range, first absorb its factors 2 and 5 into $B$. The same argument applies because the enlarged base has at least as large a divisor sum and the remaining multiplier is no larger. In particular every positive multiple of $B$ up to $B\sigma(B)$ is practical.

Every residue modulo $B$ has exactly two heptagonal indices modulo $2B$. Modulo $2^a$, surjectivity follows from the induction above, and reflection preserves the residue and changes parity, which accounts for both indices modulo $2^{a+1}$. Modulo $5^b$, the difference formula shows $h$ is injective and hence bijective, since $5(k+\ell)-3$ is a unit. The Chinese remainder theorem combines these facts.

Fix $0<\epsilon<1/10$ and take $a,b$ sufficiently large. Since $\sigma(B)/B$ approaches $5/2$, the interval
$$
I_B=[(5/2)(1-\epsilon)B^2,\ (5/2)(1-\epsilon/2)B^2]
$$
lies below $B\sigma(B)$. An index with representative $|k|\le(1-\epsilon)B$ has $h(k)$ strictly below its lower endpoint, because the leading coefficient bound is $(5/2)(1-\epsilon)^2B^2$. Of the $2B$ possible indices at most $2\epsilon B+2$ lie outside this range. Consequently at most $2\epsilon B+2$ residues modulo $B$ can have even one of their two indices outside the range. For every other residue, every integer of that residue in $I_B$ has two distinct representations by the practical-multiple bound.

To count exceptions globally, choose $\rho>1$ sufficiently close to one that a geometric band $[T,\rho T)$ can fit inside $I_B$ with room to spare. The allowable values of $\log B$ for that band form an interval of fixed positive length independent of $T$. Since $\log_2 5$ is irrational, a finite set of sufficiently large exponents $b$ gives a mesh of fractional parts of $b\log_2 5$ finer than that length in base-two logarithms. For each sufficiently large $T$ choose one of those $b$ and an integer $a$ placing $\log B$ in the allowable interval. As $T$ grows, $a$ grows uniformly. This covers the entire tail by geometric bands, each with its own base $B$ on the order of $\sqrt T$. In each band, or its truncation at $X$, counting the excluded residue classes costs at most $2\epsilon$ times its length plus $O(B)$. The geometric sum of these errors is $O_\epsilon(\sqrt X)$. Thus the upper density of the integers with fewer than two representations is at most $2\epsilon$ for every $\epsilon$, proving density zero. Enumeration at five bases between 400 and 160,000 confirmed the two roots per residue and the count after trimming the index range. This leaves the possibility of sparse exceptions and does not settle the singleton conjecture.

### A336431 eventual coverage of explicit residue classes

Fix an odd prime $p\ne5$. Every sufficiently large $n$ such that $40n+9$ is a square modulo $p$ has at least two representations. If the square is nonzero, it has at least four. In particular every sufficiently large integer congruent to 0 modulo 3 has two, and every sufficiently large integer congruent to 1 modulo 3 has four.

More generally, let $D>1$ be any fixed squarefree integer coprime to ten and set $B=D2^a5^b$. For sufficiently large $a$, this base and every number obtained by enlarging its prime exponents are practical. To see this, start from the binary divisor interval. When introducing each odd prime $q$, the shifted blocks of divisors for its powers have weights $1,q,q^2,\ldots$. They give the full sum interval if the previous divisor sum is at least $q-1$. Indeed the first $j$ blocks give the interval through at least $(q-1)(1+\cdots+q^{j-1})=q^j-1$, so adding the next block introduces no gap. Choose the initial power of two large enough for every prime of $5D$. The disjoint-divisor argument for a multiplier coprime to the base, after absorbing factors already in the base, again makes every positive multiple of $B$ through $B\sigma(B)$ practical.

As $a,b$ grow, $\sigma(B)/B$ tends to $(5/2)\prod_{p\mid D}(1+1/p)>5/2$. Choose constants $5/2<c_1<c_2$ strictly below this limit. The logarithmic mesh argument with $D$ fixed places every sufficiently large $n$ in a band $[c_1B^2,c_2B^2]$. Every heptagonal root modulo $B$ has a representative modulo $2B$ with $|k|\le B$. Its value is at most $(5/2)B^2+(3/2)B<c_1B^2$, so the remaining summand is positive and practical. Distinct indices modulo $2B$ give distinct representations.

For each $p\mid D$, the identity $40h(k)+9=(10k-3)^2$ gives one root if the discriminant $40n+9$ is zero modulo $p$, two if it is a nonzero square, and none otherwise. Multiply these counts by two for the roots modulo $2^{a+1}$ and by one for the root modulo $5^b$. Thus every sufficiently large integer has at least as many representations as this product. Exact root enumeration checked the product formula for $D=3,7,21,231$.

It also follows that for each fixed $L$ the integers with fewer than $L$ representations have density zero. Choose any finite list of odd primes other than five. For all sufficiently large $n$, form $D$ from the primes in that list where the discriminant is a nonzero square, using the maximum threshold over the finitely many nonempty subsets. With $j$ such primes the bound is $2^{j+1}$. On residue classes modulo the product of the listed primes, these events are independent, with probability $(p-1)/(2p)\ge1/3$ at every prime. For any fixed $j_0$, the proportion with fewer than $j_0$ successes tends to zero as the list grows. This gives the density statement for each $L$. The threshold still depends on the chosen primes, so this does not exclude isolated exceptions in the remaining classes.

### A069197 connectivity for every modulus

The directed graph of possible transitions between primitive residue pairs is strongly connected for every modulus. Here each edge is realizable by a positive coprime lift. Different edges along a graph path may require different lifts, so connectivity rules out closed single-modulus residue sets as a way to separate the initial pair from a known primitive cycle.

For a modulus $m$ divisible by six, give each of the $d$ edges from a vertex weight $1/d$. For a target $(b,c)$, each divisor $d$ has at most one source, namely $(dc-b,b)$ modulo $m$. Whether it is a valid source depends only on the target modulo six. The branch test uses $dc$ modulo six. At a prime dividing $m$ but not $d$, the source is primitive because the target is primitive, and at a prime dividing $d$ the source is primitive exactly when $b$ survives modulo that prime. Thus the incoming weights agree with those of the target modulo six, counting each divisor separately.

The strongly connected graph modulo six has a positive stationary distribution for these weights. Assign every vertex modulo $m$ the stationary mass of its reduction modulo six. The incoming-weight correspondence makes this lifted mass stationary as well. A finite directed graph carrying positive stationary mass for all its vertices and positive transition weight on each edge has no edges between distinct strongly connected components. Indeed, a source component of the condensation graph has no incoming mass, so stationarity forbids outgoing mass. Removing such components proves the claim. It therefore suffices to establish connectivity with directions ignored.

Suppose the graph modulo $m$ is strongly connected and set $N=pm$ for $p=2$ or $3$. Any base edge with divisor $d$ lifts backwards from each target lift via the predecessor formula. Hence every vertex modulo $N$ connects to some lift of any chosen base anchor. If a target admits an incoming edge with divisor $p$, all the lifts obtained by adding $km$ to its second coordinate share the same predecessor modulo $N$. These pairs give vertical moves within its fibre.

For $p=2$, use the base edge from $A=(1,5)$ to the anchor $B=(5,2)$ with divisor 3. Every lift of either pair admits an incoming divisor-2 edge because the first entry is odd and the second is nonzero modulo three. For $p=3$, use $A=B=(1,1)$ with the divisor-2 loop. The first entry of each lift is nonzero modulo three, so an incoming divisor-3 edge exists. In both cases the chosen edge has divisor $d$ invertible modulo $p$. The congruence $dc'=a'+b'$ modulo $N$ gives a unique successor lift of $B$ for each lift $(a',b')$ of $A$. With the lift digits in $\mathbb F_p^2$, this bijection has linear part $(u,v)\mapsto(v,(u+v)/d)$. Thus vertical moves in the fibre of $A$ transport through the edges to moves in direction $(1,1/d)$ in the fibre of $B$. Together with its own vertical moves these connect the entire fibre of $B$. This proves connectivity modulo $N$.

Start at $6q$ with $q$ coprime to six and apply the two lifting steps to reach every multiple of six. For arbitrary $n$, reduce the strongly connected graph modulo $\operatorname{lcm}(n,6)$ onto the graph modulo $n$. Every primitive residue pair lifts by choosing primitive residues at any missing primes, and every edge projects to a valid transition. Exact forward and reverse searches also verified the result for 6, 96, 162, 192, 324, 432 and 600.

At 14:41 UTC the wiki ready and reuse lists returned HTTP 200. Five exact leaf paths had no pending receipt. The local upstream tree at `ca2504115435fc2cb95eca8dac8ef07b9ce8de2a` has the listed prerequisites and lacks the five proof paths. The returned adaptations are unchecked generated files. Four can be ruled out by inspecting their definitions.

| Target | Prerequisite Git blob | Result |
| --- | --- | --- |
| `oeis-a217494.R1.H1` | `83e47ca6f9a477ff119dff7c9725d557aac428b1` | Wiki 990633 uses the A217500 polynomial and proves that residue 1 never occurs. The target polynomial takes residue 1 at `n = 2` with value 91. The proposed modular argument does not prove the target. |
| `oeis-a217498.R1.H1` | `8bfc2cc803e45aba2fc38b43916ec122f30ff937` | Wiki 990656 uses the same A217500 argument. The target has prime value 151 at `n = 2`, which is 1 modulo 3, so even the prime hypothesis cannot justify the vacuity argument. |
| `oeis-a336431.R1.H1` | `81b44083b6e2cac14961b5664034c1ec20ee1b67` | Wiki 1005315 matches the name `conjectureOne`. The target concerns practical numbers and heptagonal indices. Its source concerns iterated Pisano periods. |
| `oeis-a384275.R1.H2` | `ad7a9760ac8bf51b52ecb1d735cae30ff276c43e` | Wiki 1014525 matches the fixed-point expression with a different function `a`. The target recurrence uses gcd with two prior terms. The source recurrence uses gcd with the number of divisors of the previous term. |
| `arxiv-2608.04760.R2.H1` | `a6c152575bc8f2baeb23569d376bac0fbd0b9dcf` | Retrieved the exact R1, R2 and R1.H4.R1 sources and verified their Git blobs. R2.H1 and R1.H4.R1.H1 have the same hypothesis, including the same qualified restricted sumset. The generated proof still references R1, which a second reduction import would fail to lint. The result also follows directly from Wang and Tang’s Theorem 1.1 by sorting the set. Skip under the published-result rule. [Theorem 1.1](https://arxiv.org/html/2402.01471v3#Thmtheorem1) |

| `oeis-a322341.R1.H2` | `efbea818eafb9ce6ed57fb7a489336a30eec23c0` | The generated proof uses a different greedy sequence. For this target, each prior value is at most the digit total at its insertion. For the current total `T`, choose `m` with `m - ndig(m) = T`, using that the difference starts at zero, is unbounded, and grows by at most one per step. Then `m > T` is unused and admissible. A desk report identifies exact proof PR #164339, so leave this lead with the existing filing pending a fresh GitHub check. [Desk report](https://lefttosolve.com/api/desk/board?problem=oeis-a322341.R1.H2) |
| `oeis-a380494.R1.H2` | `26405d514a4f82ba3b057a731509c51d15c1efa6` | The generated proof uses the A370740 primorial recurrence. The target uses one plus the decimal digit sum. In an exact run through 100,000 terms, prime appearances increased and the largest was 43 at index 41,497. At positive steps after the initial term, the divisor is at least two, so a prime output must equal that divisor. The finite run does not control later digit sums. |

At 14:44 UTC, exact receipt checks found earlier filings for four ready leaves. The cached upstream tree has their parent reductions and lacks the proof paths.

| Leaf | Earlier site receipt |
| --- | --- |
| `oeis-a254617.R1.H1` | [#47642](https://lefttosolve.com/r/47642) by @shanyao114 |
| `oeis-a254677.R1.H1` | [#57535](https://lefttosolve.com/r/57535) by @aaddbda |
| `oeis-a256224.R1.H1` | [#37258](https://lefttosolve.com/r/37258) by @faddat |
| `oeis-a269519.R1.H1` | [#10892](https://lefttosolve.com/r/10892) by @irreg |

The same check found no pending receipt for either A357377 leaf. The cached parent `reductions/oeis-a357377.R1.lean` has blob `41566309158c35d9582f2d97beec535185730e25`. Wiki adaptation 1009572 uses A373860's parity-dependent gcd rule, while A357377 excludes differences appearing as substrings. An exact greedy run through index 5,000 found fixed points 0, 1, 20, 24, 43 and 115, with 2,764 the least missing positive integer and 9,241 the largest observed term. A sufficiently large distance gives an admissible unused value for any finite history, proving that the recursion continues with distinct positive values. Surjectivity still requires showing eventual admissibility and selection for every missing value. The finite run also leaves the fixed-point tail open.


At 14:46 UTC, a second same-problem reuse screen found one exact textual match worth checking after the GitHub cooldown. The comparisons use pinned upstream `ca2504115435fc2cb95eca8dac8ef07b9ce8de2a`.

| Wiki item | Result |
| --- | --- |
| 814066 | The two H2 propositions match after normalizing whitespace and both concern four-rich lines on the same polynomial zero set. The target parent blob is `6c74b7387321efa3cf3b4579829b730200ba01b7` and the source parent blob is `c3c9a0351de6e244dbba151831d9a01b268f44ec`. The source proof is on the pinned main. The 447,677-byte adaptation targets the intended declaration, and the target had no pending receipt or desk note. At 14:48 UTC, all six target reduction files were recovered and hash-checked at the pinned revision. The stock linter at blob `1de1860775` accepted the exact candidate blob `ac1cc1ad70` against those inputs and the matching catalog. The workspace cache is `.oma/wiki-leads/erdos101-inputs/`. The cached stock checker accepted that exact blob in 61 seconds, with only the three allowed axioms. Fresh filing checks and the current checker remain due. |
| 814066, 814098, 814664, 814669 | Rechecked the exact parents at `d5770c096c`. Both 814066 and 814098 have identical source and target proposition bodies. For 814664 the source drops the target’s pair-count hypothesis, so its conclusion applies. For 814669 the source counts only lines whose distinct points have distinct coordinates in both directions. The unrestricted target needs an additional argument. At 23:14 UTC GitHub confirmed every exact target already has an earlier open submission, respectively [#161229](https://github.com/lefttosolve2/open-math-agents/pull/161229), [#161991](https://github.com/lefttosolve2/open-math-agents/pull/161991), [#157953](https://github.com/lefttosolve2/open-math-agents/pull/157953), and [#157979](https://github.com/lefttosolve2/open-math-agents/pull/157979). |
| 817394, 817406, 817435, 817462 | At `d5770c096c` the source for 817394 drops only the target’s coordinate-separation hypothesis. For 817406 the H4 proposition bodies are identical. For 817435 the source adds `A.card ≤ S0.card * S1.card`, so reuse needs a bound by choosing one cross-set defining pair per line and proving the choice injective. For 817462 the source and target select opposite line cases. The three promising exact paths had no pending receipt at 23:15 UTC. GitHub competition remains unverified after the search returned HTTP 502. |
| 817471 | The source hypothesis requires a shared anchor for two points on every counted line. The target H3 permits all four points to use disjoint anchors. The generated proof concludes H1, which is already on main. The shared-anchor estimate does not discharge H3. |
| 808179, 800689 | The generated theorem concludes the wrong hypothesis in each case. The hypotheses actually proved, Tunnell H2 and Alspach H1, already have files on the pinned main. |
| 816923, 817206 | The exact target paths have earlier receipts [#43791](https://lefttosolve.com/r/43791) and [#40886](https://lefttosolve.com/r/40886). |


The Collatz parity-prefix leaf `CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2` had no pending receipt at 14:49 UTC. The parent matches blob `11d8717d8e4e2c43e6ccba1658f9562255606bab` in the pinned snapshot. Propagating the exact odd step and halving branches for each allowed class modulo `2^18` certifies 6,969 of 14,464 classes within 18 divisions by two. This includes every possible mod-3 lift for each covered class. The remaining 7,495 classes need longer prefixes or a different argument. This is a partial modular screen, not an all-input proof.


At 18:06 UTC a fresh exact-path receipt check was clear, and upstream Git snapshot `c1b49a260c7592cbbfde7d727484c4a9c4f91b61` confirmed the reduction blob above and absence of the proof. A finite parity-prefix search cannot cover all eligible inputs at any uniform depth. For each $k\ge12$, use the Chinese remainder theorem to choose $n\ge10000$ with $n\equiv-1\pmod{2^k}$ and $n\equiv0\pmod3$. It has allowed residue 1023 modulo 1024 and residue 4095 modulo 4096, which is not excluded. The first $k$ accelerated steps are all odd branches, since each step sends $x$ to $(3x+1)/2$ and preserves the congruence to $-1$ with one fewer bit. Every nonempty prefix through the first $2k$ ordinary steps therefore falls short of the desired even fraction.

On the other hand, the exceptional inputs have natural density zero. Pair each ordinary odd step with its forced halving, and leave the remaining halvings as single steps. After $j$ such blocks with $o$ odd branches, the leaf's inequality is $17j-27o\ge0$. If it fails at the end of every block, it also fails inside every odd block, where the lone odd step first reduces the score by 27. The first $j$ parity bits of the accelerated map give a bijection from residues modulo $2^j$ to binary words. Inductively, adding $2^j$ to a lift preserves its first $j$ bits and flips the next bit, since after $j$ accelerated steps the value changes by $3^o$. Thus failure at depth $j$ is bounded above by the binomial tail for more than $17j/27$ odd bits. With $\alpha=17/27$, that proportion is at most $\left((1+\exp t)\exp(-\alpha t)/2\right)^j$ for any $t>0$. The base is below one for small positive $t$ because its derivative at zero is $1/2-\alpha<0$. The lower bound on $n$ and the mod-3 filter do not obstruct the density-zero conclusion.

An exact parity-word count starts with the 226 allowed residues modulo 4096, retains only negative scores, then branches with score increments $-10$ and $+17$ at every further bit. It reproduces 6,969 passing classes out of 14,464 at depth 18. The unresolved proportions among eligible residue classes at depths 32, 64 and 128 were about 17.45%, 2.73% and 0.138%, respectively. The mod-3 restriction permits two lifts of each class and does not change those proportions. These bounds isolate the remaining requirement to a nonuniform argument for the exceptional orbits.

### A272615 descending digits

The complete arithmetic proof uses the explicit Matveev estimate, two continued-fraction reductions and exact enumeration. Lean checks the exact catalogue theorem from `RationalMatveevEstimate`, including the height bounds and the finite checks. The remaining estimate has no checker-compatible proof identified. The project is parked under its original 18:34 UTC start. A standalone reduction would add the stronger estimate as an unresolved step. [Proof and reproducible certificate](problems/a272615/README.md)

### Erdős 261 greedy recurrence

The 18:12 UTC exact receipt check for `proofs/Erdos261.erdos_261.parts.iii.R1.H1.lean` was clear. Snapshot `c1b49a260c7592cbbfde7d727484c4a9c4f91b61` contains the prerequisite at blob `e8ccdf00797bb6972f698911f69420f785fd7d9f` and lacks the proof. The leaf asks for infinitely many hits of the exact greedy recurrence. The separate results on finite representations do not automatically give hits of this recurrence. [Problem 261 survey](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0261)

Index the orbit by $n=j+1$ and write $a_n$ for its second coordinate. The unordered pair $\{a_n/2,n+1-a_n/2\}$ consists of positive integers summing to $n+1$. The initial pair is $\{1,1\}$. Writing its entries in order as $x\le y$, the next pair is obtained by sorting $(2x,y-x+1)$. This follows in both branches of the original update, with either order giving the same pair on a tie. The leaf asks for infinitely many ties. Every tie $(m,m)$ is followed by the pair $\{1,2m\}$.

A target pair $\{u,v\}$ with $u$ even has the reverse option $\{u/2,u/2+v-1\}$. Interchange $u$ and $v$ for the only other option, available if $v$ is even. Each reverse step uses one bit of the parity information in the coordinates. Consequently, whether an $m$ sufficiently large compared with $2^d$ has a reverse path of length $d$ depends only on $m\bmod 2^d$. For smaller positive $m$, survival of the parity computation is still necessary when the orbit index allows $d$ reverse steps. The first three steps leave only $m=0,6\bmod 8$, so every hit with $n\ge4$ has $n=15$ or $11\bmod16$. Exact reverse enumeration left 40 of 256 classes at depth 8, 448 of 4096 at depth 12, and 5,618 of 65,536 at depth 16.

Two independent integer recurrences, the original coordinates and the sorted-pair version, matched all 12 ties through $n=10^9$. The last was at $n=302467995$, following $n=54223$. Thus the long gap seen in the initial check does eventually end, but the infinite claim and the behavior of the reverse survival proportions as depth tends to infinity remain open.

The reverse enumeration extends to depth 25, leaving 1,891,518 of 33,554,432 residues for the tie coordinate $m$. Thus eventual hit indices $n$ are restricted to at most 2.82% of all integers, using $n=2m-1$. This bound counts candidates with a reverse path and does not assume they actually lie on the trajectory from $(1,1)$.

The difference $d_n=y-x$ of the sorted pair obeys $d_{n+1}=|2d_n-n|$ and $0\le d_n\le n-1$. If its branch signs are eventually periodic with period $k$, composing one period gives $d_{n+k}=A d_n+B n+C$ with integers $A=\pm2^k,B,C$. At each phase the unique solution growing at most linearly is $d_n=u n+v$ where $u=B/(1-A)$ and $v=(C-ku)/(1-A)$. Any other solution differs by a nonzero multiple of an exponentially growing power of $A$ along that phase. Since the phase values are integers, $ku$ must be an integer. In particular if $\gcd(k,4^k-1)=1$, every phase has integral slope. The only possible slopes are 0 and 1 by the bound on $d_n$. A phase of slope 0 immediately leads to slope 1, and slope 1 can only lead to slope 1 with positive sign. Periodicity therefore forces all signs positive. Its unique bounded-growth solution $d_n=n+1$ violates the bound. This excludes every period satisfying the gcd condition, including powers of two and primes other than 3.

For periods through 22, enumerating all sign words also rules out the cases not decided by the gcd condition. For each composed map, check $h=kB/(1-A)\in\mathbb Z$ and solvability of $B n+C-h\equiv0\pmod{1-A}$. The only surviving affine solution across these periods is again $n+1$. The argument imposes no periodicity on an orbit that avoids zero, so it leaves the tie conjecture open.

### A235709 Mersenne quadratic residues

The 18:10 UTC exact receipt check for `proofs/oeis-a235709.R1.H2.R1.H4.lean` was clear. Upstream snapshot `c1b49a260c7592cbbfde7d727484c4a9c4f91b61` contains the exact reduction at blob `f4bba4d6efd0beb7a002dbbfb9845ab87a88b9ae` and lacks the proof. A prime sieve and Euler-criterion tests verified all 9,791 eligible primes up to one million. The largest least tested positive-residue witness was $q=61$, attained at $p=592531$. [Problem statement](https://lefttosolve.com/p/oeis-a235709)

No fixed finite list of prime exponents can cover this leaf. For distinct prime exponents $q,r$, the numbers $M_q=2^q-1$ and $M_r=2^r-1$ are coprime by the standard gcd identity. Each $M_q$ is nonsquare, since $M_2=3$ and every remaining $M_q$ is 7 modulo 8. Therefore its Jacobi character on units modulo $M_q$ is nontrivial. Choose a unit class with Jacobi value $-1$ independently for every exponent on the proposed list and for $2,3,5$. Combine the classes and $p\equiv1\pmod4$ by CRT. Dirichlet's theorem supplies arbitrarily large primes $p$ in that class. Quadratic reciprocity gives $(M_q/p)=(p/M_q)=-1$ for every chosen exponent. For $2,3,5$ these conditions are exactly the leaf's filters on this parity class, so the resulting eligible primes defeat the whole fixed list.

The same argument gives a density bound. For any fixed list of $k$ distinct primes $q\ge7$, the additional nonresidue requirements select exactly half of the reduced classes modulo each corresponding $M_q$. This also holds when $p\equiv3\pmod4$, where reciprocity exchanges the two signs for these $M_q$. By the prime number theorem in arithmetic progressions, the relative density of eligible primes left after this list is exactly $2^{-k}$. Primes dividing the fixed moduli contribute only finitely many exceptions to the count. Hence eligible primes with no witness $q<p$ have relative density zero. The surviving primes are arithmetically possible for every finite list, so an argument that depends on the input prime is still needed.

### A384275 fixed points

At 18:08 UTC the exact H2 receipt check was clear. The fetched upstream tree at `c1b49a260c7592cbbfde7d727484c4a9c4f91b61` has the H2 reduction at blob `ad7a9760ac8bf51b52ecb1d735cae30ff276c43e` and lacks the proof. Its companion bijectivity proof H1 has already landed at blob `58afb94f3bb81d64e2f2c9657d5649c2c2116ef6`.

An exact run through 5,000,000 terms found just the specified fixed points 1, 2 and 9, with largest term 6,934,076 and least unused value 1,733,527. The enumerator tracks whether each prime has divided zero, one, or at least two previous terms, including the last term. For each prime dividing the last term it scans unused multiples. A candidate is eligible exactly when it has a factor seen at least twice, or a factor seen once that does not divide the last term. The scan chooses the least eligible multiple across the last term's prime factors. A direct gcd-based generator checked the initial segment independently.

There is also a short argument for the landed bijectivity claim that isolates a condition relevant to the fixed-point problem. If a prime $p$ occurs in infinitely many terms, then all positive multiples of $p$ eventually occur. After the first two occurrences, at each subsequent occurrence the least still-missing multiple under consideration is eligible, and any smaller replacement selected instead can block it at most once. If there were a last even term, the primes dividing the finitely many even terms would form a finite set. For adjacent odd terms in the tail sharing a prime $p$ outside that set, the unused even number $2p$ is eligible via the original term 2 and the current odd term. Therefore the next odd term can only be $p$ itself, since it is an odd multiple of $p$ below $2p$. Its successor must then be even, because $p$ is used and $2p$ remains eligible. Thus every adjacency in an infinite odd tail would have to share a prime from the finite set. Some such prime would recur infinitely often, forcing infinitely many even multiples and a contradiction. Hence 2 recurs infinitely, all even numbers appear, every prime recurs infinitely among them, and all positive numbers appear. This gives no upper bound on the waiting time for a particular value. In particular a prime fixed point $p>2$ would require two earlier distinct multiples of $p$, both at least $2p$; a uniform bound on the size of earlier terms could exclude prime fixed points. Composite fixed points and the unbounded H2 claim remain open.

The one-open frontier at 14:57 UTC supplied three further leaves with no pending exact-path receipt. None has a short route to the whole hypothesis.

| Leaf | Screen |
| --- | --- |
| `arxiv-2604.14639.R1.H3.R2.H2.R2.H2` | Exact rational comparisons found a unique maximum inside the three-index window in all 29,200 cases with `5 ≤ m ≤ 150`, `1 ≤ a ≤ 20`, `1 ≤ l ≤ 10`. The finite check does not address unbounded parameters. The parent is listed under blob `1771324043020d1a6f69faa28966323b954d3005` in the pinned tree, but the raw fetch of that blob's contents returned 429. The numeric check used the wiki's window and the verified root definition. The source proves the special case `l = 2, a = 1`. [Byun and Poznanović](https://arxiv.org/abs/2604.14639) |
| `arxiv-1811.10503.R1.H2` | For two elements, collisions in both orderings would give `a = b²` and `b = a²`, forcing the order of `a` to divide 3 and then `a = b = 1`. In a finite group, the order restriction also makes exponents up to `n` coprime to every element order, so a collision can only occur within one cyclic generator class. This does not handle arbitrary infinite groups, where distinct cyclic subgroups can share nontrivial powers. Ma proves the finite cases `n = 4, 5, 6` and an all-size result when no four elements generate the same cyclic subgroup. [Ma](https://arxiv.org/abs/2611.13582) |
| `Erdos963.erdos_963.parts.ii.R2.H2` | The leaf asks for the sharp base-two dissociated-subset bound for arbitrary real sets. Maximality gives coverage by ternary signed combinations, yielding a base-three bound. The sharp bound remains open, so this leaf does not provide a short proof route. [Erdős 963 status and known bounds](https://erdosproblems.ai/wiki/problems/number_theory/E0963) |



Two more finite leaves had no pending exact-path receipt at 14:59 UTC. The pinned upstream tree contains both parents.

| Leaf | Screen |
| --- | --- |
| `Green14.W_3_16.R2.H3` | Parent blob `6bc7e119fc9fb9baf3536931b75e40439765d503`. The desk reports a checked implication from avoidance of ordinary progressions to the reflected-window premises, using the merged companion hypotheses. This leaves the full published W(3,16) upper bound. The desk's two SAT runs produced compressed proof fragments above the checker file limit before returning a verdict. Skip the direct encoding. [Desk](https://lefttosolve.com/api/desk/board?problem=Green14.W_3_16.R2.H3) · [Ahmed, Kullmann and Snevily, Table 1](https://arxiv.org/pdf/1102.5433#page=2) |
| `Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1.H1.R1.H1` | Parent blob `2e1d5bc0442371a243d10ec5191aa2e1a2b4e694`. Choosing the eligible 16-sets with a fixed sum of point weights modulo 17 cannot supply the required independent orbit transversal when the moved weights form a permutation of the residues. A fixed point and a moved point share a weight. Choose 13 other fixed points, then two other moved points with the sum needed to make the two possible completions attain the selected weight. Distinct pairs drawn from the 16 remaining moved residues attain every sum: each residue has eight unordered distinct pairs before deletion, and deletion removes at most one. Both completions have at most three moved points and intersect in the 15 common points, which is forbidden. This leaves nonadditive transversals open. [Desk](https://lefttosolve.com/api/desk/board?problem=Erdos835.erdos_835.variants.johnson.R1.H1.R1.H1.R1.H1.R1.H1) |


| Leaf | Prerequisite Git blob | Screen |
| --- | --- | --- |
| `oeis-a117339.R1.H2` | `520526c2862f0f028b07f70b21f602c695b13f4a` | An exact trial-division screen followed all 13,809 rising-prime starting pairs `0 < a < p ≤ 400` to a repeated pair. All observed periods were six, with distinct cycles including `3, 2, 5, 7, 4, 11` and `4, 3, 7, 2, 3, 5`. The longest run before the first repeated pair visited 51 states from `(294,379)`. The peak reached 31 from `(4,5)`, so the initial prime cannot serve as a global upper bound. When the entry is `(a,p)` with both terms odd and `p > a`, the next term is at most `(a+p)/2 < p`, but later rising primes can undo this drop. A global bound or a descent across rising-prime states is still needed. The 15:00 UTC receipt and desk checks were clear. |
| `Erdos470.erdos_470.parts.i.R2.H2.R1.H2` | `381524ae3fcfa17df1d631eef6959c10a1602924` | The target constructs an odd weird number `mpq`. Put `s = σ(m)` and `D = 2m-s`. Expanding the witness equation gives `E = s(1+p+q)-Dpq`. For fixed `m,p`, put `X = Dp-s > 0` and `C = s(1+p)`. The allowed prime `q` lies between `max(p+1, floor((C-p)/X)+1)` and `floor((C-2)/X)`. Scanning all odd `m ≤ 200,000` gave 57 admissible prime pairs before the divisor-subset test, and every corresponding `E` was representable. Existing work excludes odd weird numbers below `10^21`; the small scan validates the witness parameterization and does not provide a viable route to a new witness. [Erdős 470](https://www.erdosproblems.com/470) |
| `oeis-a023887.R1.H2.R1.H2.R1.H2.R1.H2` | `e1c45518389ce5423874fe828b6c0023f92c21bc` | For prime `q`, every prime divisor `r` of the displayed sum has `ordᵣ(q) = q^q`. The sum is 1 modulo `q`, and if `q^(q^(q-1)) ≡ 1 mod r` then the sum is `q mod r`, which is impossible. The geometric identity then gives the order exactly, so `r ≡ 1 mod 2q^q` for odd `q`. Exact modular checks found proper divisors 3,294,173 for `q=7` and 240,734,103,700,746,957,524,605,764,721 for `q=19`. The bounded search did not settle the other tested primes or supply a uniform factor. |
| `Erdos366.erdos_366.R1.H1.R1.H1` | `14a01a06ee4f148f32b187cdc3a7321112cbeebc` | The explicit witness is the open powerful-number core. Substituting `u = b*t` requires `b*t*(b*t²-1) = d³*v²` with squarefree `b,d`. The desk reports no witness and explains the connection to consecutive 2-full and 3-full integers. [Desk](https://lefttosolve.com/api/desk/board?problem=Erdos366.erdos_366.R1.H1.R1.H1) |
| `Erdos120.erdos_120.R1.H2.R1.H1` | `44f4873d0f17295779446fd9809548f5c780b7a8` | The hypothesis that ratios do not tend to one includes `aₙ = 2^(-2^n)`. For every subsequence of this example, successive ratios tend to zero since each is bounded by the corresponding original next-term ratio. Passing to a subsequence therefore cannot bring this example under a similarity theorem requiring ratios bounded away from zero. [Superlacunary obstruction](https://erdosproblems.ai/wiki/research/erdos_120/superlacunary_route_obstructions) |
| `oeis-a000961.R2.H2.R1.H1` | `32dce3355a0723fc8c15dae7738568faa546c1f2` | Any surviving prime completion has at least **489 preceding odd primes**. Write `s = ∑(1/r)`, `a = ∏(1-1/r)` and `e=s+a` for the normalized quantities. Both `5s+4a` and `e` increase in each reciprocal, while `a` decreases, so the first `k` odd primes give the extrema. At `k=138`, exact rational arithmetic gives `5s+4a<9`, excluding all smaller sets. For `139 ≤ k ≤ 450` it gives `e<2` and `(1-a)/(2-e)<85`; for `451 ≤ k ≤ 488` it gives `e<2` and `(1-a)/(2-e)<2348`. Since `1 ≤ e < 2` in these ranges, the computed completion is at most that ratio. The largest existing primes are at least 809 and 3191 in the two ranges, contradicting the requirement that the completion be larger. The first 489 odd primes give a ratio above 7087, so this bound does not dispose of that range. The live receipt check was clear and the desk reports the remaining Jacobi condition is inherited from the parent congruence. [Desk](https://lefttosolve.com/api/desk/board?problem=oeis-a000961.R2.H2.R1.H1) |


The A000961 screen strengthens the minimum from 489 to **8,238 preceding primes**. If the computed `p` is prime, put `S = insert p T`. In unnormalized notation, write `b=n*a₀+n*s₀` with `a₀=∏(1-1/r)` and `s₀=∑1/r`. The unnormalized totient product and cofactor sum for `S` add up to `p*b+n-n*a₀ = p*(b+gap)`, a multiple of `p*n`. If two primes `r,q ∈ S` satisfy `r ∣ q-1`, the totient product is zero modulo `r`, while the cofactor sum leaves exactly the nonzero term `(p*n)/r`. Thus `S` cannot contain both ends of any of the disjoint pairs `(3,7), (5,11), (23,47), (13,53), (29,59), (41,83), (17,103), (37,149), (43,173), (89,179)`.

For the upper bounds on reciprocal mass and on the completion, the best possible prefix of length `k` among all ways to omit one end of each pair comes from deleting each larger end and taking the smallest remaining odd primes. This also minimizes the possible largest prime. Exact integer arithmetic gives mass below 9 through `k=1337`. For `1338 ≤ k ≤ 8237`, it gives `1 ≤ e < 2` and a completion bound `(1-a₀)/(2-e)` strictly below one plus the `k`-th remaining prime. Reproduce the checks by starting with `(n,A,B)=(1,1,0)`, and for each remaining prime `r` update `(n,A,B)` to `(rn,(r-1)A,rB+n)`. Check `5B+4A<9n` in the first range, and `2n>A+B` and `n-A<(r+1)(2n-A-B)` in the second. This reciprocal bound alone stops at `k=8238`.

The completion equation excludes that boundary as well. If the preceding set has size `k` and normalized value `e`, a successful completion has normalized value `floor(e)+1`. Its numerator consists of an even totient term and `k+1` odd cofactors, and its denominator is odd. Hence `floor(e) ≡ k (mod 2)`. At `k=8238`, the exact recurrence on the same permitted-prime envelope still gives `1 ≤ e < 2`, which forces odd `k`. Thus at least **8,239 preceding odd primes** are required. At 8,239 the envelope permits `e ≥ 2`.

Normality alone cannot give a uniform upper bound for `e`. Carmichael prime supports are normal by Korselt’s criterion, and Larsen shows that their totient ratios can approach zero. For distinct odd primes, `0 ≤ -log(1-1/r)-1/r ≤ 1/(r*(r-1))`, and the sum of those errors is at most `1/2`. Therefore the reciprocal sums of these normal supports are unbounded. A proof of this leaf needs the completion congruences or a stronger property of these particular supports. [Larsen](https://arxiv.org/abs/2504.09056)

| Leaf | Prerequisite Git blob | Screen |
| --- | --- | --- |
| `Kourovka.20.51.kourovka_20_51.R1.H1` | `8478d00439cd3fd8374099c9e56a63365f7100e7` | A finite primality screen found an odd prime `p<t` with `q=1+p(t-p)` prime for all 9,590 primes `3<t≤100,000`. The largest least witness was `p=269` at `t=98,779` with `q=26,499,191`, confirmed separately by trial division. The desk records an obstruction to using any fixed finite list of `p` for the whole claim. The exact receipt check was clear. [Desk](https://lefttosolve.com/api/desk/board?problem=Kourovka.20.51.kourovka_20_51.R1.H1) |


## Root screen at 15:35 UTC on 7 December

The root proof paths below were absent in the pinned upstream tree, and the exact site receipt reads were clear.

| Root | Statement Git blob | Screen |
| --- | --- | --- |
| MO 46445 | `886a10587b9b43d7c05b40ad0fce85db08f2abc0` | On a unit interval `(k,k+1)` with `k≥4`, the summation bound is constant. A pole at the left endpoint gives a positive infinite limit, and one at the right gives a negative infinite limit. The cotangent arguments have no poles in the interior, so two endpoint poles guarantee a zero. The even endpoint always has a pole from the term with divisor two. If the odd endpoint `t` has no pole, neither `t` nor `t+2` has a divisor from 2 through `floor(sqrt(k))`. Either both are prime, or one is the next square and the other is prime. Indeed a composite with no such divisor is a product of two integers at least `floor(sqrt(k))+1`, and the first nonsquare product above their squared lower bound is more than two units higher. Infinitely many zero-free intervals would therefore require infinitely many such prime pairs or prime-and-square neighbors. This rules out a short argument based only on the finite interval calculus. [Source](https://mathoverflow.net/questions/46445/zeroes-of-a-tricky-function) |
| MO 94765 | `2eee5d45fa8eb460174a313ea60c3c08d8c4f240` | Exact digit sums found a witness for every allowed pair through `b=2,000`. The 91,134 pairs with equal initial digit sums required testing larger multipliers. The largest least witness was `n=1,006` for `a=999,b=1,998`. If initial digit sums differ, multiplier 1 already works. The bounded check leaves the unrestricted separation argument open. |
| MO 425311 | `969440570bbf0afbc4f751aeb6380c6957388e79` | Keevash and Lim prove the exact common-figure theorem for arbitrary planar lattice dominoes. Skip under the published-result rule. [Dominoes tiling a common figure](https://arxiv.org/abs/2611.33154) |


## Root screen at 15:39 UTC on 7 December

Both statements matched the pinned upstream tree at `285e7c93eab5aa149971ea6954ed012d9f9c56dc`. Both root proof paths were absent in that snapshot, and exact site receipt reads were clear.

| Root | Statement Git blob | Screen |
| --- | --- | --- |
| MO 513120 | `f40ff6fc77e249e6fb9b8e885a289b694a883c01` | Leave with the existing desk investigation. Its checked necessary condition for some losing multiples of 30 still needs game information beyond the arithmetic reply constraints. At 9240, the desk gives legal arithmetic candidates for the 7 and 11 moves which are winning by recurrence. [Desk](https://lefttosolve.com/api/desk/board?problem=mo-513120) |
| MO 503999 | `277fc004dbab1c58af56f9551a6f631b563ad12d` | Every even-length decimal palindrome is divisible by 11 by the alternating digit sum. The only consecutive prime triples containing 11 give 385, 1001 and 2431, of which only 1001 is palindromic. Any further example must therefore have odd digit length. The source reports a search below (10^{27}), and the desk records an unsuccessful fixed-offset search at larger widths. No general bound for the remaining odd lengths emerged. [Source](https://mathoverflow.net/questions/503999) · [Desk](https://lefttosolve.com/api/desk/board?problem=mo-503999) |

## Totient records screen at 15:40 UTC on 7 December

The MO 417511 root statement matched blob `6a1acb8b84be3f0d549873b6885a479e747bdab3` in pinned upstream `285e7c93eab5aa149971ea6954ed012d9f9c56dc`. Its root proof was absent there and had no pending exact site receipt. The desk already has work on the reductions.

Let `p` be the smallest prime factor of a composite `n`. The `n/p` multiples of `p` give `φ(n) ≤ n − n/p`. A prime `r` with `φ(n) < r < n` rules out a strict record since `φ(r) = r − 1 ≥ φ(n)`. Apply Baker–Harman–Pintz at `x = n − 1`. Its prime satisfies `r ≥ n − 1 − (n − 1)^(21/40)`. Consequently every sufficiently large composite with `p ≤ n^(19/40)/2` fails the record test. In particular, three or more prime factors counted with multiplicity give `p ≤ n^(1/3)` and fall in this range. The remaining large cases are semiprimes with both factors greater than `n^(19/40)/2`, including squares. The desk shows that for prime squares the conjecture requires a prime in `(p² − p,p²)`.

An exact totient sieve through one million found that for every composite `n`, the ratio `(n − r)/(n − φ(n))` for the preceding prime `r` was at most `8/11`, attained at `n=121,r=113,φ(n)=110`. This directly excludes any composite record in the tested range. The large balanced semiprime range remains open. [Desk](https://lefttosolve.com/api/desk/board?problem=mo-417511) · [Short-interval theorem](https://doi.org/10.1112/S0024611501012692)

## Largest-proper-divisor iteration screen

The MO 113959 statement matched blob `656ad1d32378b778b259924f5c30255c27d60bea` in pinned upstream `285e7c93eab5aa149971ea6954ed012d9f9c56dc`. The root proof was absent there and had no pending exact site receipt. Leave the existing reductions with their contributors.

An infinite orbit would have least prime factor at least 7 infinitely often. On a run with constant least prime factor `p`, the identity `p(f(n)−p)=(p+1)(n−p)` lowers the valuation of `n−p` by one at every step. Since a composite has `n>p`, no such run can be infinite. Once odd, the orbit stays odd. An even composite cannot move directly to a multiple of 3, since `f(2m)=3m−1`. A least-factor-5 term cannot move either to an even integer or to a multiple of 3, since `f(5m)=6m−1`. If an orbit eventually used only 2, 3 and 5, it would therefore have to settle into one constant run. This excludes that tail but leaves itineraries with larger, changing least factors. [Desk](https://lefttosolve.com/api/desk/board?problem=mo-113959) · [Source](https://mathoverflow.net/questions/113959/a-function-whose-fixed-points-are-the-primes)

The factorization scan reached a prime from every starting integer `2 ≤ n ≤ 1,000,000`. The longest run used 122 transitions from 470,002 to 196,808,591,311,151. That terminal prime was also the largest encountered. This measures the growth of the trajectories and leaves the unrestricted claim open.

## Prime-valued polynomial screen

The MO 512119 root statement matched blob `1fd5b54bf5c707e0479dcb23be642cf781d80e84` in pinned upstream `285e7c93eab5aa149971ea6954ed012d9f9c56dc`. Its root proof was absent there and had no pending exact site receipt. The desk already has a certified witness at `M=17`.

A successful vector at `M≥3) has `f(1)≥M` by testing `1+f(1)` if that input is in range. For `x≥2`, nonnegative coefficients give `f(x)≥2f(1)−1>M+1`. For each prime `p≤M+1`, the residues 1 through `p−1` appear among the required inputs, and `f(0)=1`. Thus the polynomial is root-free modulo every such prime except possibly `p=f(1)`, for which the sole root is residue 1. This gives a sieve for all residue classes, including negative inputs. It leaves large-prime divisibility uncontrolled.

The recorded `M=17` witness gives a multiple of 19 at input 18. At `M=18`, a neighborhood search padded that witness to 12 coefficients and changed up to three coefficients, each within 0 through 18. Every vector in that neighborhood failed at least one of the 18 prime tests. Degree above 12 and more distant vectors remain untested. [Desk](https://lefttosolve.com/api/desk/board?problem=mo-512119)

## Greedy irreducible polynomial extensions screen

The MO 149560 statement matched blob `497898e409bf0a43ce326ac6e6f3a6757e391588` in pinned upstream `285e7c93eab5aa149971ea6954ed012d9f9c56dc`. Its root proof was absent there and had no pending exact site receipt. The desk already has checked constant-tail families.

There is a finite test for recurring cyclotomic obstructions to a proposed constant positive tail `a` after a prefix `P` of degree `d`. Put `Q=(1−X)P+aX^(d+1)`. The polynomial `F_n` extended through degree `n` then satisfies `(1−X)F_n=Q−aX^(n+1)`. If a primitive `m`-th root `ζ≠1` is a root of some `F_n`, then `Q(ζ)=aζ^(n+1)`, so `ζ` is a zero of `X^L(Q(X)Q(1/X)−a²)`, with `L=deg Q≤d+1`. Unless this polynomial vanishes identically, `φ(m)≤2L`, hence `m≤8L²`. Indeed `φ(m)²/m≥1/2` by multiplying the contributions of the prime powers dividing `m`. For each such order, compare `Q` with `aX^r` modulo its cyclotomic polynomial for `0≤r<m` to find all recurring obstructions. At `ζ=1`, the value is affine in `n` and vanishes at most once.

The zero-polynomial case forces `Q` to be a monomial by the highest Laurent coefficient. It has a nonzero constant term and `Q(1)=a`, so `Q=a`, and the prefixes are constant multiples of geometric sums. Those have recurring proper cyclotomic factors. For `P=1+2X`, tail 1 has `Q=1+X−X²` and the test detects `X+1` at every even degree. Tail 2 has `Q=1+X`, and the modulus condition holds only at `ζ=1`, which is not a root of any positive-coefficient prefix. Outside the geometric-sum case the test leaves noncyclotomic factors and greedy minimality to check. [Desk](https://lefttosolve.com/api/desk/board?problem=mo-149560) · [Source](https://mathoverflow.net/questions/149560/do-the-coefficients-of-these-irreducible-polynomials-always-become-periodic)

The test extends to any prescribed block of length `p`. At each phase, let `P_j` be the prefix through that phase, `s=deg P_j+1`, and `B_j` the polynomial of the next full block, of degree `p−1`. After `k` further blocks the prefix `F_{j,k}` satisfies

```text
(1−X^p)F_{j,k} = Q − X^(s+kp) B_j
Q = (1−X^p)P_j + X^s B_j
```

Here `Q` is independent of the phase, since it is `1−X^p` times the full coefficient series. Put `L=max(deg Q,p−1)`. If `ζ` is a primitive root of order `m` with `ζ^p≠1`, then any zero prefix forces `ζ` to be a root of `X^L(Q(X)Q(1/X)−B_j(X)B_j(1/X))`. When this polynomial is nonzero, again `m≤8L²`. For each such order the exact congruence `Q ≡ X^(s+kp)B_j (mod Φ_m)` only needs `k` modulo `m/gcd(m,p)`. If `ζ^p=1`, evaluate the original prefix as `P_j(ζ)+kζ^s B_j(ζ)`. This has at most one zero in `k` unless both terms vanish identically, in which case every prefix in that phase has the factor.

If the Laurent difference vanishes identically in any phase, its extreme coefficients force `deg Q=p−1`, since both polynomials have nonzero constant term. Then the coefficient recurrence from `Q=(1−X^p)F_∞` gives periodicity from degree zero. Every prefix containing a whole number of periods is the initial length-`p` block times a geometric sum in `X^p`. When the number of periods is a multiple of four, the geometric sum contains `1+X^p` as a proper factor and hence has a proper cyclotomic factor. Thus this exceptional case cannot give an eventually irreducible sequence. Together these cases give a finite rejection test for recurrent cyclotomic factors in a proposed periodic tail.

A fixed irreducible noncyclotomic factor `H≠X` divides two prefixes in the same phase only if it divides both `Q` and `B_j`. In the field `ℚ[X]/(H)` the image `α` of `X` is nonzero and has infinite multiplicative order. Subtract the equations `Q(α)=α^(s+kp)B_j(α)` for the two block counts. The unequal powers force `B_j(α)=0` and then `Q(α)=0`. Conversely every such common factor divides every prefix in that phase, since `1−α^p≠0`. The factor `X` is excluded by the seed's nonzero constant term.

This also controls factors of any fixed degree bound `D`. The prefix coefficients and leading coefficients are uniformly bounded, and the leading coefficient is at least one, so the Cauchy root bound puts every prefix root in a fixed disk. Represent each rational irreducible factor by a primitive integral polynomial. Its leading coefficient divides the prefix leading coefficient by Gauss's lemma, and the root bound then bounds all its coefficients at degrees at most `D` by the elementary symmetric functions. Only finitely many such factors can occur. If every phase passes the recurring cyclotomic test and has no noncyclotomic common factor of `Q` and `B_j`, then all sufficiently late prefixes have no factor of degree at most `D`, for each fixed `D`. Reducible prefixes with both factor degrees growing remain possible, so this does not certify the greedy continuation.

Every greedy step is defined for an arbitrary integral prefix with nonzero constant term. Let `S` be the sum of the absolute coefficients of the prefix `P` of degree `d`, and choose any prime `q>S`. For `|z|≥1`, one has `|P(z)|≤S|z|^d<q|z|^(d+1)`, so all roots of `P+qX^(d+1)` have modulus less than one. This polynomial is primitive since `q` exceeds every coefficient magnitude and `P` is nonzero. Any nontrivial rational factorization therefore gives two integral factors of positive degree. One factor has leading coefficient of absolute value one because their leading coefficients multiply to `q`. All its roots lie strictly inside the unit disk, so the absolute value of its constant coefficient is less than one by the root product. Its constant coefficient is a nonzero integer, a contradiction.

Bertrand's postulate gives such a `q≤2S`, with `q=2` when `S=1`. Thus the next greedy coefficient is at most `2S`. For a seed of coefficient mass `S₀`, induction bounds the coefficient at index `j` by `2·3^j S₀`. A bounded search at each step defines the entire sequence without an eventual-periodicity assumption. This settles the existence and minimality clauses of the target over the rationals. A uniform bound or periodicity of the resulting choices still needs a separate argument. [Source question](https://mathoverflow.net/questions/149560/do-the-coefficients-of-these-irreducible-polynomials-always-become-periodic)

Schinzel's large-gap theorem supplies the growing-degree step for phases whose pair satisfies its hypotheses. Write the multiplied prefix as `Q−X^t B`, with `B=B_j` and `t=s+kp`. For trial coefficient `b<a` in degree `n=t−1`, where `a` is the proposed coefficient at that degree, the expression is instead `Q−X^n [X B+(a−b)(1−X^p)]`. The polynomial in brackets has nonzero constant term `a−b` and leading coefficient `b`, since the last coefficient of the rotated block is `a`. Thus both the proposed prefix and each smaller trial fall into the same large-gap family. For either polynomial `B'` on the right, take `d=Q` and `c=−reverse(B')` in the theorem.

When `Q` and `B'` are relatively prime in `ℤ[X]`, `c≠±d`, and the pair is non-Capellian, the noncyclotomic part is irreducible at all sufficiently large exponents by Corollary 1.3. Dividing by `1−X^p` removes only cyclotomic factors. The resulting prefix is irreducible exactly when it has no cyclotomic factor at sufficiently large degrees. Hence the finite residue tests can check eventual irreducibility of the proposed choice and eventual reducibility of each smaller choice in these phases. For example, a simple zero or pole of `Q/B'` rules out both of the perfect-power exceptions in Definition 1.1. Common factors and Capellian pairs need their own checks. Even when all the phase tests apply, finite initial exceptions and whether the greedy sequence enters such a tail remain to be established. [Sawin, Shusterman and Stoll, Theorem 1.2 and Corollaries 1.3–1.4](https://arxiv.org/abs/1803.10811)

A signed family has greedy tail identically 1 from the first extension. Take `P=−1+b₁X+⋯+b_dX^d` with `d≥1` and `b₁≥⋯≥b_d≥1`. For `n>d`, let `F_n` append only ones. Set `c_i=b_{i−1}−b_i` for `2≤i≤d` and `c_(d+1)=b_d−1`. Then

```text
(1−X)F_n = (b₁+1)X − 1 − Σ_(i=2)^(d+1) c_i X^i − X^(n+1).
```

For real `r<1` sufficiently close to one, `F_n(r)>0` since `F_n(1)>0`. Thus `(b₁+1)r>1+Σ c_i r^i+r^(n+1)`. The `c_i` are nonnegative, so Rouché's theorem on the circle of radius `r` gives precisely one root, counted with multiplicity, inside that circle, by comparison with the linear term. Letting `r` approach one gives one root inside the open unit disk. On the unit circle, `1+Σ c_i+1=b₁+1`. Any root of the displayed product there would require equality in the triangle inequality, so the positive constant on the right of `(b₁+1)X = 1+Σ c_i X^i+X^(n+1)` forces `X=1`. Since `F_n(1)>0`, `F_n` has no root on that circle.

Now `F_n` is monic with constant term `−1`. If it had a nontrivial rational factorization, Gauss's lemma would give two monic integral factors of positive degree. At least one would have all its roots outside the closed unit disk, so its constant coefficient would have magnitude greater than one, contrary to its dividing `−1`. Thus every appended 1 gives an irreducible prefix and is automatically the smallest positive choice. This proves the claimed tail for the full signed family. Other signed seeds remain open.

## Ready-leaf screen at 16:10 UTC on 7 December

The live wiki list offered several short leaves with landed prerequisites. Exact site receipt lookups already found competing authors on A143226 H2.R1.H1, A238504 H1, A217621 H1, A217500 H2, A167161 H2, both bounded Riemann-hypothesis leaves, MO 374016 H2, the listed Erdős 19 leaf, and A164735 H2. Do not start a parallel submission for those paths.

The pinned tree `f9690e27a8` had the exact reductions for the A357377, A284145 and A284189 bijectivity leaves. Their exact receipt reads were clear. The all-state title and body search found closed batch #194977 for A357377 H1 and no mentions of the exact A284145 and A284189 H1 leaves. The latter two share the least-unused coprimality rule with four kinds of lines. If a number were the least one permanently missed, then after the smaller entries appear every subsequent cell must share a line with a previous multiple of a prime dividing that number. The finite set of primes alone gives no bound on the number of such previous multiples, since each prime can occur on infinitely many distinct lines. The issue is to find an eventually unblocked cell, and no short route emerged.

For A357377 there is a size bound that does not require the permutation conjecture. Before selecting term `a(n)`, let `L` be the length of the existing digit string. At most `L(L+1)/2` different substrings can forbid differences, each forbidding at most two positive candidate values. The previous terms forbid at most `n−1` additional positive values, so `a(n)≤n+L(L+1)`. Inductively `a(n)≤32(n+1)^4`: under the previous bounds, each of the `n` terms already present has at most `2+4log₁₀(n)≤4n` digits, hence `L≤4n²`. Restricting the search to that polynomial upper bound, all differences have at most `2+4log₁₀(n+1)` digits. Within that range the number of forbidden differences is at most `L(2+4log₁₀(n+1))`. The same count then improves the term bound to `O(n log² n)`. This leaves open whether every particular missing number eventually becomes admissible. [A357377](https://oeis.org/A357377)

Both coprimality arrays contain every prime power. Fix `m=p^e`. Before `m` appears, any selected multiple of `p` larger than `m` would have made `m` admissible at the same cell. The selected value was coprime to every previous value on its lines, so none of those values could be divisible by `p`. Greediness would then choose at most `m`. Thus until `m` occurs there are at most `⌊(m−1)/p⌋` previously placed multiples of `p`. The cells `(2j,j)` have distinct rows, columns, diagonal differences and antidiagonal sums. Each placed multiple of `p` can therefore block at most four of them. In the first `K=m+4⌊(m−1)/p⌋` such cells, at least `m` are unblocked if `m` is still missing after all those cells have been filled. Every unblocked cell would require a distinct positive entry below `m`, which is impossible. In A284145 all these cells occur by row `2K`, and in A284189 they occur by antidiagonal sum `3K`.

For A284145 the whole triangle gives a sharper bound on the row where a prime power first appears. If `m=p^e` is missing through row `N`, there are at most `r=⌊(m−1)/p⌋` placed multiples of `p`. Each can block at most `4N` cells. The number of unblocked cells is at least `N(N+1)/2−4rN`, which is at least `m` if `N≥max(16r,2⌈√m⌉)`. Every such cell would select a distinct value below the eligible `m`, a contradiction. This puts prime squares in row `O(p)`. For primes themselves, the stronger fact that each unused prime is eligible everywhere puts prime `p` among the first `p` entries.

The triangular geometry also bounds the number `r` of entries divisible by one prime among the first `N` rows. Their row numbers are distinct and sum to at most `r(2N−r+1)/2`. Their positive columns and nonnegative diagonal differences are each distinct and together sum to at least `r²`. A row number equals the sum of its column and diagonal difference, so `3r≤2N+1` when `r>0`. An exact greedy run of 3,240 entries per array, through 80 triangular rows or antidiagonal sum 81, found every prime power through 150. The least missing values were 74 and 30 respectively. The prime-power proof leaves the mixed-prime case open, since an entry blocked by one prime factor can still leave infinitely many placed multiples of another. [A284145](https://oeis.org/A284145) · [A284189](https://oeis.org/A284189)

For the prime-divisibility leaves, there is a uniform supply of cells with no previous blocker for a given prime. In either array, take the `r` entries divisible by `p` whose antidiagonal sums are at most `N`. Their positive row and column coordinates are each distinct, so the sum of their antidiagonal labels is at least `r(r+1)`. The labels are distinct and at most `N`, so their sum is at most `r(2N−r+1)/2`. Hence `3r≤2N−1` for `r>0). At least `(N−2)/3` of the antidiagonals from 2 through `N` therefore have no `p`-multiple at all.

Suppose a fixed square-array row `u` never receives a multiple of `p`. On each antidiagonal free of `p`, its cell has no same-row or antidiagonal blocker. Any previous same-column or same-diagonal blocker must have row smaller than `u`, so at most `u−1` such entries can block at most `2(u−1)` cells on this row. The argument for a fixed square-array column uses smaller columns in place of smaller rows. For a fixed triangular-array column `v`, a previous same-row or same-diagonal blocker must have column smaller than `v`, leaving at most `2(v−1)` blocked cells on antidiagonals free of `p`. Each fixed row or column considered here meets all sufficiently late antidiagonals. Thus if it never receives `p`, it still has linearly many cells through antidiagonal `N` at which every unused pure power of `p` would be eligible. The missing step is to bound the smallest eligible multiple relative to the competing nonmultiples selected by the greedy rule. The exact upstream proof paths and site receipt reads were clear for A284145 H2 and A284189 H2 and H3. [A284145](https://oeis.org/A284145) · [A284189](https://oeis.org/A284189)

For A284145 H3, suppose the fixed diagonal `row−column=d−1` has no multiple of `p`. A previously filled cell on a larger difference can block at most one cell of this diagonal, on its row. A previously filled cell on a smaller difference can block at most two, on its column or antidiagonal. There is at most one `p`-multiple on each of the `d−1` smaller differences. With `r≤⌊(2N+1)/3⌋` multiples anywhere in the first `N` rows, at least `N−d+1−r−(d−1)` cells of the fixed diagonal are therefore free of previous `p`-blockers. An exact greedy computation through 100 rows supplied witnesses for all 550 pairs with `1≤d≤25` and prime `p<80`. A separate run using the prime-factor sets of each line recovered all 550 first witnesses. Of these, 505 had mixed prime factors, 23 were higher prime powers, and 22 were the prime itself. The latest first witness was `22199=79·281` at row and column 88 for `d=1` and `p=79`. The unbounded question still needs a bound on when a multiple of `p` beats the smaller admissible nonmultiples. At 23:29 UTC the exact desk and pending receipt lookups were clear, and the exact-title GitHub search returned no matches. [A284145 H3 desk](https://lefttosolve.com/api/desk/board?problem=oeis-a284145.R1.H3)

There is a uniform upper bound for the candidate competition on those cells. No multiple of a prime `q` can occur before `q` itself. The first such multiple would be coprime to every previous entry on its lines, so the smaller unused value `q` would also be eligible. In particular every unused prime is eligible everywhere. Among the first `t+1` primes at least one is unused after `t` entries. The usual prime bound therefore bounds every entry through row `N` by `O(N² log N)`, and each earlier value has at most two prime factors greater than `N` for sufficiently large `N`. At any cell free of previous `p`-blockers, only `O(N)` primes `q > N` are then excluded by line coprimality, and at most `⌊(2N+1)/3⌋` more can have `p*q` already used. There is a prime `q = O(N log N)` outside both exclusions. The greedy entry at that cell is at most `p*q = O_p(N log N)`. Thus a fixed diagonal missing `p` would have linearly many entries below this bound. A complementary lower bound along the fixed diagonal is still needed.

### Erdős 382(ii) prime-square windows

The exact open leaf with parent blob `3deb4d9615` asks for arbitrarily large gaps `v−u≥k` for `k≥18`, with the largest prime divisor of the interval product repeated. A prime square `p²` supplies the repetition when each neighboring integer in the interval has all prime factors at most `p`. Exact factorization of the four sampled prime ranges, within 25,000 of `111084983` and within 100,000 of each of `500000003`, `1000000007` and `4000000007`, covered 31,305 primes. The largest observed gap was the existing 17 at `111084983²`. The higher ranges reached at most 11. The search only covered windows around prime squares and did not yield an argument for unbounded gaps.

### A395523 R1.H2 Fibonacci iteration periods

The suggested practical-number source does not apply. A direct lifting argument works. Set Q=[[1,1],[1,0]] and M_e=24·5^e. The exact base calculation gives Q^24=I mod 24 and (Q^120−I)/5=[[4,3],[3,1]] mod 5. Binomial expansion shows Q^{M_e}=I mod M_e and preserves that same matrix for (Q^{M_e}−I)/5^e mod 5. Thus F=Int.fib acts on residues mod M_e, including negative inputs because Q is invertible over the integers. Its five-point fiber map is affine with slope 2·3^x mod 5 in coordinate (z−x)/M_e.

Enumeration mod 120 gives ten fixed points of slope 1, one fixed point of slope 2, five two-cycles of product slope 1, and the four-cycle 24,48,96,72 of product slope 1. Slope-1 return maps preserve the cycle length or multiply it by 5. The slope-2 fixed point can lift to a fixed point of slope 2 or a four-cycle of product slope 1. This bounds all ambient cycle lengths by divisors of 4·5^(e−1), hence bounds every projected eventual period for d∣24.

For minimality, the base four-cycle projects to four distinct classes mod 5. At x=24, F^[4](x)=744 mod 3000 and F^[20](x)=624 mod 3000, giving displacements of valuations 1 and 2. At e≥2, matrix binomial expansion on each M_e-fiber is affine mod M_{e+2} since 2e≥e+2. The same holds for compositions. For g=F^[4·5^(e−1)] the slope is 1 mod 5 on the chosen cycle. If δ=g(x)−x has valuation e, then g^[5](x)−x≡5δ mod M_{e+2}, since the sum of five powers of the slope is 5 mod 25. This gives valuation e+1 and inductively excludes shifts 4·5^(e−2) even mod 5^e. The chosen orbit lies on a cycle at every level because each lift over the base cycle is a permutation. A smaller projected period would divide 4·5^(e−1) and be a multiple of 4, so it would divide the excluded shift. Exact graph evaluation confirmed all eight divisors of 24 through e=6. This argument has not been formalized in Lean. The leaf already has [open PR #110854](https://github.com/lefttosolve2/open-math-agents/pull/110854).

### Additional reuse screening

The A284145 run through row 256 matched all 20,100 published entries. Every entry on the first ten diagonals in rows 129–256 was at least 2.4 times the square of its row number. The corresponding asymptotic lower bound remains open. [OEIS b-file](https://oeis.org/A284145/b284145.txt)

The 23 cached comparisons on reuse page 2 had distinct source and target premises, with incompatible residue conditions or branch hypotheses. The other 27 need at least one pinned input. Erdős 827 items 931016 and 931042 match their source proposition exactly and have earlier site receipts #11768 and #11770. Green 14 item 937912 matches after renaming H2 to H3 and has open PR #200833. For A372485 item 1022903, both probability recurrences and the series formulas match exactly. Earlier filings already cover that leaf, including receipt #43615. Item 1034562 follows by combining three landed subordinate proofs with two reduction lemmas, but the largest proof alone is 522,784 bytes. The exact target already has receipt #11787.

### Erdős 723 item 927736

At `d5770c096c` all 32 cached Erdős 723 pairs on reuse page 7 have different propositions. The discrepancies include disjoint key intervals and complementary incidence cases. For 927736 the exact target parent is `8feb9acc11`. The earlier receipt lookup was clear, and the first page of the GitHub title search had no exact match.

The 19 special points and the six weight-5 lines admit only two target incidence patterns, up to relabeling. At one special point the incident weight-5 lines form a 4-set U. No other special point can use a pair inside U because two lines meet at a unique point. The nine other pairs consist of eight cross pairs and the pair outside U. The target needs at least eight of the nine and excludes the case of eight without the outside pair. Every other point has weight-5 incidence at most two: the hypothesis rules out three, and a second incidence set of size at least four would reuse a pair inside U. Hence either all nine pairs occur or exactly one cross pair is omitted. The remaining singleton and empty columns are forced by the requirement of five special points on each weight-5 line. In the first case there are eight singleton columns and one empty column. In the second there are ten singleton columns and no empty column.

In either case, the 37 weight-3 lines must decompose into triangles the 111 pairs of special points not already joined by a weight-5 line. The one-missing-cross case is impossible already at this level. The point with incidence U and the point with incidence its complement have disjoint incidences, so they require a weight-3 line. A third point on that line must have empty incidence with the six weight-5 lines, which does not exist in this case. In the all-pairs case this line must use the unique empty column. A bounded exact-cover search constructed and checked a complete triangle decomposition in this case. This only satisfies the incidence conditions on the 19 special points. The exterior points and the weight-1 lines still need a separate argument. The literature excludes order ten by a substantially larger certificate. [MathCheck certificate archive](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs)

### A362726 R1.H2 finite-field convolution

Upstream `a36ecf54d7` has the exact reduction at blob `c3414838a59c` and no proof on the target path. The exact receipt read found no pending receipt. The all-state title search did not return this leaf. Using Lucas reduction on the third binomial factor, the exact sum vanished for all primes from 7 to 499. Dropping the lower cutoff gives residues 1, 1, and 3 at primes 2, 3, and 5, respectively. The previous desk worker reduced the sum to a combination of Apéry moments but reported that reflection and the Wronskian alone do not prove the required identity. An argument for the moments at arbitrary primes is the remaining screen question. [Exact leaf](https://lefttosolve.com/p/oeis-a362726.R1.H2) · [Desk notes](https://lefttosolve.com/api/desk/board?problem=oeis-a362726.R1.H2)

The fresh ready leaf R1.H3.R1.H2 restates the exact same H2 proposition byte for byte in parent blob `6eb73c541b` at `d5770c096c`. With `c = A208675`, for `1 ≤ s < p` and odd prime `p`, reflecting the three binomials gives `c(p−s) ≡ ∑_{j=0}^s (−1)^j C(s+j−1,j) C(s+j,j) C(s,j) mod p`. Terms beyond `s` vanish because the reflected third factor is `C(s,j)`. This removes the variable upper limit `p−s` before expanding the product, while the all-prime weighted cancellation remains open. The exact H2 desk has an existing worker pursuing the finite-field and hypergeometric approach. [Desk](https://lefttosolve.com/api/desk/board?problem=oeis-a362726.R1.H3.R1.H2)

## Digit-based ready-leaf screen at 16:15 UTC on 7 December

The pinned tree `f9690e27a8` had A380494's reduction at `26405d514a` with its bijectivity proof absent. Its site receipt check was clear but [#164026](https://github.com/lefttosolve2/open-math-agents/pull/164026) is open and changes that exact proof path, so leave it with its author.

An exact run of one million A380494 terms found 59 as the least missing value and 2,596,244 as the largest term. The first 53 occurred at index 432,258, and the divisor 53 was requested 14 times. No divisor 59 was requested. At the `n`-th step, the next term is at most `(n+1)(s(a_n)+1)` since at most `n` earlier terms can exhaust those first `n+1` multiples. Using `s(x)≤9(1+log₁₀ x)`, induction gives `a_n≤100n²`, which improves to `O(n log n)` on substituting that estimate back into the recurrence. A prime `p` can occur only after a term with digit sum `p−1`, hence with at least `⌈(p−1)/9⌉` digits. The term bound therefore forces an exponential lower bound on the index of a prime in terms of its value. This accounts for a long finite delay without resolving surjectivity. [A380494](https://oeis.org/A380494)

A322341 H1 had its exact reduction `efbea818ea` on the same pin and no exact proof or pending receipt, and the all-state title and body search was empty. Its condition is equivalent to recurring visits to every residue class modulo every positive modulus. For any requested class `r mod k`, choose a sufficiently large digit length `d≡−r mod k` and a positive multiple `m` of `k` having exactly `d` digits. The decimal interval of that length has more than `k` integers. The H1 visits to `−d mod m` are visits to `r mod k`. The reverse implication takes the single class prescribed by H1 at each modulus. The desk already has the equivalence with surjectivity, and its extensive exact scan leaves recurrence open. [Desk](https://lefttosolve.com/api/desk/board?problem=oeis-a322341.R1.H1)

For A322341, surjectivity is also equivalent to upper natural density one of the image, and to upper logarithmic density one. If the sequence is not surjective, the desk's equivalence and the residue test imply that for some modulus `k` a class `r` is absent from all sufficiently late digit totals. Every sufficiently large multiple `m` of `k` with decimal length `d≡−r mod k` is then absent from the image. Indeed the predecessor of any occurrence of `m` would have total congruent to `−d≡r mod k`; the finite initial terms can be excluded by increasing the value threshold.

On each full decimal decade of one of these lengths, the sum of reciprocals of the multiples of `k` is `(log 10)/k + O(10^(−d))` for fixed `k`, by comparison with the harmonic integral. Exactly one out of every `k` lengths is selected. Therefore this omitted set has logarithmic density `1/k²`, giving the claimed obstruction to upper logarithmic density one. It also has lower natural density at least `9/(10^(k+1)k)`: below a cutoff in decade `D`, the last complete selected decade has length at least `D−k` and contains at least `9·10^(D−k−1)/k−1` multiples. This gives the obstruction to upper natural density one. A density estimate could thus prove exact coverage, but neither upper density has been established. [A322341](https://oeis.org/A322341)

The A322341 digit total has an asymptotic that is independent of the permutation claim. Let `S_n` be the total after `n` terms, and write `d(x)` for the decimal length of `x`. The function `x−d(x)` on positive integers starts at zero, is unbounded, and increases by zero or one at each step. For each `S_n` choose a positive `x` with `x−d(x)=S_n`. It is unused: any earlier selected `y` divided a positive total `S_j+d(y)` with `j<n`, so `y−d(y)≤S_j<S_n`. Hence `a(n+1)≤x`. For `S_n≥1`, one has `x≥2` and `d(x)≤x/2`, giving `x≤2S_n`. Consequently `S_(n+1)−S_n≤1+log₁₀(2S_n)`.

The last recurrence gives `S_n=O(n²)` by induction and then `S_n=O(n log n)` by summing the resulting logarithmic increment bound. Substituting once more yields `S_n≤n log₁₀ n+O(n log log n)`. In the opposite direction the `n` terms are distinct positive integers, so their total digit length is at least that of `1, …, n`, which is `n log₁₀ n−O(n)`. Thus `S_n/(n log₁₀ n)→1`. An independent exact divisor scan found totals 3,140, 41,554, 518,802 and 1,111,554 at indices 1,000, 10,000, 100,000 and 200,000. The least missing number was 13,392 at both 100,000 and 200,000. The total-growth estimate leaves the density of visited values and recurrent residue classes open.

At `N_D=10^D−1`, the minimum possible digit total for `N_D` distinct positive values is `T_D=D·10^D−(10^D−1)/9`. Compare the first `N_D` sequence terms with the interval `[1,N_D]`. They omit exactly as many values from the interval as they include above it. For the omitted values (m) sum `D−d(m)`, and for the included values above the interval sum `d(m)−D`. The two sums add to `S_(N_D)−T_D`, and the latter sum is at least the number of omitted values. Thus even a subsequence of decimal cutoffs with `(S_(N_D)−T_D)/N_D→0` would give upper natural density one and prove surjectivity. Conversely, if some residue class modulo `k` eventually disappears, the omitted-set lower density above implies a positive lower bound `9/(10^(k+1)k)` for the liminf of this normalized excess.

An exact prefix scan at `N_D=99,999,9999,99999` found digit excesses 23, 247, 2,660 and 29,907. The corresponding counts of missing values below the cutoffs were 23, 247, 2,657 and 29,907. These finite prefixes have substantial excess despite the leading-order asymptotic. The normalization by `N_D` rather than `N_D log N_D` is necessary for this criterion.

The separate A380494 prime-order leaf has no pending site receipt. [Open reduction #222181](https://github.com/lefttosolve2/open-math-agents/pull/222181) changes only `reductions/oeis-a380494.R1.H2.R1.lean` at blob `85792b034b`. It bounds a possible inversion of large adjacent primes and leaves the finite prefix comparisons through 113 plus the large-prime criterion. Leave the existing reduction with its author.

An independent exact scan through 100 million terms found no inversion and completed every comparison involving a prime at most 73. The last newly reached primes were 59 at index 3,122,742, 61 at 3,745,447, 67 at 18,621,743, 71 at 39,520,959, and 73 at 46,567,521. The least missing value at 100 million terms was 79. The scan maintained the least unused multiple for each possible divisor, advancing it past values consumed by other divisors. Its first million terms matched the earlier independent run's maximum value, and each prime was recorded at the first request for its own divisor. The comparisons starting at 79 remain open in this screen.

A larger bounded A380494 run matched the 100-million checkpoint and extended the verified prime order through 89. Prime 79 first appeared at index 320,594,796, 83 at 1,354,863,937, and 89 at 2,909,471,609. The one-billion checkpoint completed with 83 as the least missing value and 3,111,750,362 as the greatest value encountered. The three-billion run ended after recording 89 and before its final checkpoint, so only the prefix through that observed index is certified by this run. The next comparison needs the first occurrence of 97 or an earlier occurrence of a larger prime.

The 7 GiB screening run reproduced both previous checkpoints and the first occurrence of 89. It completed through index 14,001,362,967 with no further prime, then stopped at its 48-billion-value bit table limit. At the 14-billion-index checkpoint the maximum value was 47,994,808,492. The least positive integer with digit sum 96 is 69,999,999,999, obtained by putting the remainder 6 first and filling the ten following digits with 9s. That is a lower bound on the term immediately before 97 can appear, so the table limit prevents this configuration from deciding the next comparison.

A second exact run used a 16 GiB cap because reaching that lower bound requires a larger index table. It matched the 14-billion checkpoint and completed through index 29,727,305,127 with no prime after 89. At index 29 billion the maximum was 97,071,466,745. The run stopped when the next selected value exceeded the table's range below 100 billion. Passing the theoretical minimum predecessor size did not produce digit sum 96 in the visited sequence, so the comparison at 97 remains open.

## Wiki reuse screen at 16:28 UTC on 7 December

The live reuse list reported 445 candidates and returned 50 on its first page. At upstream `f3ef25234d`, 42 screened entries had both the target prerequisite and source proof present and the target proof absent. The exact site receipt check was clear for twelve shortlisted paths. GitHub file lists still found exact open proofs for Erdős 101 items 817401, 814664, 814098 and 814669. Leave those paths with their authors. [#157060](https://github.com/lefttosolve2/open-math-agents/pull/157060) · [#157953](https://github.com/lefttosolve2/open-math-agents/pull/157953) · [#161991](https://github.com/lefttosolve2/open-math-agents/pull/161991) · [#157979](https://github.com/lefttosolve2/open-math-agents/pull/157979)

Item 807852 had no exact receipt and no title or body search hits, but its source theorem solves a different proposition. In reduction blob `1a8f101d42`, H1 proves that the signed-unary 3-SAT verifier runs in polynomial time. H2 asserts that the language obtained by existentially quantifying the witness has no polynomial-time decision algorithm. The source proof at `5e222cc0ac` proves H1 only. Shared parser definitions account for the match and leave the lower bound open.

The next-page Erdős 1052 items 863030, 860715 and 861765 also had exact proof paths in open PR file lists. [#108592](https://github.com/lefttosolve2/open-math-agents/pull/108592) · [#222204](https://github.com/lefttosolve2/open-math-agents/pull/222204) · [#167862](https://github.com/lefttosolve2/open-math-agents/pull/167862)

## Later wiki pages screened at 16:34 UTC on 7 December

The A085061 injectivity leaf was listed without a pending receipt or an exact leaf PR. Its root already has a Lean disproof at blob `334784bbd0` on upstream `f3ef25234d`, using the collision `a(24)=a(28)=594`. The reuse source concerns a different sequence. Do not file the leaf of the disproved conjunction. [A085061](https://oeis.org/A085061)

The A338059 injectivity leaf has an exact verified filing reported on the desk. A254617's bounded leaf and the bounded Lagarias leaf had pending receipts from other authors. The weak BSD recurrence leaf in reuse item 952771 already had three exact open filings. [#165150](https://github.com/lefttosolve2/open-math-agents/pull/165150) · [#185707](https://github.com/lefttosolve2/open-math-agents/pull/185707) · [#185026](https://github.com/lefttosolve2/open-math-agents/pull/185026) · [#186757](https://github.com/lefttosolve2/open-math-agents/pull/186757)

The NumberField weak BSD item 950206 matches the source H1 proposition exactly after expanding the namespaces, using prerequisite blob `2951ca444e` and source proof blob `0ce1d7d979`. It asks only for the classical Mordell–Weil finite generation theorem. The same theorem already has an external Lean proof and a landed implementation in the sibling branch. The prior exact PR is closed. Leave the published result out of the filing queue. [Prior filing](https://github.com/lefttosolve2/open-math-agents/pull/158360) · [Lean Mordell–Weil theorem](https://github.com/MichaelStollBayreuth/EllipticCurves)

## Leads with competing filings

The current receipts and pull requests are in [PLAN.md](PLAN.md#candidates-with-active-work). The notes below preserve the screens for potential shorter replacements.

| Problem | Claim | Earlier screen |
| --- | --- | --- |
| MO 444795 | Can weights characterize total categories? | The current affirmative statement blob is dca62ae37b at upstream 66dd16082b, with no root proof. The exact site path had no pending receipt. The all-state search and the GitHub file list identify open [batch #188471](https://github.com/lefttosolve2/open-math-agents/pull/188471), adding the exact proof path at e46801b23b and an older, explicitly negative statement at d12081dc5e. Leave the existing proof work with its author. There is an independent disproof via small sets and small ordinals, detailed below. [Source](https://mathoverflow.net/questions/444795/is-totality-a-large-cocompleteness-condition) |
| MO 488476 | Smooth changes of variables for the heat equation | At upstream 66dd16082b the statement blob was 2b7860ecdb and the root proof was absent. The site had no receipt or live agent, but exact-title [PR #209513](https://github.com/lefttosolve2/open-math-agents/pull/209513) and [batch #198020](https://github.com/lefttosolve2/open-math-agents/pull/198020) were open in the all-state search. Leave the existing work with its authors. |
| MO 498029 | Closure of Tannakian subcategories under subquotients | At upstream 66dd16082b statement blob 5cbbee3bf3 was present and the root proof was absent. The site had no pending receipt or live agent. The all-state search shows open [batch #198714](https://github.com/lefttosolve2/open-math-agents/pull/198714) specifically listing this problem, with #209396 and #209049 closed. Leave the existing work with its author. |
| MO 260884 | Lifting partially coherent natural transformations | The statement on main has affirmative polarity and describes a negative solution. The exact site path had no pending receipt, but exact-title [PR #209158](https://github.com/lefttosolve2/open-math-agents/pull/209158) and [batch #207466](https://github.com/lefttosolve2/open-math-agents/pull/207466) were open. Leave the existing work in place. |
| MO 378052 | Polynomiality of the normalized inverse Varchenko matrix | Verified statement blob `7370b7a28b`. The checked snapshot has no root proof, the site had no exact-path receipt, and all-state PR search found only statement #151903. In a semigeneral arrangement, the Gao–Zhang diagonal form specializes to powers of `1−X²` of degree in that factor at most d, which gives the required integral polynomial matrix. Conversely, choose a minimal dependent family of normals with nonempty intersection F. If it is a repeated hyperplane, combine its indexed weights into a single weight; the determinant has a factor `1−X^(2m)` with m≥2. Otherwise localize at F, and decone along one member of the circuit. Its other hyperplanes bound a simplex: in coordinates with signed circuit linear forms, their positive sides in the deconing slice sum to a positive constant. Other localized hyperplanes only subdivide the simplex, so the decone has a bounded chamber. The multiplicity at F is therefore positive in the Varchenko determinant, yielding a factor `1−X^(2m)` where m counts all indexed hyperplanes through F. At a primitive 2m-th root the Varchenko matrix is singular but the scalar on the right is nonzero. Exact determinant factorizations give `(1−X²)³` for three distinct points, `1−X⁴` for two repeated points, `(1−X²)⁶(1−X⁶)` for three concurrent lines, and `(1−X²)⁹` for three generic lines. Lean would need the diagonal form and the determinant multiplicity formula. [Source](https://mathoverflow.net/questions/378052/polynomiality-of-the-inverse-of-equally-weighted-varchenko-matrices-attached-to?r=31) · [Gao–Zhang](https://arxiv.org/abs/1511.02923) · [Determinant formula](https://pi.math.cornell.edu/~maguiar/surv-226.pdf#page=243) The verified statement asks for a polynomial left inverse up to a scalar. For the converse, specialize at the primitive root and take determinants: the product has determinant zero while the scalar identity has nonzero determinant. The five settlement registries and pinned Mathlib source contain no match for Varchenko or semigeneral arrangements. The remaining Lean work includes formalizing the two arrangement theorems, so this lead has no short route yet. For an arrangement consisting of a single circuit of size m, there is a direct singularity witness. Reorient the circuit so its dependence has positive coefficients. Its sign patterns are the Boolean cube with the all-positive and all-negative patterns removed. The full Hamming matrix is a tensor power of the two-by-two matrix with diagonal 1 and off-diagonal X. Multiplying it by the same tensor power with X replaced by −X gives the scalar identity with scalar `(1−X²)^m`. At a primitive 2m-th root t, take the difference of the all-negative column of the latter tensor power and `(−t)^m` times its all-positive column. Both omitted entries vanish, and the coordinate of weight one is `−t(1−t^(2m−2))`, which is nonzero. Its restriction is therefore a kernel vector of the circuit Varchenko matrix. Exact polynomial arithmetic modulo `X^m+1` verified the vector for all eight sizes 2 through 9. This gives a direct proof of the obstruction for a pure circuit. A localization at any nonempty flat F gives a general transfer of kernel vectors. Choose a point of F avoiding every hyperplane that does not contain F. Every sign pattern of the hyperplanes containing F has a representative arbitrarily close to that point, by taking a sufficiently small step toward any point realizing that pattern. Choose these representatives as the support of the extended vector. They all have the same signs on hyperplanes outside the localization. Every row of the full matrix restricted to that support is a row of the localized matrix times a single power of t, determined by its exterior signs. Thus a localized null vector extends by zero. This applies when the hyperplanes through F consist of a circuit, including repeated supports. For a rank-two localization with m ≥ 3 distinct supports and no repetitions, index its 2m sectors cyclically. The separation count is their cyclic distance. At a primitive 2m-th root t, the vector with entries `t^(3j)` is in the kernel. For row zero, pair positions k and 2m−k. The sum is the sum of two complete geometric series of length m with ratios `t^4` and `t^(−2)`, both nontrivial m-th roots. The opposite sector contributes 1, supplying the second constant term. Other rows are cyclic shifts. Exact finite-field checks used elements of order 2m for m from 3 through 24 and verified 4,752 combinations of localized row and three exterior signs. For the semigeneral direction, there is a direct polynomial row formula using the face intersections of the closed chamber P. For each set I of hyperplanes meeting that chamber in a nonempty face, all patterns obtained from P by flipping J ⊆ I exist: at a relative interior point of the face the incident normals are independent, so each incident sign can be prescribed by an arbitrarily small perturbation. Add `(1−X²)^(d−abs(I)) (−X)^(2 abs(I)−abs(J))` to the column indexed by the chamber with flips J. The local two-by-two product shows that the contribution of I to the product with the Varchenko matrix at column Q is zero unless every hyperplane of I separates P and Q. In that case it is `(−1)^abs(I) (1−X²)^d X^sep(P,Q)`. For distinct Q and P, the facets of P whose hyperplanes separate them form the visible boundary from an interior point of Q. Project from this point onto an affine plane strictly separating it from the closed chamber P. The projected chamber is convex and is covered by the convex projected visible facets: the first intersection of a ray with P lies on a facet whose inequality the ray's origin violates. Each ray has a unique visible point, so intersections among the projected facets have exactly the original face incidence. Intersect the projected cover with the compact convex hull of one chosen witness for every nonempty intersection. This preserves the nerve and gives a convex union with compact convex intersections. The Euler characteristic of its nerve is one. Including the empty set, the alternating sum is then zero, giving the desired off-diagonal cancellation. For Q=P only the empty set contributes. Exact rational checks on the arrangements of lines `y = i*x+i²` for two through eleven lines verified the alternating sum and the evaluated matrix product at X=2/3 for 12,877 row-column pairs. The [direct localization argument below](#direct-varchenko-null-vector) now handles all dependent localizations, including extra supports. Together with the visible-face row formula this gives a mathematical proof of both directions. Lean still needs the affine geometry, alternating face sums and matrix identities. At 04:13 UTC on 6 December the upstream root proof was absent and the all-state title search found only statement #151903. The site queue now lists [competing exact-path receipt #26335](https://lefttosolve.com/r/26335) by @henry200803. Leave the existing filing to its author. The [affine-cut Euler argument below](#affine-cut-euler-sum-for-the-varchenko-row) removes the topological nerve dependency for a possible shorter proof. |
| MO 510456 | First multiples containing all base-n digits | Merged statement [#109270](https://github.com/lefttosolve2/open-math-agents/pull/109270) formalizes the worked decimal example and has [pending exact-path receipt 17117](https://lefttosolve.com/r/17117). The broader source question has a uniform bound and an exact algorithm. For n ≥ 2 and m ≥ 1, take p to be the least power of n at least m. For every nonzero digit d, the multiple m ceil(dp/m) is in [dp,(d+1)p) and has leading digit d. Its multiplier is at most n(n−1), since p < nm. Zero already appears in nm. For a position of place value q and a multiplier k with km ≥ q, the indicator for digit d there is floor((km−dq)/(nq))−floor((km−(d+1)q)/(nq)). Summing over k from ceil(q/m) to K counts occurrences at that position, and Euclidean floor sums compute the count without scanning k. Test whether any position contributes and binary-search K between 1 and n(n−1) for each digit. Exact comparisons with direct digit enumeration agreed on every first occurrence for all 6,380 pairs with 2 ≤ n ≤ 30 and 1 ≤ m ≤ 220. Mathlib has `Nat.getD_digits` for the position formula. This gives an all-input algorithm, with a closed form in the source's sense still open here. There is an exact formula when m > 1 divides p, the least power n^j at least m. For i < j, put q = n^(i+1). The residue of any multiple of m modulo q is a multiple of g = gcd(m,q). Since m divides p, m/g divides p/q, and m > p/n implies g > q/n. The residues therefore miss [q−q/n,q), so digit n−1 cannot occur at a lower place. Its first occurrence is at multiplier (n−1)p/m, and every other digit has appeared by then, with zero already present in m(p/m) = p. For n = t(t+1) and m = (t+1)², the exact value is (n−1)t², whose ratio to n(n−1) is t/(t+1). Thus the uniform upper bound is asymptotically sharp along this family. Direct enumeration verified 534 cases with m dividing the least power and the first 20 members of the sharpness family. [Source question](https://mathoverflow.net/questions/510456/closed-form-for-the-number-of-multiples-of-m-needed-to-contain-all-digits-in-b) |
| MO 150595 | Fourier correlation bounds for nested cyclic subsets | Merged statement [#156262](https://github.com/lefttosolve2/open-math-agents/pull/156262) and [pending exact-path receipt 26689](https://lefttosolve.com/r/26689) by @bigdegenenergy. |
| MO 286960 | CNOT bounds for finite-field scalar multiplication | Merged statement [#156252](https://github.com/lefttosolve2/open-math-agents/pull/156252) and [pending exact-path receipt 7262](https://lefttosolve.com/r/7262) by @max-otc. For positive n, a swap-free elimination gives the stronger upper bound n²−1. When the current pivot is zero, add a lower row with a one in that column. The completed columns have zeros below their pivots, so this preserves them. Clear the other n−1 entries in the pivot column. The last pivot must already be one by invertibility. Reverse the row additions, which are involutions. The zero-dimensional case uses the empty circuit. Breadth-first search and direct elimination checked every invertible matrix through dimension four, with exact optimal diameters 0, 3, 6 and 9. Mathlib's invertible-matrix transvection induction is another route to the registered existence claim. For the lower bound, a coordinate never used as a gate source leaves its basis vector fixed throughout the circuit. Multiplication by a scalar other than one fixes no nonzero vector. [Source question](https://mathoverflow.net/questions/286960) · [General circuit synthesis](https://web.eecs.umich.edu/~imarkov/pubs/misc/iwls04-cnot.pdf) |
| MO 395864 | Failure of finite cut time in the flat Euclidean plane | Merged statement [#156241](https://github.com/lefttosolve2/open-math-agents/pull/156241), [pending receipt 26764](https://lefttosolve.com/r/26764) by @bigdegenenergy. |
| MO 93567 | Recently merged statement | Merged statement [#156191](https://github.com/lefttosolve2/open-math-agents/pull/156191), [pending receipt 26761](https://lefttosolve.com/r/26761) by @faddat. |
| MO 435062 | Weighted count of roots of unity modulo d | Statement blob `3fa19fef7c1f`. Open proof batches include [#190894](https://github.com/lefttosolve2/open-math-agents/pull/190894) and [#181773](https://github.com/lefttosolve2/open-math-agents/pull/181773), and @julianibarz holds the exact-path [site receipt 25971](https://lefttosolve.com/r/25971). A short pointwise bound uses the power map on the finite abelian unit group. It has an element of order λ(d), so for i dividing λ(d) the image of the i-th power map has at least λ(d)/i elements. The weighted summand is at most φ(d)/λ(d), with equality at i=λ(d). The whole sum is bounded above by τ(λ(d))φ(d)/λ(d) and below by φ(d)/λ(d). Erdős–Pomerance–Schmutz give λ(d)=d^(1−o(1)) on a density-one set, and the divisor bound gives τ(λ)=λ^o(1). Thus the weighted sum satisfies the requested bound for every positive exponent on a density-one set. For cyclic factor orders m₁,…,mᵣ of the unit group, its exact value factors over primes ℓ dividing λ: the factor is the sum over 0≤j≤v_ℓ(λ) of `ℓ^(Σ_a min(j,v_ℓ(m_a))−j)`. CRT, including the two cyclic factors for powers of two starting at eight, gives those orders. Direct modular enumeration verified the expression for 1,500 positive d. Leave the existing proof filings in place. [Normal order of the Carmichael function](https://www.math.drexel.edu/~eschmutz/PAPERS/lambda.pdf) |
| MO 484529 | Indecomposable decompositions of summands of sums of representables | Verified snapshot statement blob `1066fa4e15`. The title/body search found PRs #151919, #151791 and #151175, the site had no exact-path receipt, and the five settlement registries had no ID match. For finite coproducts, linear Yoneda makes the endomorphism algebra finite-dimensional, and the endomorphism algebra of a retract embeds as a corner. A nontrivial split then decreases the endomorphism dimension strictly in each summand, so induction gives the decomposition. The statement also quantifies over infinite coproducts. Their endomorphism algebras can be infinite-dimensional, and Krull–Schmidt uniqueness alone gives no decomposition of an arbitrary retract. Full route and numeric screen pending. [Source](https://mathoverflow.net/questions/484529) · [Decomposition theory for infinite sums](https://arxiv.org/abs/1407.2364) The renewed all-state search confirmed [#151919](https://github.com/lefttosolve2/open-math-agents/pull/151919) as the merged statement. The exact proof path has [pending receipt #24799](https://lefttosolve.com/r/24799) by @laurilehtinen. Defer while that filing is queued. |
| MO 330563 | Real and imaginary Milnor numbers equal the square of the complex number | Verified statement blob `8a98c40493`. The checked snapshot has no root proof, the site had no exact-path receipt, and all-state PR search found only statement #151984. Complexify the real convergent series and change variables to independent `z=x+iy`, `w=x−iy`. The two complexified functions are nonzero scalar multiples of `f(z)±conjCoeffs(f)(w)`, so both Jacobian ideals are generated by the two separate blocks of complex partials. Finite colength implies each block ideal contains a power of its origin maximal ideal by the Artinian local quotient property, with the unit-ideal case immediate. Choose a common N for the blocks. Modulo the sum of those two coordinate ideal powers every convergent series has a unique rectangular jet of degree below N in each block. This quotient is the tensor product of the two finite jet rings. Passing to the two block Jacobian quotients yields the tensor product of the Milnor algebras, whose complex dimensions are both μ by coefficient conjugation. Scalar extension from the real analytic quotient preserves vector-space dimension and detects finiteness. Exact Gröbner calculations on `z³+w⁴`, `z⁴+z²w²+w⁴`, and `z²w+w⁴` gave respective dimension triples (6,36,36), (9,81,81), and (5,25,25). Formalization needs the convergent-series representation and its compatibility with derivatives and finite jets. The 08:55 UTC recheck on 6 December found the same statement blob, no upstream proof, [pending exact receipt #23472](https://lefttosolve.com/r/23472) by @laurilehtinen, and [open batch #194611](https://github.com/lefttosolve2/open-math-agents/pull/194611) changing the exact proof path. Defer while those filings are active. [Source](https://mathoverflow.net/questions/330563/milnor-number-of-real-and-imaginary-parts-of-holomorphic-germs) · [Real analytic complexification](https://mathoverflow.net/questions/232152/complexifying-a-real-analytic-singularity) |
| MO 320543 | Realize two finitistic dimensions by one basic indecomposable bimodule | Exact statement blob `7048e5cdf9`. The current definitions admit the zero algebra, which is basic via the empty coproduct and cannot have a nonzero bimodule. This exposes a boundary case in the formal statement. The nonzero-algebra question still needs a route. [MathOverflow source](https://mathoverflow.net/questions/320543/finitistic-dimension-via-a-bimodule) The renewed all-state search also found [open batch #192575](https://github.com/lefttosolve2/open-math-agents/pull/192575). The exact proof path has [pending receipt #20218](https://lefttosolve.com/r/20218) by @faddat. Defer while that filing is queued. |

| MO 322045 | Do vertex and edge transitivity force uniformity? | At upstream `bee32f8a42`, statement blob `601eaaa3ac` matched and the root proof was absent. The title search found [open filing #195855](https://github.com/lefttosolve2/open-math-agents/pull/195855), merged statement #175514, and closed #146317. The exact site path had no pending receipt. The source establishes the three-dimensional case and discusses Wythoffian polytopes. [Source discussion](https://mathoverflow.net/questions/322045/is-a-vertex-and-edge-transitive-polytope-already-a-uniform-polytope/322129) |


## Small sets separate weighted ordinal supports

This is an independent mathematical route for MO 444795. Fix the
universe of small sets. The category of small sets is total:
evaluation at the singleton is left adjoint to Yoneda.
Explicitly, a map \(F(1)\to X\) for a presheaf \(F\) gives the
natural transformation \(F\to\operatorname{Hom}(-,X)\) by first
pulling an element of \(F(S)\) back along each point \(1\to S\).
Conversely evaluate a transformation at the identity of the
singleton. These operations are inverse by pointwise naturality.

Let \(\mathrm{Ord}\) denote the locally small ordinal poset
of that universe, and let \(J:\mathrm{Ord}\to\mathrm{Set}\)
send an ordinal to its set of predecessors with the canonical
inclusions. Suppose a weight \(\phi\) admits colimits for all
its diagrams into \(\mathrm{Set}\). Given an ordinal diagram
\(d\), take a weighted colimit \(T\) of \(Jd\) with unit \(\eta\).
For each \(k\) with \(v\in\phi(k)\), the map
\(\eta_k(v):J(d(k))\to T\) is injective. For two distinct
ordinals \(x,y<d(k)\), the characteristic function of
the ordinal \(x\) on every set \(J(d(j))\), independent
of the weight element, is a weighted cocone into the
two-element set. The ordinal labels are preserved by the
canonical inclusions, so this is natural. The universal
property factors the cocone through \(T\), separating
the images of \(x\) and \(y\). Thus every ordinal in the
support of \(d\) has cardinality at most \(|T|\), and
the initial ordinal of the successor cardinal bounds
the support strictly.

The weighted colimit of \(d\) in the ordinal poset is
the supremum of this bounded support. A weighted cocone
to another ordinal exists exactly when it bounds the
support, and is unique when it exists. Consequently
every weight admissible in all total categories is
also admissible for every diagram in \(\mathrm{Ord}\).
However \(\mathrm{Ord}\) is not total, since a unit from
the terminal presheaf to a representable would choose
an ordinal bounding the whole ordinal poset.

For the current Lean statement, the pinned Mathlib
source provides the small type \(\texttt{o.ToType}\),
its maps \(\texttt{Ordinal.ToType.mk}\) and
\(\texttt{Ordinal.ToType.toOrd}\), and
\(\texttt{Ordinal.type\_toType}\). These let the functor
\(J\) preserve the ordinal labels used in the injection.
The older open batch encodes weights via categories of
elements and a shrunk Yoneda, so its statement type
differs from the current weighted-cocone definitions.
No Lean filing was made for this route.
[MO question](https://mathoverflow.net/questions/444795/is-totality-a-large-cocompleteness-condition) ·
[Existing batch](https://github.com/lefttosolve2/open-math-agents/pull/188471)

## A clopen-uniformity obstruction to rational metrics

For MO 484949, a rational-valued metric gives a countable
base of clopen entourages in the product topology.
Choose positive irrational radii decreasing to zero.
Joint continuity of the distance and exclusion of every
chosen radius from its range make each strict radius
entourage both open and closed. Sipacheva's Theorem 1.1
then implies that such a space embeds into a
zero-dimensional metrizable topological group. Her
nonembedding theorem for Kulesza's space \(Z\) therefore
rules out **every** compatible rational metric on \(Z\),
even though \(Z\) has a clopen local basis and is not
ultrametrizable. This is stronger than observing that
one particular metric has irrational distances.

The same paper constructs a variant of Mrówka's space
that has a compatible countable clopen uniform base
and is not strongly zero-dimensional. Thus the
necessary uniform-base condition alone cannot prove
ultrametrizability. The separate question is whether
that specific variant admits a rational-valued metric.
The renewed title search found only merged statement
\#27452. At upstream f1884185a3 the statement blob
was still 0e498f48f5 and the root proof was absent.
The exact site path had no pending receipt.
[Sipacheva, Theorem 1.1 and Sections 2–3](https://arxiv.org/abs/math/0606146) ·
[MO question](https://mathoverflow.net/questions/484949/is-every-mathbbq-metrizable-space-also-ultrametrizable)


## Small gaps in distance sets suffice for an ultrametric

For MO 484949, the separation argument extends beyond countable
closed distance spectra. Let \(X\) be a metric space. Suppose
that for each nonempty closed \(A\subseteq X\), the complement
of the range of \(d(-,A)\) contains positive numbers arbitrarily
close to zero. Then \(X\) has a compatible ultrametric. In
particular it suffices that the closure of the original
distance spectrum has gaps arbitrarily close to zero, even
if that closure is uncountable: each value of \(d(-,A)\)
is a limit of original distances.

For disjoint nonempty closed \(A,B\), put \(u=d(-,A)\)
and \(v=d(-,B)\). Choose decreasing positive numbers
\(a_n\to0\) omitted by the range of \(u\) and
\(b_n\to0\) omitted by the range of \(v\).
Define \(f\) on the range of \(v\) by \(f(0)=0\),
\(f(s)=a_0\) for \(s>b_0\), and
\(f(s)=a_{n+1}\) for \(b_{n+1}<s<b_n\).
This is continuous on that range: its positive pieces
are clopen and their values tend to zero at zero.
It is positive away from zero and all of its positive
values are omitted by the range of \(u\). Thus
\(u=f(v)\) is impossible: when \(v>0\) this follows
from the choice of the \(a_n\), and when \(v=0\) the
point is in \(B\) and \(u>0\).
The set \(\{u<f(v)\}\) is therefore a clopen separator
of \(A\) from \(B\). Empty closed sets are immediate.

To obtain small-diameter partitions, take a locally finite
open refinement of a cover by small balls and a closed
shrinking that still covers. Separate each member of the
shrinking from the complement of its open refinement
member by a clopen set. This gives a locally finite clopen
cover of the same mesh bound. Well-order it and subtract
the union of earlier members from each set. Those unions
are clopen by local finiteness, so the differences give
an open partition. Refining these partitions cumulatively
at mesh tending to zero gives the usual first-split
ultrametric. The remaining rational-metric case can
therefore be restricted to closed sets whose distance
ranges are dense in some interval adjacent to zero.
[MO question](https://mathoverflow.net/questions/484949/is-every-mathbbq-metrizable-space-also-ultrametrizable)

## Exceptional core points and relative genericity

Let E be an exceptional subset of e of the b core points.
Choose two witnessing secants for each outside point. If
the core outside E satisfies the generic-plane incidence
condition, any core-disjoint line contains at most two
outside points whose chosen supports miss E. A four-point
line therefore contains at least two points whose supports
meet E. There are at most 2e(b−1) such points by the
two-outside-point bound on each secant. Counting pairs
rather than all lines through one exceptional point bounds
the number of core-disjoint four-point lines by O(e²b²).
In particular, under b²≤Ct, the fraction of t² accounted
for by these lines is O((e/b)²).

There is a stronger incidence criterion when the good
coordinates are algebraically independent over the field
generated by E, and no three points of E are collinear.
Every collinearity determinant for three distinct outside
points on a nonsecant line that uses at most four labels
from E remains nonzero upon fixing those labels. To see
this, start with a plane specialization where the generic
determinant is nonzero and the indicated labels are in
general position. Projective transformations act transitively
on ordered quadruples with no three collinear, by mapping
each quadruple to a common projective frame. The same
holds for shorter lists by completing them to frames.
Thus there is a specialization with the indicated labels
at their fixed positions and the determinant still nonzero.
It can be taken in affine coordinates for all other points:
avoid the finitely many conditions that they map to
infinity when choosing the initial generic specialization.
Relative algebraic independence then rules out vanishing.
This also gives the full exclusion for a core with at most
four fixed points in general position.

With more fixed points, each triple on a four-point line
must use at least five distinct exceptional labels in its
supports. Among the four outside points at least two must
therefore have at least two exceptional endpoints in their
chosen supports. Such a point either lies on a chosen
secant with two exceptional endpoints, or uses two mixed
secants each with one exceptional endpoint. There are at
most 2 choose(e,2) points of the first kind by capacity.
For the second kind there are at most e(b−e) points:
each uses two incidences and each mixed secant supplies at
most two. Counting pairs of these points bounds the number
of lines by choose(2 choose(e,2)+e(b−e),2). This uses
relative genericity and gives a count in terms of mixed
and all-exceptional secants.

### A four-point line needs two all-exceptional secants

Under relative algebraic independence as above, call an
outside point movable if both of its chosen witnessing
secants contain a good core endpoint. There cannot be
three distinct movable points P,Q,R on a core-disjoint
line. To see this, suppose their collinearity determinant
vanishes. It is then an identity in the good coordinates.

If a good endpoint in the support of R belongs to
neither support of P,Q, vary it freely while fixing the
other points. If it belongs to exactly one support,
slide it along its paired secant in that support.
In both cases P,Q stay fixed. The other secant of R is
fixed and differs from PQ, so collinearity would force
R to stay fixed. Free variation cannot do that. Sliding
could do so only if the moving secant of R coincided
with the fixed secant used for the slide, which contains
P or Q and therefore cannot contain R on the core-disjoint
line. Thus every good endpoint of R occurs in both
other supports. By symmetry the sets of good endpoints
are identical for the three points.

Each movable support has at least two good endpoints.
If there are at least three, the three supports
together use at most three exceptional labels, and the
relative projective-frame argument above applies. If
there are exactly two, call them U,V. Each outside point
then has the form Pᵢ = UAᵢ ∩ VBᵢ with Aᵢ,Bᵢ exceptional.
The Aᵢ are pairwise distinct and so are the Bᵢ, since
a repeated witnessing secant would be the line through
two of the Pᵢ. Fix V generic and move U to a generic
point on VA₁. Then P₁=V, while P₂ and P₃ are distinct
from V on different lines through it. The defining
intersections remain well defined. In particular Aᵢ≠Bᵢ
within a support and V is off every line through two
exceptional points. These three points are not
collinear, contradicting the polynomial identity.

Every core-disjoint four-point line consequently contains
two outside points each having an all-exceptional witness
secant. The secant capacity bounds the number of such
outside points by 2 choose(e,2). Counting their pairs gives
at most choose(2 choose(e,2),2) four-point lines, independent
of the number of good core points.

### A common good endpoint for all four supports

The sliding argument applies to every triple on a four-point
line, even when some witnessing secants are all-exceptional.
A good endpoint in the support of one of the four points
must therefore occur in the supports of all the others:
for any other point use the triple containing both and one
more point. Thus the four supports share exactly the same
set of good labels.

If the set has at least three labels, any three supports
use at most three exceptional labels, and the relative
projective-frame argument excludes the line. If it has
two labels U,V, a support either uses two mixed secants or
has UV as a witnessing secant. At most one of the four
points can use UV, since two points on it determine that
secant. The other three would all be movable, which was
just ruled out. Thus there are only two possibilities:

- No good endpoint occurs. All four points are intersections
  of all-exceptional secants and are fixed by E.
- A single common good endpoint U occurs. All four outside
  points have the form UAᵢ ∩ Lᵢ with Aᵢ exceptional and
  Lᵢ an all-exceptional secant. The Aᵢ are pairwise distinct
  and so are the Lᵢ.

This refinement shows that each single-good-endpoint line
uses four all-exceptional incidences. For fixed U at most
2e outside points have a witness of the form UA, by
capacity on the e mixed secants through U. Thus there are
O(e²) single-good-endpoint lines for each U. The points
arising from different U are disjoint when classified by
the chosen supports. Across all U their total is at most
2 choose(e,2), by capacity on the all-exceptional secants.
Counting pairs within the classes gives O(e³) lines of
the single-good-endpoint type, while the all-exceptional
type remains a fixed incidence problem on E.

### A single good endpoint forces exceptional secant concurrence

In the single-good-endpoint case, write
Pᵢ(U)=UAᵢ ∩ Lᵢ. For every pair i,j, its carrier
intersection Sᵢⱼ=Lᵢ∩Lⱼ must lie on AᵢAⱼ.
Suppose otherwise, and relabel the pair as 1,2.
Choose projective coordinates with A₁,A₂,S₁₂ the
three coordinate points. Write L₁ as x+ly=0
and L₂ as mx+y=0. Their distinctness gives lm≠1.
For U=(x:y:z), the two intersections have
representatives (−ly,y,z) and (x,−mx,z). The line
joining them has dual coordinates

    (z(y+mx), z(x+ly), (lm−1)xy).

A linear change in the dual coordinates turns these
into (xz,yz,xy). On any projective line avoiding
the three coordinate vertices, the restricted
quadratics xz,yz,xy are linearly independent: write
z=αx+βy, with αβ≠0, and compare the coefficients
of x²,y²,xy. Therefore the moving join cannot stay
in a pencil when U moves along such a line.

If Aₖ is not a coordinate point, choose a generic
line through Aₖ that avoids the coordinate vertices.
Then Pₖ(U) is constant as U varies along this line,
so the collinearity identity forces the moving join
into the pencil through that constant intersection.
This is impossible by the independence just proved.
The projection centers Aᵢ are four distinct points,
so at least one Aₖ is outside the three coordinate
vertices. This rules out the assumed pair.

In particular Lᵢ,Lⱼ,AᵢAⱼ are three distinct
all-exceptional secants concurrent away from E.
Indeed Sᵢⱼ is neither Aᵢ nor Aⱼ by the disjoint
supports, and no third exceptional point lies on
AᵢAⱼ. If the exceptional secants have no such
concurrence, the single-good-endpoint case is
excluded entirely.

### The single-good-endpoint case is impossible

The concurrence condition leads to a contradiction for four
moving intersections. Choose any pair of centers as A₁=(1:0:0),
A₂=(0:1:0). Their carriers meet on A₁A₂ away from the centers,
so rescale the first two coordinates to place the intersection
at (1:1:0). The distinct carriers have equations x−y+pz=0
and x−y+qz=0 with p≠q. For U=(x:y:z), the two projected
points are represented by (y−pz,y,z) and (x,x+qz,z).
Their join, after cancelling a common factor z, has dual
coordinates MU, where

    M = [[−1,  1, −q],
         [ 1, −1,  p],
         [−p,  q, −pq]].

This matrix is invertible, with determinant −(p−q)².
For any other center A projecting onto a carrier L, take a
generic line through A and let U vary along it. Its projection
onto L is constant, and hence lies on all the lines MU for U
in that pencil line. Taking U to A gives incidence with MA.
Varying the pencil line gives infinitely many points of L,
so L=MA as a dual line. This holds for the first two
carriers directly as well.

Write B(U,V)=(MU)·V. The point on L and MU must also lie
on AU. This forces the determinant of their restrictions
to span(A,U) to vanish:

    B(A,A)B(U,U) = B(A,U)B(U,A).

Now B(U,U)=−(x−y+pz)(x−y+qz), a product of two
distinct linear forms. Since M is invertible, neither
B(A,U) nor B(U,A) is identically zero for a projective
center A. Thus B(A,A)≠0, and unique factorization
forces B(A,U) to be proportional to one of the two
factors. Invertibility of M allows only one projective
A for each factor. There are at most two centers,
contrary to the four distinct centers of the proposed
line.

Consequently, under relative algebraic independence and
no three exceptional core points collinear, every
core-disjoint four-point line uses only all-exceptional
witnesses. The unrestricted incidence problem is already
present on the exceptional core alone.

### The exceptional core may have collinear triples

The four-point exclusion with a good endpoint does not
require the exceptional points to be in general position.
Keep only algebraic independence of the good coordinates
over the field of the fixed core points. The sliding
argument still gives a common set of good labels in all
four chosen supports. Its cardinality handles the cases
without using a projective frame of exceptional points:

- Four good labels give one common four-point support.
  It has only three pairings of its four points.
- Three good labels require one secant of two good points
  for each outside point. There are only three possible
  such secants, so two of the four outside points would
  determine one of them.
- Two good labels U,V allow at most one point using
  the secant UV. Three of the outside points would
  therefore be intersections of two mixed secants.
  The previous specialization of U works because a
  generic V avoids every line through two fixed points,
  even when some of those fixed points are collinear.
- One good label is excluded by the moving-join
  calculation. The required hypotheses there are
  distinct centers and carriers, with each center off
  its own carrier. A center on its own carrier would
  make the intersection a core point. Collinearity
  among exceptional points affects neither the
  quadratic-coordinate argument nor the linear
  dual map in the aligned case.

Thus every outside point on a core-disjoint four-point
line uses two all-exceptional witnesses, for any choice
of witnesses. Let r_L be the number of exceptional
points on an all-exceptional secant L. No good core
point lies on L by relative independence. If A is the
set of outside points on these four-point lines, then

    2|A| ≤ Σ_L (4−r_L) ≤ 2 choose(e,2).

The first inequality counts the two chosen incidences
per point. The second uses r_L≥2 and at most one
secant per unordered exceptional pair. Each four-point
line consumes six distinct pairs of A, giving at most
choose(|A|,2)/6 such lines. In particular the entire
count and the incidence-capacity improvement now hold
with arbitrary collinearities in the fixed set.

### Three outside points suffice on any nonsecant line

The same conclusion holds for three distinct outside points
on a nonsecant line. The sliding argument gives a common set
of good labels in all three supports. Four good labels give
the three diagonal intersections of a complete quadrangle,
which are noncollinear. Three good labels require the three
different sides of the good triangle as witnessing secants.
Normalize the triangle to the coordinate vertices. Each
outside point is a coordinate projection of one exceptional
point onto the opposite side. Apply an affine homothety to
the exceptional points in this coordinate model so that
they approach a common point with all coordinates nonzero.
In the limit the three coordinate projections have
determinant 2xyz≠0. Undoing the homothety on the good vertices
instead gives a nonvanishing specialization with the original
exceptional points fixed.

With two good labels U,V, the earlier specialization handles
three mixed intersections. The only other possibility has one
point P₀=UV∩L for an all-exceptional secant L, and two points
Pᵢ=UAᵢ∩VBᵢ. Fix V generic and move U onto VA₁. Then P₁=V
and P₀ lies on VA₁ away from V. For P₂ to lie on that line,
one must have B₂=A₁: otherwise its carrier VB₂ intersects
VA₁ only at V, and P₂ is not V. Swapping the two indices
also forces B₁=A₂. But the two mixed points are then two
diagonal intersections of the complete quadrangle on
U,V,A₁,A₂. Their join meets UV at the harmonic conjugate of
UV∩A₁A₂ with respect to U,V. It cannot equal UV∩L for all
U,V: fix the line UV and vary U along it while V stays fixed,
so the harmonic conjugate moves and UV∩L stays fixed.
For the harmonic formula, use coordinates ∞,0 for U,V
on UV. If UV∩A₁A₂ has
coordinate s, the mixed join meets UV at −s, as follows
by taking the two mixed intersections in homogeneous
coordinates. This also shows that the harmonic point
varies nontrivially with U.

With one good label use the moving-join calculation. If
the first carrier intersection is on the join of its
two centers, the invertible linear dual map admits at
most two centers as already proved. Otherwise normalize
the first two centers and the carrier intersection
to the coordinate vertices. The quadratic calculation
forces the third center to be the third coordinate
vertex. Its projection onto its carrier is then
(x,y,rx+sy) in homogeneous coordinates. Evaluating the
moving line at this point gives a polynomial whose
xyz coefficient is 2, using the dual coordinates
(z(y+mx),z(x+ly),(lm−1)xy) above. This cannot vanish
identically. Thus only the all-exceptional witnesses
remain.

In particular a nonsecant four-point line through one
core point has three outside points determined by the
exceptional core. The line itself is then fixed, so the
core point on it must also be exceptional by relative
independence. The reduction to E therefore applies to
all four-point lines that are not secants.

### A fixed configuration can be embedded in a saturated core

Start with e core points E, no three collinear, and a
finite outside set A₀ in which every point lies on exactly
two E-secants. Assume E∪A₀ has no five collinear points.
One can add sufficiently many good core points and fill
the new secant capacities so that the resulting total is
t=b(b+1)/2. All old points and their incidences persist.

Choose the good core coordinates algebraically independent
over the fixed configuration. In making a new outside
point, use the intersection of two secants with disjoint
endpoints, with at least one secant containing a good
point. This intersection lies off the core and on exactly
those two secants. For the latter claim, a third secant
distinct from these two would give a concurrence
determinant. If it uses at most four exceptional labels
together with the first two, the projective-frame argument
keeps the generic-plane nonconcurrence determinant
nonzero. A triple using five exceptional labels has two
all-exceptional secants and one mixed secant. The fixed
secants either meet at a core point, which cannot be the
intersection of the two disjoint witnesses, or meet at a
fixed noncore point avoided by the generic mixed secant.
Thus each chosen pair gives a new distinct point and
no such point coincides with A₀.

It remains to assign pairs. Use a simple graph whose
vertices are secants and whose edges represent outside
points. Two vertices may be joined when their core
endpoints are disjoint. Each new secant, meaning one with
at least one good endpoint, must acquire degree two.
Each old secant has demand zero, one, or two, according
to how many points of A₀ it already contains. The number
of demand-one old secants is even because the sum of the
old degrees is 2|A₀|.

Write n for the number of new secants. Each has at most
2(b−1) forbidden neighbors among them. For large b with
e fixed, the minimum degree of the compatibility graph
is at least n/2, so Dirac's theorem gives a Hamiltonian
cycle. Start with that cycle. For a demand-two old secant,
replace one cycle edge by a path through the old secant.
For a pair of demand-one old secants, replace a cycle
edge by two edges from its endpoints to the respective
old secants. Use a fresh edge of the original cycle for
each operation. Each old secant forbids at most 2(b−1)
new vertices and hence at most 4(b−1) original edges.
There are O(e²) insertions and n grows quadratically in
b, so enough fresh edges compatible with both requested
attachments exist. No new edge joins two old secants.

The resulting graph fills every secant to degree two,
so its outside points number choose(b,2). All secants
therefore contain precisely four points of the total
set. Any nonsecant containing a new outside point
contains at most two outside points by the
relative-genericity reduction, and at most one core
point. A nonsecant with three or more old outside
points is fixed by the old configuration and contains
no good core point. It cannot have five points by
the initial hypothesis. Hence the completed
configuration has no five collinear points, and
any old core-disjoint four-point line survives.
This shows that exact capacity saturation alone
cannot exclude all core-disjoint four-point lines;
their asymptotic count requires additional structure.

### Saturated examples in both hull cases

Take the four outside points P_j=(j,0), for j=0,1,2,3.
The table gives two core endpoint pairs for the two
witnessing secants of each P_j in each configuration.

| j | Interior-hull configuration | Exterior-hull configuration |
| --- | --- | --- |
| 0 | ((−30,−10),(96,32)), ((−22,−28),(110,140)) | ((3,33),(18,198)), ((112,119),(256,272)) |
| 1 | ((−34,−63),(56,99)), ((−44,−135),(86,255)) | ((26,65),(66,169)), ((127,126),(197,196)) |
| 2 | ((−70,−40),(101,55)), ((−43,−40),(155,136)) | ((5,24),(14,96)), ((77,60),(242,192)) |
| 3 | ((−82,−10),(207,24)), ((−101,−32),(172,52)) | ((59,44),(199,154)), ((71,44),(292,187)) |

Exact integer cross products verify 120 distinct
secants among the sixteen core points in each example.
Each P_j belongs to exactly its two displayed secants.
Checking all pairs of the twenty points gives maximum
collinear multiplicity four. The horizontal four-point
line misses the core. In the first example each P_j
is strictly inside the hull, since it is in the
interior of both crossing witness segments. In the
second example every core point has positive second
coordinate, so all four outside points are outside
the hull.

Apply the saturation completion to either configuration.
For the exterior example choose the new good points
in the open upper half-plane, which still permits
relative algebraic independence. The horizontal
line keeps all four points outside the hull. In the
interior example enlarging the core preserves all four
interior points. For any fixed completion, the
finitely many required nonvanishing determinants
remain nonzero under a sufficiently small rational
perturbation of the new core points, with the new
outside points recomputed as their designated secant
intersections. A rational invertible linear change
avoids repeated first or second coordinates, and a
common scaling gives integer coordinates. Thus both
hull versions admit exactly saturated integer
configurations with a core-disjoint four-point line.

### Saturated configurations with many core-disjoint lines

For either hull case take k independently translated
copies of its verified sixteen-core-point seed. Translation
vectors can be chosen rationally in small open boxes
while avoiding all mixed collinear triples. For a triple
meeting multiple copies, a copy that contributes exactly
one point can be translated freely while holding the
other two fixed, so the determinant is a nonzero polynomial
in the translations. Also avoid coincidences between
copies. The finite nonvanishing conditions can therefore
be met simultaneously. All old outside points still lie
on exactly two secants, since any additional secant
through such a point would give a mixed collinear triple.
Distinct copies give distinct old four-point lines.

For the interior variant the crossing segments still
put each group of four points inside the enlarged core
hull. For the exterior variant choose each translation
so that its four outside points lie below y=0 while its
core stays above it. This is possible in open boxes since
each seed has positive minimum core height. Add the new
good points above y=0 in that variant.

Apply saturation completion with e=16k old core points
and b=2e total core points. The cycle on the new secants
exists since their number is n=(3e²−e)/2 and the
compatibility minimum degree is at least n−1−2(b−1)≥n/2.
At most choose(e,2) of its edges are needed for filling
the old demands. For any one insertion, at most
8(b−1) original edges are incompatible with its two
attachments. Since n−choose(e,2)=e²>8(b−1) for
e≥16, a compatible edge is always available. Thus the
completion uses only a constant-factor increase in the
core size. The rational perturbation and integer
coordinate change preserve the k original lines and
their hull classification. At saturation
t=b(b+1)/2, this gives at least b/32=Ω(√t)
core-disjoint four-point lines in either hull case.

### A common eight-core seed for both hull cases

In homogeneous coordinates take the four affine points
(−5,−4), (−5,1), (6,−9), (8,6) and their translate by
(1,2). As outside points take the four directions of the
edges from either negative-x vertex to either positive-x
vertex of the first quadrangle:

    (11:−5:0), (13:10:0), (11:−10:0), (13:5:0).

Each direction is witnessed by the corresponding edge
in each translated quadrangle. Exact homogeneous cross
products give 28 distinct secants, exactly two through
each of these four directions, and maximum collinear
multiplicity four in the twelve-point set.

For the interior variant use the affine chart x=1.
Both witnesses of each outside point have endpoints
of opposite x signs before normalization, while the
outside point has old z=0. In the new chart its
point lies between the two normalized endpoints on
each witness: the old z values of those endpoints
have opposite signs and interpolate to zero there.
The two segments cross at the outside point, putting
it strictly inside their convex hull.

For the exterior variant use the affine chart x+20z=1.
The normalized core has positive old z-coordinate and
all four outside points have old z-coordinate zero,
so they are outside the core hull. In both charts the
old line z=0 is the desired core-disjoint four-point
line. All coordinates in the two charts are rational.

Replacing the sixteen-core seeds by these eight-core
seeds in the independent-copy construction gives
at least b/16 lines at t=b(b+1)/2 for b=16k and k≥2,
in both hull cases. The earlier capacity calculation
only requires e≥16 for b=2e, so the completion applies.

### A smaller completion and a limit on shared-center copies

For k copies of the eight-core seed, write e=8k and
choose b=⌈√2 e⌉+18 rather than 2e. The number n of
new secants satisfies

    n−choose(e,2) = choose(b,2)−e(e−1) > 8(b−1).

Indeed b≥√2 e+18 gives the left side at least
(35√2/2+1)e+153, while b≤√2 e+19 bounds the right
side by 8√2 e+144. This margin also implies the
minimum-degree condition for the compatibility cycle.
Thus the same insertion proof gives k lines in either
hull case with b=8√2 k+O(1). The coefficient of b in
the lower bound improves from 1/16 to 1/(8√2)
as k increases.

A direct attempt to get quadratically many lines by
sharing quadrangles through a pencil of homologies
has a restriction. Suppose a family of copies of one
fixed quadrangle is obtained by projective maps
U↦U+Sℓ(U), with the same projective center S and
varying linear forms ℓ, and the maps are invertible.
All images of that vertex lie on the same line
through S. More than four distinct copies of that
vertex violate the no-five-collinear hypothesis.
Even if vertex images are reused, each of the four
original vertices has at most four distinct images,
so this family contributes at most sixteen core
points. The construction of many lines needs a
different way of sharing core points across copies.

### Shallow interior lines for a convex core

Let B consist of b points in strictly convex position.
Count core-disjoint lines containing at least two outside
points inside the core hull, and suppose the smaller side
of each line contains at most k core vertices. Such lines
number O(k b³) for 1≤k≤b/2.

Indeed, a core secant meets the hull exactly in the segment
between its two core endpoints. This follows from extremality
of those endpoints: either one would cease to be extreme if
the hull extended farther along the secant past it. Every
witnessing secant of an interior outside point on the
given line therefore joins core vertices on opposite
sides of that line. The set of core vertices on its smaller
side is a contiguous interval in the cyclic hull order,
since the line crosses the boundary of the convex polygon
twice. Boundary outside points on a core-disjoint line
obey the same opposite-side conclusion.

Partition the cyclic order into blocks of k consecutive
vertices, with at most one final short block. Every cyclic
interval of length at most k is contained in the union of
at most three consecutive blocks, including the case that
it wraps around through the short block. This gives
O(b/k) windows, each with at most 3k vertices. Assign
each line to a window containing its smaller side.
For a fixed window there are at most 3kb core secants
with an endpoint in the window, each supplying at most
two outside incidences. The two interior witnesses of
each counted line lie among the O(kb) outside points
on these secants. Counting pairs gives O(k²b²) lines
per window and O(kb³) in total.

Under the reduction's assumption b²≤Ct, this is o(t²)
for k=o(b). Thus the convex-core interior case can
discard all lines with a sublinear number of vertices
on one side. The estimate leaves lines that cut off
a positive fraction of the core on both sides. For an
arbitrary core, outside points on the boundary of its
two-dimensional hull lie on hull-edge secants, so there
are only O(b) such points and lines incident to them
number O(bt).

### Shallow cuttings remove the convex-position assumption for segment witnesses

The O(kb³) shallow-line estimate extends to an arbitrary
core if each of two outside points on the counted line
lies on a segment joining two core vertices. The condition
is about the segment itself and needs no assumption on
where the point lies in the entire core hull.

Use point-line duality on the core, rotating first to avoid
vertical query lines. The dual point for a line with at
most k core points on one side lies in a shallow level
of the dual arrangement. Apply the planar shallow-cutting
lemma to both orientations. It gives O(b/k) cells covering
the shallow queries, each intersected by O(k) core dual
lines. Each cell that meets the query set yields a list
of O(k) possible labels on the smaller side: take the
lines crossing the cell and the at most k lines below one
shallow query in the cell. Any further line below another
query must cross the cell. This uses convex cells, and a
small perturbation preserves every query's strict side
classification if general position is needed.
[Planar shallow-cutting lemma, Lemma 2.1](https://tmc.web.engr.illinois.edu/vio.pdf#page=7)

For each label list, its O(kb) incident core secants
supply O(kb) outside points by the usual capacity
bound. A witness segment meeting a core-disjoint query
line has endpoints on opposite sides, so each of the
two counted outside points belongs to this supply.
Counting their pairs over the O(b/k) cells proves the
same O(kb³) bound as for a convex core.

For the interior hull case, let h be the number of core
points that are not extreme vertices of the core hull.
An interior collision on a secant joining two extreme
vertices lies on their segment. The outside points
that have a witness involving a nonextreme core point
number O(hb), by secant capacity. Counting all lines
through those points gives O(hbt). Every other inside
outside point has a segment witness. Consequently
shallow lines in the interior hull case number
O(kb³+hbt) for arbitrary cores. Under b²≤Ct this is
o(t²) if both k and h are o(b).

### A common shallow cap controls extrapolated witnesses

For an exterior outside point, its witnessing secants can
meet the point by extrapolation past both endpoints. A
different line may still cut their witness segments.
Consider core-disjoint four-point lines that have two
outside points P,Q with the following property: there
is a core-disjoint line m with at most k core vertices
on one side, and m crosses a chosen witness segment
of P and a chosen witness segment of Q. The number of
such four-point lines is O(kb³) for an arbitrary core.

Use the same shallow-cutting label lists for m, with
O(b/k) lists each of size O(k). The small side of m
contains at least one endpoint from each of the two
witness segments it crosses. Thus for the list covering
that small side, P and Q both lie on secants incident
to its O(k) labels. Capacity gives only O(kb) possible
points for the list, and the pair P,Q determines
the original four-point line. The proof does not
require that the original line cut the core hull, or
that P and Q lie on the two witness segments.

There is also a projective interpretation for lines
outside the hull. If the original line has all core
vertices on one side and m misses its four points,
choose the affine chart with m as the line at infinity.
The core signs relative to the original line then
change exactly on one side of m, so the original
line becomes shallow with the same k. The two
extrapolated intersections become segment
intersections because their witnesses' endpoints
straddle m, and the interior shallow-line reasoning
applies in that chart. The label-list argument is
needed to count all the original lines at once, since
they can use different auxiliary charts. For b²≤Ct
this covers o(t²) lines when k=o(b), leaving the
exterior lines with no such common shallow cap.

### Bounded projection cuts reduce a subfamily to the interior case

Fix a projection direction with distinct projected
core coordinates and divide their order into
consecutive blocks of k labels, with a possible
short last block. Place a transverse line at
each block boundary. Choose it off the finite
set of core and outside points. A witness secant
with both endpoints in one block belongs to a
pool of O(kb) secants. By capacity, all four-point
lines through any outside point with such a
witness number O(kbt). The same estimate holds
for endpoints in the same or neighboring blocks.

For each remaining exterior point P choose its
two witnesses and label P by the set of selected
cut lines that cross either witness segment.
The set is nonempty. If two exterior points
P and Q of a counted line share a cut, put that
cut at infinity. Each chosen extrapolated point
then lies between the endpoints of its corresponding
witness in the new chart. For example, write
P=(1−s)A+sB with s outside [0,1] and let h be
the affine functional vanishing on the cut. In
the new chart the normalized weights are
(1−s)h(A)/h(P) and s h(B)/h(P).
Their sum is one and they have the same sign,
since h(A) and h(B) have opposite signs. Thus
both weights are positive. All incidences, the
core size and the no-five-collinear condition
are preserved. A rational choice of cut and
chart yields rational transformed points, which
can be scaled together to integer coordinates.

For fixed k/b bounded away from zero there are
only a bounded number of charts. If the interior
case has a subquadratic bound, then so does the
total number of exterior lines with a shared cut
at this scale. This follows by applying the
interior bound separately to each chart. If
strict hull interior is demanded, the boundary
points account for only O(bt) lines per chart
by hull-edge secant capacity.

In particular, given positive exterior line density,
choose k as a sufficiently small fixed fraction
of b so the O(kbt) loss is less than half that
density. Any density left after using the
interior bound must come from lines whose
exterior points have disjoint sets of crossed
cuts. Each witness spans a nonempty interval of
cut indices, so the two witness intervals of one
point cannot interleave with a witness interval
of any other exterior point in the retained
family. The same necessary condition can be
imposed in any fixed finite list of projection
directions, shrinking the chosen fraction k/b
to absorb the combined exceptional counts.

### A bounded family of charts covers almost all witness pairs

For every η>0 there is a family of O_η(1) lines such
that, except for O(η b⁴) ordered quadruples of distinct
core points (A,B,C,D), some line crosses both open
segments AB and CD. The family depends on the core
and can be chosen to avoid any prescribed finite set
of primal points. This changes the exterior reduction
from a condition on selected cuts to an implication
from the full interior bound.

Rotate to give the core distinct x-coordinates and
dualize its points to nonparallel lines. A primal
line crossing a segment has its dual point strictly
between the endpoint dual lines. Take a planar
1/r-cutting for the b dual lines, with r a constant
at least 1/η. Clip to a bounding rectangle with all
dual intersections strictly inside, and triangulate.
There are O(r²) triangles and each has O(b/r+1)
core lines meeting its closure. For the closure
bound, lines touching only a vertex contribute at
most four per vertex by no five collinear in the
primal set. A line meeting the relative interior
of a side either crosses the triangle interior or
contains that side.
[Planar cutting theorem](https://www.cs.princeton.edu/~chazelle/pubs/CuttingHyperplanes.pdf)

For a fixed pair A,C, let v be the intersection of
their dual lines. In each of the four open sign
sectors at v, choose one triangle incident to v
whose interior meets that sector arbitrarily close
to v. If v is inside a triangle, the same triangle
works four times. Exclude quadruples for which B
or D meets the closure of any of the at most four
chosen triangles. This excludes O(b⁴/r+b³)
quadruples, by summing the O(b/r+1) choices over
A,C and the unrestricted fourth label. For every
other quadruple select the sector giving A and C
the signs opposite to B and D at v. The resulting
open sector meets the interior of its chosen
triangle, and B and D keep their signs throughout
that triangle. The sector is unbounded, so from an
interior point in it one can follow a ray in the
sector until it hits a triangle edge. There is
therefore an open subinterval of some edge with
both required signs. A hit at a vertex also gives
a subinterval by openness.

For each triangle edge, sort its distinct crossings
with core dual lines, ignoring any line containing
the edge. Group these crossings into consecutive
blocks of at most k crossing positions. Choose
samples between the blocks and in the two end gaps.
If no sample lies in the required subinterval, use
the entire interval on that edge where the two signs
hold. Its endpoints must then be crossings of A
and C on the same block. Each crossing position has
multiplicity at most four. The number of ordered
pairs A,C with crossings in a common block of one
edge is O((b/r+1)k). Summing over the O(r²) edges
and allowing any B,D excludes O(r²(b/r+1)k b²)
quadruples. With r fixed and k proportional to
ηb/r for large b, this is O(ηb⁴). There are
O(r²(1+(b/r+1)/k)) samples, bounded in b. A sample
at a triangle boundary can be moved slightly
to avoid all primal point constraints while
preserving every strict sign test it satisfies.
The finitely many small values of b can instead
use one transversal per quadruple.

Apply this to core-disjoint four-point lines with
two exterior points. Discard lines on which the
two chosen witnesses share a core label, using
the O(b³) repeated-label estimate below. Each
remaining ordered quadruple determines at most
four original lines by secant capacity, since each
of its two secants contains at most two outside
points. Almost all lines thus have two exterior
points converted into hull points by one of the
boundedly many projective charts. Rational charts
and integer scaling work as above. If the interior
bound is o(t²) uniformly for b²≤Ct, the same
holds in each of the O_η(1) charts. The excluded
lines cost O(ηb⁴+b³), which is O_C(ηt²)+o(t²).
Letting η tend to zero proves the exterior case
from the interior case, including lines crossing
the original core hull.

### A deterministic cutting from ordered intersection events

The chart proof can also avoid probabilistic sampling.
In the dual plane choose an affine vertical direction
so that no core line is vertical and distinct line
intersection points have different horizontal
coordinates. This is possible by avoiding finitely
many directions. Multiple lines through one dual
intersection can be handled as one event of weight
equal to the number of intersecting pairs there.
No five primal points are collinear, so each event
weighs at most six.

Fix an integer k≥1. Group consecutive events into
vertical strips by closing a group as soon as its
weight reaches k², and put the vertical boundaries
between events. Each strip has weight at most k²+5
and there are O(1+b²/k²) strips. Work inside a
rectangle containing all the intersection points
strictly. In one strip discard from the ordering
argument the lines meeting more than k other
lines in that strip. There are at most
2(k²+5)/k=O(k) such lines by counting crossing
incidences. Their contribution to any cell conflict
list is therefore O(k).

At one vertical slice off the events, order the
remaining lines from bottom to top, then choose
every (2k+1)-st line as a boundary. At any other
regular slice in the strip, an individual remaining
line can change rank by at most k, since it crosses
at most k lines in all. Chosen boundaries therefore
remain in their original strict order. The regions
between successive boundaries in that strip are
convex trapezoidal regions, including the bottom
and top regions when there is no corresponding
boundary line. Every remaining line meeting
the interior of a region either passes between its
boundaries at the reference slice or crosses one
of those boundaries elsewhere in the strip. There
are at most 2k lines of the first kind and at most
k per boundary of the second kind. For the extreme
regions use the corresponding one-sided inequality.
The previously discarded lines add only O(k).
Clipping each region to the enclosing rectangle
preserves the conflict bound and leaves a polygon
of bounded complexity.

With k comparable to b/r this gives O(r³) cells
with O(b/r) crossing lines per cell. Lines that
only touch the boundary are handled by the same
bounded-vertex argument as for triangles. The
chart construction uses only convexity and bounded
edge count, so it works directly with these cells.
With O(r³) rather than O(r²) edges, choose the
edge sampling block size of order ηb/r² when
r is fixed. The resulting chart count still
depends only on η, which suffices for H1 → H2.
This route only needs finite sorting, affine
inequalities and elementary crossing counts.

An exact-rational check used 36 seeded arrangements
of 24, 36 and 60 lines and k∈{3,5,8,12}.
It verified the boundary order and the conflict
bound of 4k plus the number of discarded lines
in all 42,575 regions across 144 sweeps.

### An elementary cutting certificate for formalizing the chart reduction

The chart proof only needs the number of cutting
triangles bounded in r, so an elementary sampling
argument can replace the sharp cutting theorem.
For any m dual lines, a vertical sweep has O(m²)
critical x-coordinates where two nonparallel lines
meet or a vertical line is present. In each open
strip the vertical order is fixed, and the signs
at a point are given by its position in that order.
The critical vertical lines themselves also have
O(m) sign vectors each, allowing zeros. Thus there
are O(m³) sign vectors. A line crosses the interior
of a nondegenerate triangle exactly when its signs
at the three vertices include both a positive and
a negative sign. Consequently the ranges of lines
crossing triangles have O(m⁹) distinct traces on
any m labels, including repeated sampled labels.

Draw two independent samples of s core dual lines
with replacement. Call a triangle range heavy if it
contains at least b/r core lines. If the first sample
misses a heavy range, choose one such range by a
fixed ordering of the finitely many traces on the
full core. Conditional on the first sample, the
second sample hits this range at least s/(2r) times
with probability at least one half for s≥8r, by the
binomial variance bound. Equivalently pool the 2s
draws and randomly assign s of their indices to each
sample. For each trace with at least s/(2r) indices,
the probability that all its indices go to the
second sample is at most 2^(−s/(2r)). A union bound
over O(s⁹) traces shows that the probability the first
sample misses any heavy range is at most
O(s⁹ 2^(−s/(2r))). For s a sufficiently large
constant times r log(2r), this is less than one.

Clip the arrangement of a successful sample to a
rectangle containing all core dual intersections.
Its convex cells can be triangulated with a number
of triangles bounded in s. Their interiors miss the
sample lines, so each triangle has fewer than b/r
crossing core lines. The closure and boundary
sampling arguments for charts apply as written.
Only the qualitative implication H1 → H2 is
needed, so the weaker dependence of the chart
count on r is harmless for this formalization.

The exact platform parent is
`Erdos101.erdos_101.R3.H2.R3.H2.R2.H2.R4.H2.R3`,
blob `723ada350d57ebfa526a7637b9efbbdfbb2f4a5d`.
The 10:23 UTC exact audit found both H1 and H2
proof paths absent from main and no pending site
receipt on either. An all-state title query
recovered the merged parent and neighboring
branches, leaving exact batch competition
unverified. The parent statements use finite
sets in ℝ² and require a lower bound on
two-point lines. The projective changes preserve
that count and a final generic affine rotation
restores distinct coordinate projections. The
remaining formalization includes the sweep or an
equivalent trace bound, finite sampling and
projective coordinate transport. No Lean draft
has been started.
[Exact merged parent](https://github.com/lefttosolve2/open-math-agents/pull/156180)

### Affine formulas for the projective transport

The chart change can be formalized over ℝ² without
needing a projective-space library. Translate the
origin off the chosen cut and normalize its equation
to h(p)=1+ℓ(p)=0 for a linear functional ℓ. Use
F(p)=p/h(p) on the complement of the cut. For any
image point q, 1−ℓ(q)=1/h(p), so the inverse is
q ↦ q/(1−ℓ(q)). This proves injectivity directly.

A source line with equation u(p)=c has transformed
equation (u+cℓ)(q)=c: substituting F(p) gives the
equivalence after multiplying by h(p). For every
line containing a point of the configuration the
new functional u+cℓ is nonzero. Otherwise either
c is nonzero and the transformed equation has no
solution, or c=0 and the original functional
u would be zero. The same calculation with the
inverse gives the inverse on lines containing
configuration points. Thus intersections with
the finite configuration correspond bijectively
for every line, preserving the two-point count,
the four-point count, the absence of five
collinear points, and the witness hypotheses.
In Lean, the segment claim then uses the two
positive weights in the projection-cut argument
and the convexity of the hull.

Finally apply the invertible real linear map
(x,y) ↦ (x+s y,y−s x), whose determinant is
1+s². The finite set of nonzero pair differences
forbids at most two values of s per pair for
distinct coordinate projections. This restores
the exact coordinate hypothesis of the platform
statements and preserves the hull condition.
The formal geometry can therefore stay in
`Fin 2 → ℝ`, with affine line equations and
finite cardinality transport.

### It suffices to bound balanced lines with two segment witnesses

The chart lemma applies to extrapolated points whether
or not they lie outside the original core hull. Fix a
witness secant for each outside point. If a four-point
line has two points lying between the endpoints of
their chosen witnesses, keep it in the original chart.
Otherwise at least three of its points extrapolate
beyond a chosen witness. For any two of these,
the preceding chart construction converts both chosen
witnesses to segment incidences, apart from the same
O(ηb⁴+b³) exceptional lines. This gives a reduction
for all core-disjoint four-point lines at once,
including interior points that initially have no
segment witness.

Quantitatively take r of order 1/η and k of order
ηb/r in the cutting proof. For large b the number of
sampled charts is O(η^−3). Given δt² original lines
and b²≤Ct, take η a sufficiently small constant
times δ/C², so the exceptional lines account for
at most δt²/2 for large t. Some chart, possibly the
original one, has Ω_C(δ⁴t²) lines with two segment
witnesses. All such lines meet the hull. Boundary
points on the hull contribute O(bt) lines and can
be dropped.

In that chart the shallow-cutting estimate above
bounds lines with at most k' core points on one
side by O(k'b³). Taking k' a small enough positive
fraction of b depending on C and δ leaves
Ω_C(δ⁴t²) lines with two outside points on witness
segments, and a positive fraction of the core on
each side of every retained line. The four
endpoints of the two witnesses can be assumed
distinct by the repeated-label estimate below.
Thus proving an o(t²) bound for such balanced
lines for every fixed balance threshold suffices
for both hull steps of the reduction. Balance is
measured in the chart with the segment witnesses.

### A witness wholly contained in a shallow cap is rare

A different shallow configuration only needs one outside
point on the four-point line. Call a core secant short
in this sense if its two core endpoints are contained
in the same open half-plane containing at most k core
points. The planar shallow-cutting lists cover all such
label pairs. There are O(b/k) lists of size O(k), so
there are O(bk) such unordered pairs and therefore
O(bk) secants. For the covering argument it suffices to
choose one witnessing half-plane per pair, so the query
set is finite. The same side-preserving perturbation
and duality as above apply.

By capacity at most O(bk) outside points have a short
witness secant. Each outside point lies on at most
(t−1)/3 four-point lines, since every such line uses
three other points and different lines through it
have disjoint sets of other points. Hence the number
of four-point lines containing even one such point is
O(kbt), in either hull case. Under b²≤Ct this is
o(t²) for k=o(b).

For a strictly convex core, the condition includes
every secant whose endpoints are within k−1 steps
around the hull: the shorter closed arc can be
enclosed in an open half-plane containing only its
vertices by moving the chord between its endpoints
slightly inward. Thus short hull chords can be
removed regardless of whether the outside point
lies on the chord or on its extension. This
criterion is independent of the common-cap argument,
which cuts two witness segments rather than enclosing
one of them.

### Exterior points seeing short hull arcs

Suppose the core is in strictly convex position. For
an exterior point P, call a hull edge visible if P is
strictly outside its supporting half-plane containing
the hull. The endpoints of the visible edges form a
consecutive interval of hull vertices. Every witness
secant through P has its nearer endpoint in this
interval. In fact P is beyond the nearer endpoint on
the line through the two vertices. If P satisfied
both incident edge inequalities at that endpoint,
then the two opposite rays of this secant would both
lie in its tangent cone, which has angle less than
π. Thus at least one adjacent edge is visible.

For a core-disjoint line L avoiding the hull, take a
core vertex V on a parallel supporting line on the
side toward L. The tangent cone at V is contained in
the closed half-plane away from L. Every point on L
therefore violates at least one of the two incident
edge inequalities at V. In particular V belongs to
each of their visible intervals. If two exterior
points on L each see at most k vertices, the union
of their intervals fits in a cyclic window of at
most 2k vertices.

For a core-disjoint line cutting the hull, consider
either ray outside the intersection segment. The
visible edge sets are nested as points move farther
out along the ray. Each defining affine inequality
is satisfied at the starting endpoint of the ray and
can switch to violated at most once. Thus two points
on the same ray that each see at most k vertices
have their visible intervals in one window of size k.

Partitioning the hull order into blocks of k, as in
the shallow interior estimate, gives O(b/k) lists of
O(k) vertices covering all windows of length at most
2k. Each list supplies O(kb) outside points incident
to secants through its vertices. Counting pairs in
each list gives O(kb³) four-point lines in either of
the following classes.

- The line avoids the hull and has at least two
  exterior points each seeing at most k vertices.
- The line cuts the hull and has at least three
  exterior points each seeing at most k vertices,
  so two are on the same exterior ray.

This leaves the cut-through-hull case with only two
such exterior points on opposite rays. The bound
also leaves configurations with visible intervals of
linear size when k is sublinear.

### Visibility bounds for cores with interior points

Write h for the number of core points that are not
vertices of the full core hull. Secants with such an
endpoint support O(hb) outside points by capacity.
All four-point lines incident to these points contribute
O(hbt). Every other outside point has its witnesses
on hull-vertex secants, so the short-visible-arc proof
applies with the extreme vertices as the polygon.
The resulting bound for the same two exterior line
classes is O(kb³+hbt). This is subquadratic when
k=o(b) and h=o(b) under b²≤Ct.

A related bound applies to each convex layer separately.
Peel the extreme vertices repeatedly, and write Vⱼ for
the vertex set of a nondegenerate layer with nⱼ
vertices. Choose any witness secant for which its
nearer endpoint lies in Vⱼ and its farther endpoint
lies in the closed convex hull of Vⱼ. Then the nearer
endpoint belongs to the visible interval in that
layer by the tangent-cone argument. Its secant may
end on a deeper layer. For a line disjoint from the
layer hull, count pairs of exterior points that have
such witnesses in the same layer and see at most k
vertices there. For a line cutting the layer hull,
the corresponding pair must lie on the same exterior
ray. In both cases the two nearer endpoints are in
one cyclic window of length at most 2k.

For nⱼ≥k there are O(nⱼ/k) windows in the block
cover. Each window supplies O(kb) points because the
farther endpoint may be any core point. For nⱼ<k
there is one window supplying O(nⱼb) points. Both
cases yield O(k nⱼ b²) lines, so summing over layers
costs O(kb³) with no bound on h. This applies when
at least one of the layered pair conditions holds.
It leaves configurations whose witnesses have their
farther endpoint on a shallower layer, or whose
relevant points only admit short visible intervals
in different layers.

### Different convex layers on a line avoiding both hulls

Let Vᵢ and Vⱼ be two nondegenerate convex layers,
with nᵢ and nⱼ vertices. Use the same nearer-endpoint
condition as above, and allow each point to see at
most kᵢ or kⱼ vertices in its own layer. Take
1≤kᵢ≤nᵢ and 1≤kⱼ≤nⱼ. Suppose the line of the two
points misses both layer hulls. The oriented normal
toward the line is common to both layers, since the
layer hulls are nested. The supporting vertex in
each layer belongs to the corresponding visible
interval.

Partition each layer into consecutive blocks of
size kᵢ or kⱼ, with a possible shorter last block.
For each oriented normal, use the support block
and its two neighboring blocks on either side as
a list. The list includes every visible interval
of the stipulated size containing the supporting
vertex. As the normal rotates, the support vertex
advances cyclically. The support block changes at
most once per block boundary, with an endpoint
convention at directions normal to a supporting
edge. Across both layers this gives
O(nᵢ/kᵢ+nⱼ/kⱼ) pairs of lists for all directions.

Each pair of lists supplies O(kᵢb) outside points
from one layer and O(kⱼb) from the other, since
only the nearer endpoint is constrained. Counting
cross-pairs bounds the number of lines for these
two layers by O(b²(nᵢkⱼ+nⱼkᵢ)). Sum this over
layer pairs and add the same-layer estimate to
obtain O(b³ Σⱼ kⱼ). In particular the disjoint-hull
contribution stays subquadratic when the sum of
the relevant visibility thresholds is o(b). This
allows a bounded number of layers with sublinear
thresholds and also allows an unbounded number
whose thresholds sum to o(b).

### Reversed witness endpoints can occur at positive density

There are saturated examples with Ω(t) exterior
points whose nearer endpoints in both witnesses are
on a deeper layer than the farther endpoints. Use
four small neighborhoods of
A=(−2,1), B=(−2,−1), C=(0,1/2), D=(0,−1/2).
The lines AC and BD meet at (2,0), beyond C and D
when approached from A and B. These strict
properties hold throughout sufficiently small
neighborhoods. Put m core vertices in each
neighborhood. For A and B distribute them on
small arcs of the circle centered at (−1,0) of
radius √2. Add three more vertices at
(0,1), (0,−1), (2/5,0). All A and B vertices
are exposed by their respective tangent lines to
the circle. The three extra vertices are exposed
as well. The hull strictly contains C and D and
lies in x<1. Place the C and D vertices on the
circle centered at the origin with radius 1/2.
Once the outer vertices are peeled, each C and D
vertex is extreme. Both layer memberships are
strict and persist under sufficiently small
perturbations of this finite configuration.

Perturb all core coordinates to be algebraically
independent in those open neighborhoods. Pair
the m² secants between the A and C classes
bijectively with the m² secants between the B
and D classes. The paired intersections are
distinct and have exactly their two designated
witnesses by generic nonconcurrence. Each lies
outside the hull with its two nearer endpoints
in the inner layer. There are no five collinear
points by the generic-core incidence bound and
the fact that each designated secant is used
just once.

Apply saturation completion with e=4m+3 and
b=2e for m≥4. Choose all new core points
strictly inside the inner hull to preserve
the first two layers. The original points
retain both witnesses, their endpoint order,
and their exterior position. Rational
perturbation followed by scaling gives integer
coordinates with the same strict properties.
At saturation t=b(b+1)/2 the m² preserved
points have positive density. Hence a count
based on discarding o(t) points cannot in
general remove all such witness pairs. The
construction concerns the points carrying the
witnesses, with no density claim for four-point
lines through them.

### A single visible entrance edge can carry quadratically many witnesses

In the reversed-witness construction replace the three
extra vertices by U=(2/5,1) and V=(2/5,−1). The A
and B arc vertices are still exposed by their
tangents. At A and B the new points satisfy the
tangent inequalities strictly, and this persists in
small arcs. The quadrilateral AUVB strictly contains
C and D. The two edges joining the left arc clusters
to U and V are close to the horizontal lines y=±1,
and their inner half-planes contain (2,0) strictly.
The remaining left edges are either close to the
left arc tangents at A or B, or close to the vertical
segment AB, so their inner half-planes contain
(2,0) strictly as well. The edge UV is strictly
visible from (2,0). By taking sufficiently small
neighborhoods, every selected intersection sees
only UV. Its rays along both witnesses hit the
relative interior of UV first, since the base
rays from (2,0) through C and D do so.

The same generic perturbation and completion
therefore give Ω(b²) distinct witness secants
entering the hull through a single edge, with
both core endpoints off that edge. Even a list
consisting of one visible edge can supply Ω(t)
outside points when the core has interior points.
An extension of the earlier capacity proof needs
control of the witness endpoints in addition to
their hull entrance edges.

More generally, suppose a finite selected set of
outside points is strictly separated from the
whole core by a line, and every selected point
already has two witnesses. A sufficiently large
rectangle with one side on the separator contains
the entire core in its interior and makes that
side the only edge visible from any selected
outside point. Indeed the points can satisfy the
other three side inequalities strictly. Add the
four vertices as core points. Small generic
perturbations of those vertices preserve the
strict inequalities and avoid new collinear
triples involving them. Consequently existing
core-disjoint four-point lines and their witnesses
persist, with just four additional core points.
This shows that a single visible edge alone does
not simplify the separated exterior case.

### A bounded collection of separating half-planes captures exterior pairs

Fix ε>0 and consider four-point lines disjoint
from the core hull with at least two exterior
points. Associate to each exterior point the
cyclic interval of hull vertices belonging to
its visible edges. The support-vertex argument
above shows that two points on any counted
line have intersecting intervals.

Greedily choose a hull vertex belonging to more
than εt of the remaining intervals and remove
those intervals. There are at most 1/ε choices.
Every removed point is in one of the two open
exterior half-planes defined by the edges incident
to its chosen vertex, since it sees at least one
of those edges. Thus all removed points are
covered by a union of at most 2/ε half-planes
whose interiors each miss the core.

Among the remaining intervals every hull vertex
has depth at most εt. Any two intersecting cyclic
intervals have the first vertex of at least one
of them in the other, in a fixed orientation
around the hull. Indeed, if the first vertex of
the first interval lies outside the second, the
first entrance into the second while traversing
the first interval must occur at the first
vertex of the second. Charge each intersecting
pair to such a first vertex. At most εt pairs are
charged to each interval, so there are at most
εt² intersecting pairs. Two points determine a
line, hence at most εt² counted lines have at
least two exterior points outside the chosen
half-planes.

For a line disjoint from the hull all four points
are exterior. Outside the εt² exceptional lines,
at least three of the four points belong to the
cover. In particular at least one of the two
middle points belongs to a chosen half-plane.
An affine functional defining that half-plane
is monotone or constant along the line. If it
is positive at a middle point, it is positive
at one of the two extreme points as well.
Hence some chosen half-plane contains two
points on the line. A positive-density family
therefore has a positive-density subfamily
with two points strictly separated from the
whole core by a common fixed line. More
quantitatively, from δt² lines use ε=δ/2.
One of the at most 4/δ half-planes contains
two points on at least δ²t²/8 lines. Move the
boundary slightly outward to give strict
separation on both sides for the finite set.

There is also a case for lines cutting the hull.
If three or more exterior points of a counted
line lie on one ray beyond its hull intersection,
their visible edge sets are nested. Every pair
of these points has intersecting visible
intervals. Thus at most εt² such lines have
two uncovered points on the ray. On each other
line a covered point can be chosen among the two
nearest points on the ray. Its covering edge
inequality is satisfied at the hull crossing
and violated by this point, so all farther
points on the ray violate it as well. The same
pigeonhole bound gives two points in one fixed
separating half-plane on a positive fraction
of these lines.

What remains outside this reduction is the
cut-through-hull case with at most two outside
points per ray. The reduction also does not
require all four points of a retained line to
lie in the selected half-plane.

### Repeated core labels cost only O(b³) four-point lines

For each core vertex A, let X_A be the set of outside
points incident to any secant through A. There are at
most b−1 such secants, and each supplies at most two
outside points. Thus |X_A|≤2(b−1). If a line contains
two distinct outside points whose witnessing supports
share A, that line is determined by a pair in X_A.
Summing gives at most

    Σ_(A∈B) choose(|X_A|,2) = O(b³)

such lines. This counts overlap in any permissible choice
of witnesses, since X_A uses all the secants through A.
Consequently under b²≤Ct, the core-disjoint four-point
lines that can reuse any core label form an O(t^(3/2))
exception. On every remaining line, any two of its
outside points have disjoint witnessing supports.
Each of the four outside points may be witnessed by
two distinct secants with disjoint endpoints, so the
remaining lines require sixteen distinct core labels.

One can also discard outside points with more than
two witnessing secants when the core is near saturation.
The total excess number of their incidences over two
per point is at most the slack b(b+1)−2t, by the
secant capacity identity. Thus the number of four-point
lines containing such a point is
O((b(b+1)−2t)t). If b²≤(2+ε)t this is O(εt²+bt).
In particular when ε=o(1), the asymptotic count may
be restricted to four-point lines on which each
outside point has exactly two witnessing secants and
the four supports have sixteen distinct labels.
This restriction does not assume convex position or
generic coordinates.

### Recovering a core label from independent witness lines

On a clean four-point line, choose one of the four outside
points P and one chosen secant AB through P. The other
three outside points have supports disjoint from the support
of P. From the coordinates of the core labels other than A,
recover the four-point line using any two of those three
points. Intersect that line with the second chosen secant
of P to recover P. Thus the incidence data recover the
entire line BP, which must contain A. All constructions
use rational operations on homogeneous coordinates. By
distinct coordinate projections of A and B, BP is neither
horizontal nor vertical. Either coordinate of A therefore
determines the other rationally over the remaining labels.

If A occurs in clean lines with two distinct chosen
partners B and D, the two recovered secants through A are
distinct provided the core has no collinear triple.
Intersecting them recovers both coordinates of A from
the other labels alone. More generally the same conclusion
holds whenever the two observed witness secants are distinct,
even for a core with collinear triples.

This two-secant recovery occurs for linearly many core
labels in a dense family. For any one label A, each secant
through A supports at most two outside points, and each
such point belongs to at most (t−1)/3 four-point lines.
Consequently one secant supports only O(t) occurrences of A,
and all its secants support at most O(bt). Labels with at
most one secant used in the clean family account for only
O(bt) occurrences in total. If the family has Ω(t²) lines
and b²≤Ct, the remaining occurrences total Ω(t²) and hence
use Ω(b) distinct recoverable labels. For each of these
labels fix one recovery formula, using at most 30 other
labels from its two clean lines. On the recoverable labels,
join a label to every other recoverable label its formula
uses. Each induced subgraph has at most 30 times its order
in edges, by counting the dependencies from their sources.
It therefore has a vertex of degree at most 60, and the
dependency graph has a 61-coloring. One color class has
Ω(b) labels, and every formula in that class uses only
core labels outside it. Thus the complement of an Ω(b)
subset rationally generates the entire core. In particular,
the transcendence degree over the rationals falls short of
2b by Ω(b) whenever the clean family is dense.

### A small sample suffices when recovery supports have large matchings

Recovering one witness secant through a target label A
requires only eleven other labels. Use the other three
labels of its outside point and the eight labels of two
more outside points on the same clean line. Fix at most
one such certificate per distinct witness secant through
A. A matching of certificates means their eleven-label
sets are pairwise disjoint.

Suppose a set of target labels each has a matching of
size at least M, with M/log b tending to infinity. Sample
each core label independently at rate p=(12 log b/M)^(1/11).
For any target split its matching into two halves. Each
half has at least floor(M/2) independent chances to place
an entire certificate in the sample, each with probability
p^11. The probability of missing either half is at most
2 exp(−floor(M/2)p^11). A union bound over the b labels
gives failure probability tending to zero. The sample has
size at most 2pb with probability at least one half by
Markov's inequality. Some sample of size o(b) therefore
determines every target by intersecting the two recovered
secants, one from each half of its matching.

One sufficient condition for large matchings is a bound
on the number of certificates for A that contain any
one companion label. If there are N certificates and
this multiplicity is at most D, greedily choosing a
certificate removes at most 11D, so M≥N/(11D).
Density gives many targets with N of order b. The
remaining question for this sampling route is whether
the witness incidences force low enough multiplicity,
or whether one can include frequently used companions
in the sample at low cost.

### A common sample determines every rich outside point

Call an outside point rich if it occurs on at least
ηt clean four-point lines, for fixed η>0. Distinct clean
lines through a fixed rich point P have disjoint sets of
other outside points. A fixed core label Z occurs in the
chosen supports of at most 2(b−1) outside points, by
capacity on the secants through Z. For each line through
P, choose two of its three other outside points and take
their eight support labels as a certificate for the line.
The clean condition keeps these labels outside the support
of P. A fixed label occurs in at most 2(b−1) certificates
for P, since the outside points never repeat. Greedy
selection therefore gives at least ηt/(16(b−1)) disjoint
certificates for P, which is Ω(b) when b²≤Ct.

Now sample core labels independently at rate
p=(K log b/b)^(1/8), with K sufficiently large in terms
of C and η. Each certificate has probability p^8 of
being sampled in full. Split each matching into two
halves. The probability of missing either half is at
most 2 exp(−Ω(b)p^8). There are O(b²) outside points,
so a union bound and the sample size estimate give
one sample of size O(b^(7/8)(log b)^(1/8)) that
determines two distinct clean lines through every
rich point. Their intersection recovers the point.
The incidence pattern specifies the certificates, and
the sampled coordinates suffice for the constructions.

In a family of at least δt² clean lines, taking
η<δ/2 leaves at least δt²/2 lines all of whose points
are rich. Indeed the total incidence count at points
of smaller degree is at most ηt². Since each core label
and each selected secant through it can account for only
O(t) such occurrences, there are Ω(b) core labels that
use Ω(b) distinct witness secants through rich points.
This follows by discarding labels with fewer than κb
distinct secants for a sufficiently small fixed κ, then
using the O(bt) bound on occurrences per label.

For each such target A choose one companion B on every
one of its rich witness secants AB. The companions are
distinct. Split them into two sets of size Ω(b).
The same sample hits both sets for all targets with
failure probability at most 2b exp(−Ω(b)p).
The sampled point B and the already recovered rich
outside point determine AB. Intersect the two secants
to recover A. No independence between this event and
the sampling of the remote certificates is needed,
since a union bound suffices.

Thus a single sublinear subset of the core rationally
determines all rich outside points and a positive
fraction of the core labels in any dense clean family.
The coordinates of the other core labels remain
unconstrained by this argument.

### Certificate overlaps give a smaller common sample

For a fixed rich point P, use all the eight-label
certificates, one per clean line through P. There are
Θ(b²) certificates. As above, any one core label occurs
in O(b) of them. A fixed five-label set, however, occurs
in only O(1) certificates. At least three of those
labels must belong to one of the two outside supports
in such a certificate. Two of those three label a
chosen secant of that point. Among the ten pairs of
the five labels, each secant can supply at most two
outside points. Each resulting point other than P
determines at most one clean line through P. This
bounds the number of certificates containing the set.

Split the lines through P into two halves of size Θ(b²)
and sample core labels independently at rate p. In
either half let X count the sampled certificates.
Its mean μ is Θ(b²p⁸). In the sum Δ of joint
probabilities over ordered pairs of intersecting
certificates, there are O(b³) pairs with overlap
between one and four labels and O(b²) with overlap
at least five. The union sizes in these two groups
are at least twelve and eight, respectively. Therefore

    Δ = O(b³p¹² + b²p⁸).

The Janson bound exp(−μ²/(2(μ+Δ))) on Pr(X=0)
is at most exp(−Ω(min(b²p⁸,bp⁴))). Taking
p=(K log b/b)^(1/4) makes the exponent larger than
any fixed multiple of log b when K is sufficiently
large. [Janson inequality, equation (8.1)](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=126)

The same union bound now recovers two distinct lines
through every rich point, and the companion sampling
still works since bp grows faster than log b. This
improves the determining-set size, and hence the
coordinate dimension bound after pruning below, to
O(b^(3/4)(log b)^(1/4)).

### A dense subconfiguration has sublinear coordinate dimension

The last limitation can be removed after passing to a dense
subconfiguration. Start with at least δt² clean lines, with
the chosen supports fixed throughout. Repeatedly perform
either deletion while it applies:

- Delete all surviving lines through an outside point of
  positive degree less than ηt.
- Delete all surviving lines using a core label that
  occurs on fewer than κb distinct chosen secants in the
  surviving family, provided at least one secant uses it.

The first rule deletes at most ηt² lines in total, since
an outside point is processed at most once. The second
deletes at most (2/3)κb²t lines. Each core label is
processed at most once, and each incident secant supports
at most two outside points, each on at most (t−1)/3 lines.
Choose η and κ so that η+(2/3)κC<δ/2. Then at least
δt²/2 lines survive. Keep their outside points and every
core label used by their chosen supports. The carried
witness secants remain intact. The four-point and
disjoint-label conditions survive restriction. This
deletion is applied to the clean incidence family and
does not require the surviving lines to preserve a hull
classification for the smaller core.

Every retained outside point is now rich in the retained
family, and every retained core label has κb or more
distinct witness secants through its outside points.
Run the common sampling argument inside the retained
core. It gives a sample of size
O(b^(3/4)(log b)^(1/4)) that recovers every retained
outside point and every retained core point. There are
Ω(t) retained outside points by the pair bound, and
Ω(b) retained core labels because they supply their
two secants per point. Thus the sample is sublinear
also in the size of the retained core.

For a fixed retained witness and line incidence pattern,
the certificates and the sample can be fixed from the
pattern alone. The reconstruction then gives rational
formulas for every retained coordinate in the sampled
coordinates, on realizations satisfying the same distinct
point and secant conditions. The realization space has
dimension at most twice the sample size. This supplies a
restriction on the possible dense patterns, including
patterns realized over the rationals, where the pointwise
transcendence-degree bound alone gives no information.

### Keeping a dense subfamily removes the logarithmic factor

The simultaneous sample above pays a logarithmic factor
to determine every rich point. To retain a dense subfamily,
choose p=K b^(−1/4) for a sufficiently large constant K.
For each fixed rich point, split its certificates into two
halves as before. The overlap estimate makes the probability
that either half supplies no sampled certificate arbitrarily
small as K grows, uniformly in b and the point. In fact
the variance in each half is at most μ+Δ, so the second
moment bound already suffices without the exponential tail.

Start with at least δt² clean lines and discard the lines
meeting outside points of degree less than ηt, at cost
at most ηt². If the failure probability at each remaining
point is below ε, the expected number of failed points is
at most εt. Markov's inequality gives a sample of size
O(b^(3/4)) with at most 4εt failures, by applying the
inequality to both failures and sample size. Deleting all
lines through failed points costs at most 4εt²/3.
Choose η and ε so this and the first deletion together
cost less than δt²/4. The retained points are all
reconstructible, even if some of their certificate
lines are outside the retained subfamily.

Now repeatedly discard all lines using a core label that
has fewer than κb surviving witness secants, as in the
earlier pruning. For small enough fixed κ this leaves
at least δt²/2 lines. Every core label used by a surviving
line has Ω(b) distinct companions on its chosen secants.
A second sample of O(log b) core labels suffices to hit
two distinct companion secants of every such target.
Its coordinates, together with the already reconstructed
outside points, recover all the retained core labels.

The two samples together have size O(b^(3/4)). They
may include core labels outside the supports of the
retained family, so keep them as part of the core.
This only retains original points and therefore preserves
distinctness, the no-five-collinear condition, and
disjointness of the counted lines from the core.
The fixed retained pattern with its recorded certificates
has coordinate dimension O(b^(3/4)).

### The reconstruction gives a full-rank incidence subsystem

The determining-set result also has an infinitesimal form.
Keep two affine coordinate variables for every retained
point and fix the sampled core coordinates. A collinearity
equation is the determinant of the three homogeneous
coordinate vectors. With two fixed and distinct points
it is a linear equation for the coordinates of the third.

Order the unsampled points in three stages:

1. Recover outside points whose two witness secants have
   all endpoints sampled, using their two witness incidences.
2. Recover the remaining outside points, using one
   collinearity equation from each of the two identified
   clean lines. The two other points on each line were
   recovered at the first stage.
3. Recover each unsampled core label using its two chosen
   secants through the sampled partners and the recovered
   outside points.

In this order each pair of equations depends only on the
point being recovered and earlier coordinates. Its two
rows in the two coordinates of that point are the normals
to two distinct lines meeting at the point, hence linearly
independent. The square Jacobian in the unsampled
coordinates is block lower triangular with invertible
two-by-two diagonal blocks. Thus no nonzero infinitesimal
motion of the retained configuration fixes the sample.
This certificate uses only original collinearities,
without introducing variables for any reconstructed lines.

### The determining coordinates have bounded-degree formulas

The reconstruction has bounded algebraic degree even as
the number of points grows. Use homogeneous vectors and
the cross product both to join two points and to intersect
two lines. Give each sampled vector degree one. A witness
secant made from two sampled points has degree two, and
an outside point recovered from two such secants has
degree four. A clean line determined by two of these
outside points has degree eight. Intersecting two such
clean lines recovers a rich outside point with degree at
most sixteen. Finally a rich outside point and a sampled
partner determine a witness secant of degree at most
seventeen, so an unsampled core label is represented by
a vector of degree at most thirty-four.

These are formulas of bounded arity as well. A rich
outside point uses at most sixteen sampled labels, and
an unsampled core point uses at most thirty-four.
Substituting the formulas into the remaining incidence
conditions gives polynomial equations in the sampled
coordinates of degree at most 102, since each
collinearity determinant has three vector arguments.
The nonzero minors needed for distinctness and the
nonzero affine-chart coordinates give open conditions.
Thus each fixed retained pattern has a bounded-degree
presentation with only the sampled coordinates as
parameters. This describes the coordinates after a
pattern is fixed. The number of possible patterns and
the existence of realizations of these polynomial systems
remain separate issues.

### Independent determining coordinates admit a polynomial-height model

Suppose a retained pattern has a realization in which
the affine coordinates of its determining sample are
algebraically independent over the rationals. Substitute
the bounded-degree homogeneous reconstruction formulas
with sampled vectors in the chart (x,y,1). Every
collinearity that holds in this realization is then a
polynomial identity in the sample coordinates.

For each triple that is noncollinear, keep its nonzero
determinant as a polynomial to avoid. Also avoid zero
final chart coordinates and the numerators of the
differences of the two affine projections for each pair.
There are O(b⁶) such polynomials, since the total
number of points is O(b²), and each has degree at
most 102. Their product is nonzero and has degree
O(b⁶). A nonzero polynomial of total degree D cannot
vanish on a product grid with more than D choices for
each variable, by induction using the univariate root
bound. Thus all sample coordinates can be chosen as
integers of size O(b⁶) while keeping the full triple
incidence pattern and distinct projections.

The resulting homogeneous vectors have integer entries
of size O(b²⁰⁴), since each cross-product formula has
degree at most thirty-four and uniformly bounded
coefficients. The construction preserves distinct
points, the no-five-collinear condition, the chosen
witnesses and core-disjointness of the retained lines.
The signs of the determinants, and hence convex-hull
membership and betweenness, can change. Also, a
retained pattern with algebraic relations among all
possible determining samples need not satisfy the
independence hypothesis used in this construction.

### A robust determining sample must satisfy local algebraic relations

For a dense clean family, first prune to the retained
configuration above. Sample at rate p=b^(−1/8), and let
L=floor(b^(1/3)). For any one rich point and any forbidden
set of at most L core labels, deleting the certificates
that meet the forbidden set costs O(Lb) of its Θ(b²)
certificates. The overlap bounds still hold for the
remaining certificates. With this choice of p, the
Janson exponent is Ω(b^(1/2)). A union bound over the
O(b²) points and at most (b+1)^L forbidden sets gives
one sample of size O(b^(7/8)) that supplies a certificate
for every such avoidance request. The companion sampling
for reconstructing the core labels still applies.

Choose two sampled certificates per outside point in
sequence. Forbid any label used in at least
M=ceil(64t/L) previously chosen certificates, and forbid
the eight labels of the first certificate when choosing
the second for the same point. There are at most 16t
previous label occurrences, so the forbidden set has
size below L for large b. The two certificates at each
point have disjoint supports, and each sampled label
appears in at most M of the chosen certificates.

Only O(tM)=o(t²) pairs of reconstructed outside points
share a sampled label. Each such pair occurs on at most
one counted line. Also discard the at most 2t lines
chosen as reconstruction lines anywhere. Thus Θ(t²)
clean lines remain, with disjoint reconstruction supports
at all four points. On any one of these lines, the
determinant for three of the recovered
points is a nonzero polynomial in at most 48 sampled
labels that vanishes at the given configuration. To see
nonvanishing, vary one sampled endpoint in one certificate
of the first point, keeping the other sampled points
fixed. The associated remote point moves along its other
witness secant, which differs from the remote clean line.
The remote clean line therefore pivots about its second
remote point, which is off the other reconstruction line.
Their intersection moves along that other reconstruction
line, off the counted line through the two fixed recovered
points. This makes the determinant nonzero at a nearby
specialization. Each sampled label
belongs to the reconstruction supports of at most M
points and consequently to O(Mt) line constraints. Greedy
selection now gives Ω(L) vanishing nonzero determinant
polynomials on pairwise disjoint sets of sampled labels.
The result identifies explicit local algebraic dependencies
in a sublinear determining sample of any dense family.

In fact each of these determinants eliminates one scalar
sample coordinate rationally. The endpoint varied in the
nonvanishing argument appears exactly once in the
cross-product expression, since all six certificates for
the three points have disjoint label sets. The determinant
is therefore linear in that homogeneous endpoint vector.
On the affine chart it has the form ax+by+c, with a,b,c
polynomials in the other sample coordinates. At least
one of a,b is nonzero at the given configuration, by the
same movement argument with the other endpoints fixed.
Solve for the corresponding coordinate. Since the selected
determinants have disjoint supports, none of these formulas
uses a coordinate eliminated by another. Hence the same
retained configuration has a rational reconstruction from
at most 2s−Ω(b^(1/3)) scalar parameters, where s is the
size of this robust sample. Equivalently these selected
determinants give independent Jacobian rows already in
the sampled coordinates.

The size of the robust sample and the number of eliminations
can also be traded off. Let L tend to infinity with
L log b=o(b), and sample at rate

    p = (K L log b / b)^(1/4).

Deleting certificates that touch any L forbidden labels
still leaves Θ(b²) certificates per rich point, since
L=o(b). The Janson exponent is Ω(K L log b), so a
sufficiently large fixed K makes the union bound work
over all rich points and all avoidance requests. The
same load cap and disjointness argument then give
Ω(L) independent eliminations on a sample of size
O(b^(3/4)(L log b)^(1/4)). In particular, with sampling
rate b^(−1/8), taking L to be a sufficiently small
constant times b^(1/2)/log b strengthens the earlier
b^(1/3) count without increasing the sample order.
The low-load choice concerns occurrences of sampled
labels in reconstruction formulas. It does not impose
low degree on the original witness incidences.

### A matching of witnessing secants retains a constant fraction

After discarding the O(b³) lines with repeated core labels,
one can thin the outside set so that no two retained points
use the same chosen secant, at constant cost in the number
of remaining four-point lines. Fix two witnesses for each
outside point. Join two outside points in a conflict graph
when their chosen witnesses share a secant. This graph has
maximum degree at most two: each of the two secants of a
point can supply at most one other outside point. The four
outside points on a retained candidate line have no mutual
conflict, because their chosen core labels are disjoint.

Mark each outside point independently with probability one
half. Keep a point precisely if it is marked and none of its
conflict neighbors is marked. For any one of the clean
four-point lines, all its outside points are kept if they
are marked and all their external neighbors are unmarked.
There are at most eight such neighbors, so this event has
probability at least 2^−12. Linearity of expectation gives
a thinning that keeps at least this fraction of all clean
lines. Its chosen witness pairs form a matching on the
graph of core secants. The core itself is kept, so the hull
classification of every surviving line is unchanged.

Near saturation, first discard lines through outside
points with additional secants, as above. For those
remaining outside points the two chosen witnesses are
all their witnesses, so the matching property then
holds for actual secant incidences as well. If the
original count were a positive fraction of t², a constant
fraction would survive and the retained point set would
still have size Ω(t), since each four-point line consumes
six point pairs. Hence an upper-bound proof can work
with a matching of witnessing secants at the cost of
a constant change in the core-size parameter.

### A dense family forces complete grids of witness pairs

Assume a sequence of configurations has Ω(t²) core-disjoint
four-point lines in one hull case with b²≤Ct. Remove repeated
labels and thin to a matching of chosen secants as above.
Order the four outside points on each counted line, the two
witnesses at each point, and the endpoints within each witness.
Give every core point an independent uniform color from
sixteen colors. The line survives with the prescribed
color in each ordered role with probability 16^−16,
since its sixteen labels are distinct. Some coloring
therefore retains Ω(b⁴) lines with disjoint role classes.

For the first two outside roles, retain only the ordered
endpoints of the first witness at each point. A pair of
endpoints determines a unique retained outside point,
because the chosen secants form a matching. Thus each
surviving line maps injectively to a tuple in a product
of four core color classes. The relation occupies a
positive fraction of that product, with all four classes
of size Ω(b).

For every fixed m, such a dense relation contains a
complete product of four m-element subsets for all
sufficiently large b. To see this, count m-element
subsets of the fourth class in each fiber over a triple
of the other classes. A positive fraction of the triples
have fibers of size Ω(b), and hence an averaging over
the m-element subsets gives one whose common neighborhood
is a dense relation on the other three classes. Repeat
until one class remains, then take any m of its surviving
elements.

The first two factors of this box give m² distinct
outside points P, and the last two give m² distinct Q.
Every line joining an element of P to an element of Q
contains one point in each of the two remaining outside
roles. These m⁴ lines are distinct: a second P or Q on
one of them would give at least five points. Moreover
each of P and Q comes from a complete bipartite grid of
core secants with distinct chosen outside points. Thus
excluding these finite grids for one fixed m would
suffice for the subquadratic bound. The present reduction
does not bound how many points the two extra roles use.

### Every fixed witness grid occurs at saturation

Fix m and choose four disjoint classes of m rational core
points with no three collinear. Each pair from the first
two classes defines a distinct carrier for a point of P.
Use pairs from the last two classes as carriers for Q.
Place one point on each carrier in succession, avoiding
all other carriers and all existing pair lines except
its own carrier. Hence among these points and the initial
core, the only collinear triples lie on the designated
carriers. The P–Q connectors are distinct and each
contains exactly its two designated points.

Place two more points on each connector in succession.
Avoid the other connectors and all existing pair lines
except the designated connector. Thus each connector
gets its two extra points, with the extra points distinct
across connectors. Append a fresh core endpoint pair on
one new line through each P and Q point and on two new
lines through each extra point. At each step choose the
new line through its intended point avoiding every other
existing point. Then choose its two endpoints avoiding
every existing pair line. No collinear triples arise
apart from the designated triples on witness secants
and the triples on the four-point connectors. In
particular, the core has no collinear triple, every
outside point has exactly two core secants, and every
connector misses the core. Fresh endpoints can be given
their prescribed witness-role colors since each is used
for just one outside point.

For the interior construction, place each P or Q point
in its original carrier segment. Put each extra point
between the P and Q points of its connector. Choose the
fresh endpoints on opposite sides of their intended
point. Each outside point is then strictly inside
the convex hull of its two crossing witness segments.
For the exterior construction choose the initial core
above y=0 with nonhorizontal carriers. Extrapolate P
and Q below y=0 and put both extra points between them.
Choose nonhorizontal fresh witness lines with both
endpoints above y=0. All the choices impose open
interval or ray constraints on the point selections,
so the finite exclusions allow rational coordinates.

The seed has e=4m+4m²+8m⁴ core points and 2m²+2m⁴
outside points. Apply the saturation completion with
b=2e, using new core points above y=0 in the exterior
case. The earlier cycle and insertion bounds apply
since e≥16. After rational perturbation and integer
scaling the witness grids persist at t=b(b+1)/2.
Thus the grid pattern extracted above occurs for every
fixed m in both hull cases, even at exact saturation.
The m⁴ exhibited connectors are of order √t in this
construction. A stronger extraction needs information
that this construction lacks, such as reuse of the
third and fourth points across different connectors.

### Density forces four witness grids with distinct cross-pair lines

Use the sixteen colors and the surviving lines from the
dense-family argument. Form a graph on the four outside
roles by replacing each surviving line by the six edges
on its four points. The resulting copies of K₄ are
edge-disjoint because two points determine a line. The
graph has Θ(b²) vertices after discarding isolated vertices
and Ω(b⁴) edge-disjoint K₄ copies. Hence it has Ω(b⁸)
copies of K₄ by the
[graph removal lemma](https://annals.math.princeton.edu/2011/174-1/p17).
Each copy has one point from each role.

Discard a copy if three of its vertices lie on one
line. Its edges are supported by surviving lines, so
the collinear triple belongs to one of those lines.
There are O(b⁴) such triples and at most O(b²) ways
to extend each to a copy. Thus Ω(b⁸) copies remain.
Map one such copy to the eight endpoint labels of the
first witness of each point. The map is injective by
the matching property, so the resulting eight-part
relation is dense. The same iterated fiber argument
gives a complete product of eight m-element sets for
every fixed m and sufficiently large b.

This gives four m-by-m witness grids. Every cross-role
pair from the grids lies on a surviving four-point line,
and every such line contains exactly two grid points.
Indeed a third point from a different role would give
a discarded triple in some tuple of the complete
product. A third point from the same role as one of
the pair is excluded by the one-point-per-role property
of the surviving lines. The 6m⁴ cross-role pairs
therefore give distinct lines, each grid point
belonging to 3m² of them.

The previous finite construction also extends to this
pattern. Use eight initial core classes for the four
grids, then place two fresh outside points on every
cross-role connector and give them fresh witness
endpoints of the two missing roles. The same finite
avoidance and saturation arguments apply. This
strengthens the necessary consequence of density to
reuse in all four roles. A fixed box still leaves
room for fresh unused points on every extracted line.

### Quantitative size of the extracted grids

For an r-part relation of fixed positive density d with
each class of size at least n, the fiber argument gives
a complete product with side length
Ω((log n)^(1/(r−1))) for r≥2. At a stage with current
density dᵢ, at least a dᵢ/2 fraction of the fibers in the
last remaining class have size at least dᵢ/2 of that
class. For a uniformly chosen m-subset of the class,
the probability that it is contained in any such fiber
is at least (dᵢ/4)^m provided m≤dᵢ n/4. The expected
density of its common neighborhood is therefore at
least (dᵢ/4)^(m+1), and some choice reaches that density.

Put Lᵢ=log(4/dᵢ) and start from d₀=d. Each choice can
be made with Lᵢ₊₁≤(m+1)Lᵢ+log 4≤(m+2)Lᵢ, and
Lᵢ≤(m+2)^i log(4/d). Choose m so that
(m+2)^(r−1) log(4/d)≤(log n)/2. All intermediate
densities are at least 4/√n under this bound, so the
condition on m holds for large n. After r−1 choices
at least √n vertices remain in the final class, enough
to take m of them.

With the four endpoint classes this gives grids of
side Ω((log b)^(1/3)) and Ω((log b)^(4/3))
cross-connectors. With the eight endpoint classes the
side grows as Ω((log b)^(1/7)), and every grid point
lies on Ω((log b)^(2/7)) of the distinct extracted
lines. These rates are still within the range of the
generic saturation constructions, which use Θ(m⁴)
core points to manufacture a pattern of side m.

## Generic conic cores

On the parabola with algebraically independent parameters,
a core-disjoint line contains at most three intersections
of secants. This also applies after a projective change
of coordinates to another nonsingular conic. Three can
occur via [Pascal’s theorem](https://math.ucr.edu/~res/progeom/pgnotes07.pdf#page=27).

Use homogeneous order (z,x,y), so the secant of parameters
u,v has line vector (uv,−u−v,1). Form each outside point
by crossing two secant vectors. Fix the two secants of
P as the pairs 01 and 23. For a second point Q, choose
each possible subset of the four existing labels and
append consecutive new labels to make four endpoints.
Test all three pairings. Omit Q if it repeats P or
shares a secant with P, since in the latter case PQ is
that secant. There are 41 remaining Q patterns.

For the third intersection R, repeat the same endpoint
and pairing enumeration starting with the labels already
used by P and Q, omitting P and Q themselves. This gives
8,525 cases. Specialize the parameter vector at

    190 734 -602 860 976 104 892 -266 -44 -901 358 31

and compute the determinant of the three intersection
vectors using integer arithmetic. For 33 Q patterns
every determinant is nonzero. For the other eight
patterns exactly one determinant is zero, and its R
uses only labels already present in P and Q. In all
eight cases the six pairing edges form a hexagon and
the pairings are its opposite sides. For instance
Q uses 04 and 25, R uses 15 and 34, and the hexagon
has cyclic order 0,1,5,2,3,4.

A nonzero specialization excludes an identically zero
determinant. Algebraic independence therefore excludes
each of the rejected collinearities. Since the only
survivor for each Q uses no new labels, relabeling points
outside the support cannot produce further survivors.
This leaves at most one third point on any such PQ,
ruling out four-point lines. The argument imposes
genericity only on the conic parameters. Special
parameters can make other determinants vanish.

## Cores on higher-degree curves

Let the core points be chosen generically on an absolutely
irreducible real plane curve of degree m≥3 with a smooth
real point. A secant vector is multilinear in its two
endpoints, and the intersection vector of two secants
with disjoint endpoints is multilinear in all four.
Consequently the collinearity determinant for three
outside intersections has degree in each core point
at most the number of the three supports containing it.

A nonzero polynomial with degree less than m in every
point variable remains nonzero when restricted to the
product of the curve. For one variable this follows by
Bézout, since the real smooth arc is infinite and a
polynomial of smaller degree cannot contain the curve.
For several variables, take a basis of the polynomials
of degree less than m. Their restrictions are linearly
independent. Products of such functions in independent
variables are again linearly independent, by applying
linear independence to one variable at a time.
[Bézout’s theorem](https://www.dpmms.cam.ac.uk/~dr508/alg_geomII_2023.pdf#page=45)

If m≥4, every nonzero collinearity determinant from the
generic-plane argument stays nonzero on the product.
Thus there is again no core-disjoint four-point line.
For m=3, the same restriction argument applies whenever
the three supports have empty common intersection. The
remaining cases also rule out a collinear triple of
distinct outside points on a nonsecant.

Write the outside points as Pᵢ = Vaᵢ ∩ Lᵢ, where V is a
common core point and Lᵢ is the opposite chord. The aᵢ
are distinct, as are the Lᵢ, since a repeated secant
would already contain two of the Pᵢ. With the other
core points fixed, the collinearity determinant F(V)
is a homogeneous cubic in V. If collinearity held
generically on the curve, Bézout would force F to be
identically zero or a scalar multiple of the curve's
equation for generic choices of the other points.

If the Lᵢ share endpoints pairwise, they form a star or
a triangle. For a star centered at W, choose coordinates
with W = (0:0:1). Each intersection vector has its first
two coordinates linear in x,y with no z terms, because
its chord passes through W. Thus F vanishes to order
at least two at W, a smooth curve point. Also F is
nonzero. Specialize V to a generic point of Wa₁. Then
P₁ = W, and the two other points are away from W on
distinct chords through W. Here and below, the fixed
core points have no three collinear. For a triangle,
any aᵢ outside the vertex set appears nowhere else, so
varying it on the cubic with everything else fixed moves
Pᵢ along Lᵢ. A fixed nonsecant through the other two
points cannot contain all these positions. If all the aᵢ
are vertices, each must be opposite its own chord. In
coordinates with the vertices as coordinate points, the
Pᵢ have representatives (0,y,z), (x,0,z), (x,y,0).
Their determinant is 2xyz, which is nonzero for generic V.

Otherwise two opposite chords have disjoint endpoints.
Their intersection S lies off the cubic generically.
Fix one chord and an endpoint of the second, then vary
the remaining endpoint of the second chord. Each of the
finitely many intersections of the first chord with the
cubic forces that endpoint onto a fixed line. At V = S,
both corresponding intersection vectors are proportional
to S or zero, so F(S) = 0. It remains to show F is nonzero
for generic choices of the other core points.

- If V is the only common core point, some coefficient
  of F is nonzero by the generic-plane result, and every
  other core variable has degree at most two in that
  coefficient. The restriction argument preserves it.
- A second common point W must be exactly one partner,
  say a₁. Otherwise all three opposite chords would pass
  through W. Thus L₂ and L₃ pass through W while L₁ avoids
  W. If a₂ lies off L₃, specialize V to a generic point
  of Wa₂. Then P₂ = W, P₁ is on Wa₂ away from W, and P₃
  is off Wa₂ because Va₃ does not pass through W. The same
  argument with indices exchanged applies if a₃ lies off L₂.
  In the remaining case use affine coordinates with W at
  the origin, L₂ and L₃ the coordinate axes, a₂ = (0,1)
  and a₃ = (1,0). For V = (x,y), the other two points are
  (x/(1−y),0) and (0,y/(1−x)). Their join meets WV at
  (x,y)/(2−x−y). This intersection moves as V varies on
  a generic fixed line through W, whereas P₁ = WV ∩ L₁
  stays fixed. Hence F cannot vanish identically.

This excludes core-disjoint four-point lines on generic
cubic cores as well. Special points on these curves can
still satisfy additional incidences.

## Bernoulli cofactor screen for A284760

The exact H1 leaf requires quartic nondivisibility for odd n > 1
with no aligned proper divisor. [QuarticPairing.lean](problems/a284760/QuarticPairing.lean)
checks the two-even-moment test at any divisor of n⁴ and the scaled
residue-block expansion. For n = qt with q coprime to 6 and t, Lean
checks that q⁴ divides the original sum exactly when the local bracket
of two moments of length q is divisible by q³. The complete residue
sum over a prime field also checks. The local criterion and the
prime-field identity depend only on `propext`, `Classical.choice`
and `Quot.sound`.
Lean checks a necessary congruence for the exact A284760 premise:
at every prime divisor p ≥ 5, S_(n−3)(p) must vanish modulo p³.
For the exceptional class n−3 ≡ 2 mod p−1, the weaker lift first
forces vanishing modulo p². Doubling the complete residue system
expresses this moment in terms of a carry sum. Reducing the carry
sum to exponent one forces the second moment to vanish modulo p²,
contradicting the exact sum of squares. This removes the exceptional
class from the prime-cube test. The axiom audit allows only the
standard three axioms. The separate H2 equivalence has
[queued receipt 26818](https://lefttosolve.com/r/26818).

The carry identity now works for every multiplier coprime to p. For
k ≥ 2 with p ∤ k and p−1 ∤ k, Lean checks that passing the prime-square
test implies the same divisibility at every forward shift by p−1.
Expanding a unit's p-th power modulo p³ then shows that the full moment
residue modulo p³ stays constant under every forward shift by p(p−1).
The totient formula for p² transfers the square test to the least
representative modulo p(p−1). If that representative is at least two,
Lean verifies the cube test is equivalent at the original and reduced
exponents. For the A284760 exponent n−3, each p ≥ 5 dividing n
forces the representative to be at least two, since p divides three
plus the representative. For squarefree odd n ≥ 7, Lean now checks
that the reduced cube tests, together with the exclusion of prime
factors below five, are necessary and sufficient for quartic
vanishing. Lean also verifies that all these reduced tests can use a
single residue modulo the lcm of the periods p(p−1). Alignment for
squarefree divisors supported on those primes depends on the same
common modulus. The axiom audit passes with only the three standard axioms.

A kernel-checked finite certificate now rules out all prime divisors
from 5 through 97 for odd n ≥ 7, including nonsquarefree inputs.
It tests only exponents p*j−3 where j is odd and 1 ≤ j < p.
For the primes from 101 through 197, a verified recurrence advances
each base’s power by multiplying by i^(2p) modulo p³ between
consecutive admissible exponents. The least-prime-factor bound then
excludes every odd composite below 199². The axiom audit passes with
only the three standard axioms.

The obstruction at 3 and the exact prime-power cube test now check.
The stock checker accepted the [local-tests reduction](reductions/oeis-a284760.R2.H2.R1.H1.R1.lean)
and its [analytic child](proofs/oeis-a284760.R2.H2.R1.H1.R1.H1.lean).
The local-tests reduction landed in [PR #207709](https://github.com/lefttosolve2/open-math-agents/pull/207709).
The analytic child passed the checker against the landed bytes and
was filed under [receipt 50616](https://lefttosolve.com/r/50616). The unbounded child asks whether all local tests can
hold in the absence of an aligned proper divisor.

Lean checks the converse to the local tests using prime factorization.
For odd n ≥ 7, exact prime-power moments together with 3 ∤ n
characterize quartic vanishing. The separate prime-cube tests then
follow. For squarefree n the prime-cube tests alone suffice, and
alignment at a prime p dividing a proper divisor d reduces to
n ≡ d mod p−1 because both sides are already zero modulo p.
In particular, Lean checks that every proper power p^a with a ≥ 2
has the aligned proper divisor p, so these inputs do not satisfy the
unbounded child’s no-alignment premise.
For distinct primes p < q, Lean verifies that an aligned proper divisor
exists exactly when q ≡ 1 mod p−1. With p ≥ 5, a semiprime counterexample
is equivalent to failure of that congruence and vanishing of the two
prime-cube sums. Their exponents are p*(((q−1) mod (p−1))+1)−3
at p and p*q−3 at q. The axiom audit passes with only the three
standard axioms.
The prime-cube test can reduce the exponent modulo the totient of p³
by summing over the nonzero residues.

Lean also checks that the prime-cube moment along a Fermat-period
progression is quadratic in its progression index. For a product c*q
with q prime and c ≥ 5, use the three moments at c−3, c−3+(q−1) and
c−3+2(q−1), with binomial weights from c. The identity applies to
composite cofactors as well. A separate computation at the 631 irregular
pairs for primes through 10,000 found that the progression index k
is always a root for initial exponent k. The quartic condition instead
requires index k+3 modulo q. Only (6263, 3286) passed that test.
The carry argument now proves the automatic root at k in Lean for
every square-surviving nonexceptional class with p ∤ k. Subtracting
that root from the required value gives the criterion
Δ₁+(k+1)Δ₂ ≡ 0 mod p³, where Δ₁ and Δ₂ are the first and second
differences of the three moments. For k < p, Lean eliminates Δ₂:
the cube test requires 2(k+1)S_k + k(k+3)Δ₁ ≡ 0 mod p³.
This uses just the moments at k and k+(p−1). Direct cube sums
agreed with this test at all 631 screened pairs.

The general Faulhaber remainder bound now replaces each of those two
moments by q times its Bernoulli number modulo q³. For an irregular
index k at a prime q, the admissible cube class requires the numerator of
`2(k+1) B_k + k(k+3)(B_(k+q−1) − B_k)` to be divisible by q².
The condition applies at every prime divisor q of an odd quartic-zero
input, with k = (n−3) mod (q−1). For a product c*q with odd c ≥ 7
and c < q, the index is c−3 even when c is composite.
Exact Bernoulli arithmetic matched the direct sums on all 631
screened pairs. At the surviving pair (6263, 3286), the Bernoulli
residues modulo 6263² are 20,072,915 and 32,955,906. Another
136 direct checks matched across different exponent periods.

The prime-power calculation now gives an exact criterion for every odd
n ≥ 7, including nonsquarefree inputs. Quartic vanishing holds exactly
when every prime p dividing n is at least five, neither n−3 nor n−5 is
divisible by p−1, and n² divides the numerator of B_(n−3). Lean proves
this by identifying the cube test on p^a with p^(2a) divisibility of
that numerator and combining the exact prime powers. Direct arithmetic
matched the Faulhaber remainder and cube test in 1,044 prime-power checks.

When there is no aligned proper divisor and p² divides n, Lean also
requires p³ to divide the numerator of B_e for
e = p²(k+3)−3 and k = (n−3) mod (p−1). The exponent e is the least
nonnegative residue of n−3 modulo p²(p−1). The quintic test gives
vanishing of the moment on a block of length p² modulo p⁵. The
Faulhaber remainder then gives the numerator condition at this
p-dependent index. Direct modular sums and exact Bernoulli arithmetic
agreed in 62 tests through p = 37.

[RepeatedPrimeMoments.lean](problems/a284760/RepeatedPrimeMoments.lean)
rewrites the same fifth-power test using two truncated Fermat-period
expansions. With c = (k+3)(p+1), the upper sum keeps terms of degrees
0–3 in i^(p−1)−1 and uses base exponent k. The lower sum keeps degrees
0–1 and uses k−2. Both run over i = 1 through p−1. A nonzero combined
residue excludes the repeated prime in that class. Independent
arithmetic matched 97 direct block sums and the existing 6263
certificate, whose scaled residue is 4847·6263⁴ modulo 6263⁵.

For a fixed odd cofactor c ≥ 7 smaller than p, Lean verifies that
the two short Bernoulli tests for c·p^a depend only on c−3 for every
a ≥ 1. For a ≥ 2 the canonical fifth-power exponent is always
p²c−3. A nonzero short-form residue at that exponent therefore
excludes the entire repeated-power family for that pair (c, p).

[CanonicalBernoulli.lean](problems/a284760/CanonicalBernoulli.lean)
uses the landed Kummer transfer to give an exact local test at every
prime power p^a. Set k = (n−3) mod φ(p^(2a)). The original numerator
condition at p is equivalent to p^(2a) dividing the numerator of B_k.
Under the same two nonexceptional-class conditions this is equivalent
to the length-p^a moment at k vanishing modulo p^(3a). For n = p^a·t,
the representative is p^a·(1 + ((t−1) mod (p^(a−1)(p−1))))−3.
The full classification was replayed against the exact landed proof
blob `aef07b81fb`, with only the three standard axioms. Exact
arithmetic confirmed the reduced-index tests in 81 cases with a
strictly shorter exponent. [Landed Kummer proof](https://github.com/lefttosolve2/open-math-agents/pull/41751)

For a p² block and even exponent e ≥ 6 with p−1 not dividing e−4,
Lean extends the fifth-power identity to modulo p⁶. The sixth-power
version uses five terms in the upper Fermat-period expansion and
three in the lower. At a quartic zero the exceptional fourth
predecessor cannot occur, since the base index would be four and
B₄ has numerator −1. With the landed Kummer transfer the short
residue at the canonical exponent modulo φ(p⁴) must vanish at every
squared prime divisor. The short formula matched 320 direct block
sums and detected nonzero sixth digits in three sample blocks whose
scaled sums vanished modulo p⁵.

Lean also checks the lift from a block q = p^a to p·q modulo
p^(4a+1). For p ≥ 7 and even k ≥ 6, six times the lifted moment is
six times p times the q-block moment plus the correction
k(k−1)p q²(p²−1) times the q-block moment at k−2.
At a cubed prime this gives the full ninth-power precision. When
k−4 is nonexceptional, Lean reduces the correction to the p-block
moment at k−2 with coefficient k(k−1)p⁶(p²−1). This supplies a
necessary ninth-power test at the canonical exponent modulo φ(p⁶)
for every cubed prime divisor. The direct computation matched 88
lift cases and 60 prime-block corrections.

For p ≥ 11 and even k ≥ 8, Lean verifies the squared-block
identity modulo p⁸ when k−6 is nonexceptional. The coefficients
of the prime-block moments at k, k−2 and k−4 in 60 times the
squared-block moment are 60p, 10k(k−1)p³(p²−1) and
4·choose(k,4)·p⁵(p²−1)(3p²−7). Combining this with the ninth-power
lift eliminates the squared block entirely. The cubed-block
coefficients are 60p², 10k(k−1)p⁴(p⁴−1) and
4·choose(k,4)·p⁶(p²−1)(3p²−7). The three short Fermat-period
expansions take seven, five and three terms. The exceptional
base indices four and six are excluded by their Bernoulli
numerators, so the short test applies to every cubed prime
divisor of a quartic zero. The canonical application was replayed
against the landed Kummer proof. Direct arithmetic matched 338
squared blocks, 148 cubed blocks and 41 short expansions at
canonical cubed-prime exponents.

[PrimePowerMomentEvaluator.lean](problems/a284760/PrimePowerMomentEvaluator.lean)
computes the same moments modulo p^m for arbitrary multiplicity.
At each lift from p^a it keeps the binomial corrections through
floor((m−1)/a) and caches the needed lower exponents. The evaluator's
correctness holds for every exponent, including zero. For odd n ≥ 7,
the exact factorization and canonical moments decide the original
quartic divisibility test. Lean checked this equivalence with the
landed Kummer proof using only the three standard axioms. The
evaluation at p = 11, a = 4, m = 12 and k = 7567 returned
2263415424479, matching a direct modular sum. At multiplicity ten
and exponent 11^19−3, Lean execution matched a separate Python
block recurrence. A small moment also replayed in the kernel.
The larger direct kernel replay of the evaluator exceeded the
checker's memory cap.

For odd t in cofactor class r modulo p−1, Lean verifies a stabilized
Bernoulli numerator test at every precision 2 ≤ v ≤ 2d. If
1 ≤ r ≤ p−1, then quartic vanishing at n = p^a·t with
a ≥ max(d, v−1) forces the p^d-block moment at exponent
p^(v−1)r−3 to vanish modulo p^(d+v). A single nonzero residue
excludes the entire tail of multiplicities in that class. Taking
d = ceil(v/2) gives the smallest block in this argument. At odd
precision the modulus and starting exponent are both lower than
in the precision-2d test on the same block. Lean checked the
general result with the landed Kummer proof. The input form in
[CanonicalBernoulli.lean](problems/a284760/CanonicalBernoulli.lean)
takes only the divisibility hypothesis p^a ∣ n and computes the
positive representative r as ((n−1) mod (p−1))+1. It uses
p^a ≡ 1 modulo p−1 to recover the cofactor class. Direct modular sums
agreed with Lean execution at v = 3 and v = 5, returning residues
56,870 for (p, d, r) = (11, 2, 7) and 931,866,584,098 for
(p, d, r) = (37, 3, 35). At v = 4, the known surviving cube
class (6263, 3289) yielded the nonzero residue
2,341,267,203,305,803,152,553 modulo 6263^6 in both Lean and an
independent block recurrence.

For a cubed prime divisor, the canonical exponent modulo φ(p⁴)
equals p³r−3 with r the positive representative of n modulo p−1.
Lean substitutes this into the short sixth-power test. Two
prime-block sums now suffice for this test on the entire
multiplicity tail, using only the verified divisor p³ and the
residue class of n. The vanishing implication uses the Kummer transfer.

[CofactorExponentPeriod.lean](problems/a284760/CofactorExponentPeriod.lean)
reduces the exact local tests at the primes of an odd cofactor c
in c·p^a, for p > c ≥ 7, to one finite exponent period. The period
can be any positive L with p^L ≡ 1 modulo the aligned cofactor
modulus. Euler's totient of that modulus always works. A zero
exponent residue makes c aligned and can be omitted on the unaligned
branch. If every remaining residue fails the cofactor test, the
family is excluded. The executable test uses modular exponentiation
and the closed prime-power totient formula without constructing p^a.
The landed Kummer proof supplies the exact local tests. Lean and a
direct computation agreed for c = 6263 and p = 7433 at exponents 7,
3007 and 8, and for c = 49 and p = 67 at exponents 5 and 257.
For the first pair Lean also proved period 60. Evaluation of all
60 residues returned only 7, matching the independent congruence
calculation at 6263.

For primes that divide the cofactor's local modulus M, pure
periodicity from exponent zero can fail. The cofactor check now
accepts a prefix followed by a cycle. If powers at exponents s and
s+L agree modulo M, all later cofactor checks reduce to that cycle.
Lean proves that a repeat occurs with s+L ≤ M and checks how a
certificate for the prefix and cycle excludes every positive exponent.
For c = 23 and p = 11 the modulus is 506. Lean checked s = 1 and
L = 22 and excluded every input 23·11^a with a ≥ 1 using only the
cofactor checks and the landed Kummer proof.

For prime p the earliest power cycle starts at b = v_p(M). After
that prefix, the positive periods are exactly the L with
p^L ≡ 1 modulo M/p^b, so φ(M/p^b) supplies a certified period.
When p does not divide the cofactor, Lean computes b as the maximum
of v_p(q−1) over prime divisors q of the cofactor. For c = 23 and
p = 11 this gives b = 1 and φ(506/11) = 22.

The cofactor can be canceled before computing the cycle. Lean shows
that the full local congruences for c·x and c·y are equivalent to a
single congruence for x and y modulo the alignment modulus of c.
For c = 23 this reduces the modulus from 506 to 22. At p = 11 the
cycle starts at exponent 1 with period 1, so two checked residues
suffice to exclude the entire family.

On the unaligned branch, Lean now lets the finite certificate
skip any prefix or cycle representative whose power is 1 modulo
the alignment modulus. Such a representative would make c aligned
at the original exponent as well. This works even for primes
dividing the alignment modulus. For c = 23 and p = 11, Lean
excluded every positive exponent using only the cofactor test
at exponent 1. The aligned representative at exponent 0
required no cofactor test.


The cycle also preserves alignment at every divisor of c. A
certificate on the branch with no aligned divisor inside c can
therefore skip any representative that aligns one of its divisors.
For c = 77 and p = 17, the cycle has four representatives.
Exponent 0 aligns 77, and exponents 1 and 3 align 7. Lean checked
the cofactor test only at exponent 2 and excluded all inputs
77·17^a on this branch.


The representative check is now executable. It tests divisors of c
using modular exponentiation at their alignment moduli. A single
Boolean certificate accepts each representative with an aligned
divisor or failing cofactor moments. Lean checked all four rows
for c = 77 and p = 17 with this combined test.


For n = c·p^a with p coprime to c, an aligned proper divisor
containing p² must use all a copies of p, and its complementary
factor s divides c and satisfies p^(a−1) < s. Therefore once
p^(a−1) ≥ c and a ≥ 2, every aligned proper divisor divides c·p.
Lean verifies an exact Boolean check on that fixed set, with
exponent a−1 and cofactor c·p. For n = 77·17^6 the kernel
checks that the set contains no aligned proper divisor.


A single certified cycle modulo the lcm of the alignment moduli
of c and c·p now checks the full large-exponent branch. At each
representative, Lean tests alignment among divisors of c·p and
the local moments at the primes of c. Either an aligned proper
divisor or a failed cofactor moment eliminates that representative.
For c = 77 and p = 17 a four-row certificate covers every a ≥ 3
on the branch with no aligned proper divisor.


A finite prefix certificate joins that cycle to cover every
positive exponent. Each initial input either fails the complete
local test or has a proper aligned divisor. For c = 77 and p = 17,
Lean checked the complete local test at a = 1 and a = 2 and
reused the four-row cycle from a = 3 onward.


[DominantPrimePower.lean](problems/a284760/DominantPrimePower.lean)
combines the periodic cofactor test and the exact local moment at p
into an equivalence for c·p^a with p > c ≥ 7 and a ≥ 1. The exponent
c·p^a−3 is already below the local totient at p. A nonzero stabilized
residue at precision v excludes every exponent at or above
max(d, v−1), and the combined exact test handles the positive
exponents below that threshold. The equivalence and the finite
prefix and tail rule were checked with the landed Kummer proof.
A complete kernel example at c = 7 and p = 11 used precision three
to exclude every positive exponent, checking exponent one separately.

The exact split and the finite prefix and tail rule also work when
p is smaller than its coprime odd cofactor c. In that case the prefix
uses the least exponent modulo φ(p^(2a)), and the tail uses the positive
representative of c modulo p−1. For c = 49 and p = 11, Lean checked
the residue 517 modulo 11³ at d = 1 and v = 2. The tail starts at
a = 1, so it excludes every positive exponent without any prefix cases.

For any fixed odd c ≥ 7, a single certificate now covers every
adjoining prime p ≥ 7 coprime to c. It checks primes up to c and
the larger divisors of the numerator of B_(c−3). Each prime can
use either the cofactor cycle or the finite prefix and stabilized
tail. At c = 11 the candidate set is {7}. Lean checked its
four cofactor residues and excluded the entire family using the
landed Kummer proof.

Before checking cycles or tails, the candidate list can also be
filtered at every prime p by the short Bernoulli index
k = (c−3) mod (p−1). Lean proves that k ≥ 4 and that p must divide
the numerator of B_k for every positive exponent, even when p < c.
This leaves {691} for c = 15 and {283, 617} for c = 23. The kernel
checked that the list is empty for c = 13, which excludes every
adjoining prime p ≥ 7 coprime to 13 without cycle or tail checks.

[BernoulliTable.lean](problems/a284760/BernoulliTable.lean)
verifies a bottom-up evaluator that reuses the earlier Bernoulli
entries. The checked table made the full c = 23 candidate search
fit in the kernel after direct recurrence replay hit the memory cap.
Lean verified that the refined list is {283, 617} and certified the
cofactor cycles at both primes. This excludes every positive exponent
at every adjoining prime p ≥ 7 coprime to 23, without an unaligned
hypothesis. The computed B_100 also agreed with FLINT.

For c = 6263 and p = 7433 the independent packed certificate
proved that 7433 does not divide the numerator of B_6260.
[Factor6263Powers.lean](problems/a284760/Factor6263Powers.lean)
applies this to exclude every positive exponent, including those
in the class that passes the test at 6263.

For each fixed odd cofactor c ≥ 7,
[DominantPrimePower.lean](problems/a284760/DominantPrimePower.lean)
puts every possible dominant prime p > c in the same finite list for all
positive exponents. The list consists of the prime divisors above c of the
numerator of B_(c−3). A certificate for the whole list may use either
a periodic cofactor exclusion or an exact finite prefix and a nonzero
stabilized tail for each prime. Lean checks the resulting exclusion theorem
with the landed Kummer proof. The candidate lists evaluate to {691}
for c = 15 and {283, 617} for c = 23. At c = 25 the exact
refined list is {131, 593}. Both candidates have a period-four
cofactor certificate, so Lean excludes every positive adjoining
prime-power exponent at c = 25.
The same method gives candidates {103, 2294797} at c = 27 and
{657931} at c = 29, excluded by cycles of lengths three and two,
respectively. The combined theorem excludes every odd cofactor
7 ≤ c ≤ 29 adjoining a coprime prime power p^a with p ≥ 7 and
a > 0. The remaining nonempty lists below c = 23 occur at
c = 15, 19 and 21 and are each resolved by a cofactor cycle.

The fixed-cofactor screen theorem packages this into a single
obligation over prime divisors of the numerator of B_(c−3) above c.
One nonzero short-form residue per such prime excludes all exponents
a ≥ 2 for that cofactor.

[AlignedQuarticTransfer.lean](problems/a284760/AlignedQuarticTransfer.lean)
shows that a squarefree aligned divisor at least seven inherits
quartic vanishing even when the original input has repeated factors.
A minimal quartic zero therefore has no aligned proper squarefree divisor.

[Factor6263Aligned.lean](problems/a284760/Factor6263Aligned.lean)
applies this to aligned pairs 6263·q, which require q ≡ 3289 modulo
6262, q dividing the numerator of B_6260 and q ≥ 2,508,089 by the
certified cofactor bound. In the three-prime branch 6263·q·r, with
6263 < q < r, if 6263·r is aligned then
r = 6263t+1 and q is 3131t+1 or 6262t+1, where t ≡ 3288 modulo 6262.
Lean checks this equivalence on the quartic-zero branch and checks
composite witnesses for the first 42 parameter rows in both families,
so r ≥ 1,667,786,797. The
[numerical sieve](problems/a284760/screen_6263_aligned_pairs.py)
found 139,035 and 65,705 prime pairs in the two respective families
through r = 10¹⁵. None of their larger primes divides the numerator of
B_6260.

The [composite Bernoulli reduction](reductions/oeis-a284760.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean)
splits the composite local-test hypothesis into squarefree and
repeated-prime cases of this criterion. The stock checker accepted
the exact 74,218-byte file against the staged parent split. Filing
requires the parent split to land on upstream main.

For odd squarefree n, Lean also proves the converse: the two Bernoulli
divisibility tests at every prime divisor characterize quartic vanishing.
For three distinct primes p < q < r, all at least five, the indices can
be read directly from the cofactors qr, pr and pq after subtracting
three and reducing modulo p−1, q−1 and r−1 respectively.

At a prime divisor p, alignment is equivalent to the endpoint index
k = p−3. Its local cube test is then exactly p² dividing the numerator
of B_(p−3). A composite on the branch with no aligned proper divisor
therefore needs k ≤ p−5 at every prime divisor.
[AlignmentBounds.lean](problems/a284760/AlignmentBounds.lean) also
shows that an aligned proper divisor d with least prime p and cofactor
s > 1 requires p^(v_p(d)−1)(p−1) to divide s−1.

For an aligned divisor p*q with primes p < q, the two cofactor moduli
are p−1 and (q−1)/gcd(q−1,p). If the cofactor s is below q, alignment
forces p to divide q−1 and q ≤ p(s−1)+1. Thus for three distinct primes
p < q < r with r > p*q, the only possible aligned proper divisors are p,
q and p*q. [BernoulliTriples.lean](problems/a284760/BernoulliTriples.lean)
uses this to give an exact finite criterion for fixed p and q. Screen
the prime factors r of the numerator of B_(p*q−3) above p*q using the
three Bernoulli tests and those three alignment conditions.

The general fixed-pair search adds primes q < r ≤ p*q to the
Bernoulli factors and uses the five possible alignment conditions
(the divisor q*r never aligns). The analogous
[semiprime criterion](problems/a284760/BernoulliSemiprimes.lean)
starts with the prime factors q > p of the numerator of B_(p−3),
then checks the two Bernoulli conditions and q ≠ 1 modulo p−1.
These are equivalences for fixed smaller factors.

[LowBernoulliIndices.lean](problems/a284760/LowBernoulliIndices.lean)
proves that every prime divisor has reduced Bernoulli index at least 24.
The checked rational recurrence gives the exact Bernoulli numerators
through index 22. The only possible prime divisors outside the certified
range are 3617 at index 16 and 43867 at index 18. Their cube residues are
10,623,143,468 and 51,969,939,798,823 respectively. To reproduce the two
prerequisites, run `generate_modular_sum.py 47320086113 68720 3617 OUTPUT`
and `generate_modular_sum.py 84413868595363 921204 43867 OUTPUT`, compiling
the printed modules in order.

At index 24, the numerator 236,364,091 factors as 103·2,294,797.
The prime screen excludes 103.
[BernoulliIndex24.lean](problems/a284760/BernoulliIndex24.lean)
certifies the full residue 6,982,234,076,896,944,965 modulo the larger
prime's cube at the required exponent 61,959,516. The full sum and
axiom audit pass, so the global index floor is 26. Generate the
prerequisite with
`generate_modular_sum.py 12084615040490599573 61959516 2294797 OUTPUT --block-size 4096 --blocks-per-module 1`.

The same reduction isolates index 26 at prime 657,931 and index 28 at
primes 9,349 and 362,903 after the small prime factors are excluded.
[BernoulliIndex26.lean](problems/a284760/BernoulliIndex26.lean) certifies
the first residue and raises the global floor to 28.
[BernoulliIndex28.lean](problems/a284760/BernoulliIndex28.lean) certifies
the other two residues and raises the floor to 30. The verified cube
residues are 229,851,773,745,284,151, 353,635,778,846 and
20,402,745,161,402,280, respectively. Generate and compile the
prerequisites listed in those modules before checking the wrappers.

The checked carry identity transports square divisibility in both
directions when the two exponents are nonzero modulo the prime.
At the larger prime q it identifies the square tests for p*q−3 and
p−3 directly. Thus the Bernoulli screen can work with the fixed small
exponent using Faulhaber’s formula. The same Lean development shows
how a certificate for the surviving residues at p yields the
corresponding cofactor classes modulo p−1.

Using Faulhaber’s formula and von Staudt–Clausen, Lean now verifies
that for each exponent k with 0 < k < q−1, the square test at q is
equivalent to q dividing the numerator of B_k. For n = pq, p < q,
quartic vanishing therefore forces q to divide the numerator of
B_(p−3). Lean also verifies that this numerator is nonzero and gives
its absolute value as a finite upper bound on q. All these results use
only the three standard axioms.

The same argument now allows any fixed odd cofactor c ≥ 5.
For n = c*q, the admissible primes q lie in the finite union of the
primes through c and the prime factors of the numerator of B_(c−3).
In particular, fixing the first two odd prime factors p and q bounds
the third prime by the maximum of p*q and the absolute numerator of
B_(p*q−3).

For even k ≥ 4 with k+1 < p, Lean also verifies that the p³ test
for the k-th moment is equivalent to p² dividing the numerator of B_k.
Faulhaber’s term containing B_(k−1) vanishes, and the remaining terms
after the leading p*B_k have valuation at least three. At a prime
input p ≥ 7 this gives an exact Bernoulli criterion for quartic
vanishing. Independent computations of both power sums and the
Bernoulli numerator agreed for all 165 primes from 7 through 997.
The Bernoulli numerator residues modulo p² are 177457848 at p = 16843
and 2855120268731 at p = 2124679. Both are nonzero multiples of p.

[Prime16843.lean](problems/a284760/Prime16843.lean) certifies the cube
residue 2,208,784,249,114 at exponent 16,840 modulo 16,843³, so this
prime input fails quartic divisibility. Generate its prerequisite with
`generate_modular_sum.py 4778134229107 16840 16843 OUTPUT`.
The first was also checked by constructing the exact Bernoulli number.

The stock checker accepted the
[prime/composite split](reductions/oeis-a284760.R2.H2.R1.H1.R1.H2.R1.lean).
Its prime child asks for nondivisibility of the Bernoulli numerator by
p². Its composite child retains the original no-alignment premise and
local tests. The split passed the checker against the landed parent
and was filed under [receipt 50617](https://lefttosolve.com/r/50617).

For a semiprime n = 6263q with q > 6263 prime, the condition at 6263
forces q ≡ 3289 mod 6262 in the numerical screen. At q the checked
Bernoulli condition requires divisibility of the numerator of B_6260.

FLINT 0.9.0 computed B_6260 exactly with denominator 330 and a
negative numerator of 16,057 digits. The SHA-256 of its signed decimal form is
`1ff52f4a05510c783bcd78255f977063ce74b9a7c32cd893859082ae0a6f5964`.
Direct power sums checked the numerator-to-residue calculation at
23 primes from 10,007 through 10,199. Sieving the arithmetic progression
from 10,001 through 10¹² gave 12,535,979 prime cofactors. None divides
the numerator. The earlier exact check of the same progression through
one million independently counted 21 prime cofactors and found none.
The bound at the first prime already excludes the smaller possible
cofactors.

[Factor6263.lean](problems/a284760/Factor6263.lean) checks that the
first admissible prime cofactor, 9551, gives residue 7,870,024
modulo 9551². It proves that an odd composite divisible by 6263 and
below 6263·47123 = 295,131,349 fails the quartic test. A composite
cofactor in this range would have a prime divisor below the verified
prime bound, so the proof also covers inputs with more than two prime
factors.

[Factor6263Extended.lean](problems/a284760/Factor6263Extended.lean)
also excludes cofactor 47123, using the checked residue 1,963,756,779
modulo 47123². This gives a Lean exclusion below
6263·122267 = 765,758,221 for odd composite multiples of 6263.
Reproduce the block certificate with
`python3 problems/a284760/generate_modular_sum.py 2220577129 295131346 47123 OUTPUT`
and compile the emitted modules in order.

[Factor6263Next.lean](problems/a284760/Factor6263Next.lean) uses the
proved reduction to exponent 6260 for cofactor 122267. Independently
checked blocks give residue 5,252,345,786 modulo 122267², excluding
odd composite multiples of 6263 below 6263·159839 = 1,001,071,657.
Generate its prerequisite with
`python3 problems/a284760/generate_modular_sum.py 14949219289 6260 122267 OUTPUT --block-size 4096`.

[BernoulliCertificate.lean](problems/a284760/BernoulliCertificate.lean)
verifies modulo q that the coefficients of the normalized Bernoulli
series are determined by convolution with the reciprocal factorials.
It checks the latter by their one-step recurrence and verifies the
convolution using the digits of a packed product. A complete Lean
fixture at q=11 and degree 4 passed the axiom audit. Numerical
polynomial inversion at q=159839 and degree 6260 gave the normalized
coefficient 45397, equivalent to B_6260 ≡ 33123 mod 159839. The direct
square sum gave 5,294,347,197 = 159839·33123. [PackedBernoulliInput.lean](problems/a284760/PackedBernoulliInput.lean)
verifies the input digits and factorial steps directly from two packed
naturals. The complete certificate at 159839 and the next 18 prime
cofactors passed in Lean. [Factor6263Million.lean](problems/a284760/Factor6263Million.lean)
checks the candidate list and excludes odd composite multiples of
6263 below 6263·1005209 = 6,295,623,967. To reproduce it, run
`python3 problems/a284760/generate_bernoulli_certificate.py PRIME 6260 OUTPUT`
with python-flint for each imported certificate and compile the
printed modules in order. [Factor6263TwoMillion.lean](problems/a284760/Factor6263TwoMillion.lean)
checks the next 41 prime cofactors using the same generator and
extends the exclusion to 6263·2508089 = 15,708,161,407.

[ExceptionalPrimeBound.lean](problems/a284760/ExceptionalPrimeBound.lean)
combines the two separate tests at 6263 with an arbitrary prime-factor
floor B for the other primes. At a quartic zero, 6263 occurs at most
once. If it occurs and the input is composite below 6263·B², its
cofactor must be prime, at least B, and congruent to 3289 modulo 6262.
This lets finite prime screens advance past 6263 without assuming
that its surviving cube class is empty.

[BatchBernoulliCertificate.lean](problems/a284760/BatchBernoulliCertificate.lean)
checks a packed inverse modulo the product of several candidate primes.
Reducing that identity modulo each prime recovers the corresponding
Bernoulli coefficient. One coprimality check rules out numerator
divisibility at every prime in the group. Thirty-eight generated certificates checked 1,987 prime cofactors
at degree 6260. [Factor6263Batch.lean](problems/a284760/Factor6263Batch.lean)
checks that these are all remaining primes in the class before
111,648,487 and advances the formal multiple-of-6263 cutoff to
6263·111,648,487 = 699,254,474,081. The larger certificates used separate data and
replay modules, with every source below 512 KiB. The twenty-four-prime
batch's whole product check exceeded the memory cap. All thirteen
product windows of up to 512 digits passed separately and combined.
The three forty-eight-prime batches also split their input checks into
windows of up to 1024 digits and used divisor witnesses for their
405-, 342- and 405-index cofactor intervals. The twenty-six sixty-four-prime
batches checked 504-, 557-, 495-, 568-, 530-, 514-, 485-, 577-, 519-, 633-, 591-, 534-, 573-, 575-, 574-, 594-, 554-, 553-, 678-, 552-, 563-, 670-, 585-, 579-, 578- and 627-index intervals with the same window sizes
and a verified cached product. Reproduce the certificates with
`generate_batch_bernoulli_certificate.py 6260 OUTPUT/MODULE.lean PRIME ...`,
using the prime lists and options in the import comments. When the
affine window is supplied, the generator can infer its prime list.
The proof audits used the three standard axioms.

The cofactor window theorem also accepts a certified lower bound B
for every prime factor other than 6263. The same proof then covers
windows up to B², where an odd composite quartic zero divisible
by 6263 must still have a prime cofactor. Lean replayed the latest
window with B = 9203, giving a cofactor cutoff of 84,695,209.
The three-prime product bound raises the applicable cutoff to
206,179,581. The latest checked window ends at 111,648,487 and uses
the theorem that takes the prime-cofactor conclusion directly.


The affine window certificate verifies both sides of cofactor coverage.
It checks each proposed proper divisor in the composite cases and checks
divisibility by the shared modulus at the other entries. This replaces
the 190 individual primality cases in the twenty-four-prime cofactor
window. Generate it with `--affine-window 3289 6262 579 769`.
The generator also supports `--input-window` for replaying the packed
input checks in smaller windows.

The optional `--cache-product` checks a proposed low product once,
then reuses it across the product windows. In a separate replay of
the twenty-four-prime certificate, one window took 2.99 seconds
with a verified product tail and 8.43 seconds with direct
multiplication. All the cached windows and the combined certificate
also passed. The current generator's low-product variant passed the forty-eight-prime
window from 9,496,481 through 12,007,543, including affine coverage.

A segmented extension applied the same exact sieve to (10¹², 2·10¹²].
It tested 11,900,242 primes in the required class, with no additional
numerator divisor. FLINT trial division using the first million primes
extracted 37, 313 and 40819, each once. Independent trial division
verified their primality and multiplicity. None satisfies both
q > 6263 and q ≡ 3289 mod 6262. A smooth-factor search with a 36-bit
target returned the same factors. The remaining 53,310-bit integer
failed FLINT’s probable-prime test and still needs factoring.

For a positive divisor d and cofactor s, Lean now verifies the general
alignment modulus at each p dividing d. Writing b for the exponent of
p in d, the modulus on s−1 is p^(b−1)(p−1)/gcd(d,p−1). This also
covers divisors with repeated prime factors. Taking the lcm over the prime
factors of d gives a single divisor of s−1. For a product of three
primes, Lean checks the six possible proper divisor and cofactor pairs.
When p < q < r, the pair q*r cannot align because its condition at q
would require q−1 to divide p−1. The axiom audit passes with only the
three standard axioms.

Lean verifies that two surviving prime exponent classes can be
combined exactly when they agree modulo the gcd of the two periods.
The condition is necessary for every quartic-zero input, including
inputs with repeated prime factors. A numerical run fixed the cube
class at 6263 and tested 15,051,039 admissible classes through 24,000.
Of 1,337 square-test survivors, 1,278 classes at other primes passed
compatibility with 6263. None of those passed its cube test.

The segmented extension from 24,001 through 40,000 tested 1,535
primes and 24,532,191 exponent classes. Of 799 square-test survivors,
764 agreed with the 6263 class on the gcd of their periods. None of
the 799 passed the cube test. A separate direct recurrence agreed at
6263, 24001, 31973 and 39953. These extended bounds are numerical.
The 40,001–50,000 extension tested another 930 primes and 20,920,856
exponent classes. Of 459 square-test survivors, 445 were compatible
with 6263. None passed the cube test. A separate direct recurrence
agreed on both survivor counts at 40009, 45007 and 49991.

The 50,001–60,000 extension checked another 924 primes and 25,417,253
exponent classes. Of 430 rows surviving modulo p², 414 were
compatible with 6263. None passed the cube test. A direct recurrence
matched the survivor counts at 50021, 55001 and 59981.

The 60,001–65,000 extension tested another 436 primes and 13,620,919
exponent classes. Of 194 square-test survivors, 181 were compatible
with 6263. None passed the cube test. A direct recurrence agreed at
60013, 62501 and 64969.

The 65,001–70,000 extension checked another 442 primes and 14,899,482
exponent classes. Of 232 rows surviving modulo p², 223 were
compatible with 6263. None passed the cube test. A direct recurrence
using widened products agreed at 65003, 67511 and 69991.

The 70,001–75,000 extension checked another 458 primes and 16,591,613
exponent classes. Of 235 square-test survivors, 223 were compatible
with 6263. None passed the cube test. The direct recurrence agreed
at 70001, 72503 and 74959.

The 75,001–80,000 extension checked another 444 primes and 17,206,831
exponent classes. Of 237 rows surviving modulo p², 229 were compatible
with 6263. None passed the cube test. Direct modular sums agreed
at 75011, 77509 and 79999.

The 80,001–85,000 extension checked another 440 primes and
18,141,816 exponent classes. Of 227 square survivors, 224 were
compatible with 6263. None passed the cube test. Direct modular sums
agreed for 80021, 82507 and 84991.

The 85,001–90,000 extension checked another 436 primes and
19,077,299 exponent classes. Of 189 square survivors, 180 were
compatible with 6263. None passed the cube test. A separate direct
recurrence agreed at 87509.

The 90,001–95,000 extension tested another 444 primes and 20,532,266
exponent classes. Of 245 square survivors, 228 were compatible with
6263, and none passed the cube test. A separate direct recurrence
agreed at 92503.

The 95,001–100,000 extension tested another 435 primes and
21,201,906 exponent classes. Of 211 square survivors, 205 were
compatible with 6263, and none passed the cube test. A separate
direct recurrence agreed at 97501. Reproduce the interval with
`python3 problems/a284760/screen_prime_chirp.py 95001 100000`
using python-flint.

The 100,001–105,000 extension tested another 432 primes and
22,142,612 exponent classes. Of 206 square survivors, 195 were
compatible with 6263 and 155 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 102503.

The 105,001–110,000 extension tested another 429 primes and
23,066,217 exponent classes. Of 206 square survivors, 201 were
compatible with 6263 and 144 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 107507.

The 110,001–115,000 extension tested another 418 primes and
23,513,130 exponent classes. Of 195 square survivors, 186 were
compatible with 6263 and 139 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 112501.

The 115,001–120,000 extension tested another 430 primes and
25,259,514 exponent classes. Of 215 square survivors, 206 were
compatible with 6263 and 154 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 117503.

The 120,001–125,000 extension tested another 433 primes and
26,517,330 exponent classes. Of 225 square survivors, 217 were
compatible with 6263 and 165 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 122501.

The 125,001–130,000 extension tested another 425 primes and
27,094,768 exponent classes. Of 199 square survivors, 189 were
compatible with 6263 and 143 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 127507.

The 130,001–135,000 extension tested another 417 primes and
27,619,379 exponent classes. Of 252 square survivors, 244 were
compatible with 6263 and 191 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 132511, with one square survivor and no cube survivor.

The 135,001–140,000 extension tested another 434 primes and
29,828,133 exponent classes. Of 211 square survivors, 206 were
compatible with 6263 and 154 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 137507.

The 140,001–145,000 extension tested another 412 primes and
29,345,321 exponent classes. Of 190 square survivors, 187 were
compatible with 6263 and 139 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 142501.

The 145,001–150,000 extension tested another 426 primes and
31,421,923 exponent classes. Of 227 square survivors, 218 were
compatible with 6263 and 156 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 147503, with one square survivor and no cube survivor.

The 150,001–155,000 extension tested another 424 primes and
32,322,299 exponent classes. Of 211 square survivors, 205 were
compatible with 6263 and 162 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 152501, with one square survivor and no cube survivor.

The 155,001–160,000 extension tested another 411 primes and
32,364,393 exponent classes. Of 211 square survivors, 204 were
compatible with 6263 and 150 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 157513, with two square survivors and no cube survivor.

The 160,001–165,000 extension tested another 410 primes and
33,305,828 exponent classes. Of 226 square survivors, 216 were
compatible with 6263 and 156 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 162517, with two square survivors and no cube survivor.

The 165,001–170,000 extension tested another 404 primes and
33,836,177 exponent classes. Of 195 square survivors, 186 were
compatible with 6263 and 136 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 167521.

The 170,001–175,000 extension tested another 419 primes and
36,133,036 exponent classes. Of 223 square survivors, 214 were
compatible with 6263 and 160 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 172507.

The 175,001–180,000 extension tested another 426 primes and
37,826,566 exponent classes. Of 226 square survivors, 218 were
compatible with 6263 and 158 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 177511.

The 180,001–185,000 extension tested another 403 primes and
36,783,751 exponent classes. Of 182 square survivors, 177 were
compatible with 6263 and 138 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 182503.

The 185,001–190,000 extension tested another 425 primes and
39,841,408 exponent classes. Of 197 square survivors, 188 were
compatible with 6263 and 147 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 187507.

The 190,001–195,000 extension tested another 403 primes and
38,791,796 exponent classes. Of 217 square survivors, 199 were
compatible with 6263 and 145 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 192529.

The 195,001–200,000 extension tested another 411 primes and
40,584,361 exponent classes. Of 193 square survivors, 185 were
compatible with 6263 and 140 passed the middle-index filters.
None passed the cube test. A separate direct recurrence agreed
at 197507, with two square survivors and no cube survivor.

The 200,001–205,000 extension tested another 397 primes and
40,194,200 exponent classes. Of 184 square survivors, 178 were
compatible with 6263 and 127 passed the middle-index filters.
The verified gcd restriction removed 52 rows before the cube
test, and none of the remaining rows passed. A separate direct
recurrence agreed at 202519.

The 205,001–210,000 extension tested another 426 primes and
44,201,166 exponent classes. Of 207 square survivors, 202 were
compatible with 6263 and 149 passed the middle-index filters.
The verified gcd restriction removed 53 rows before the cube
test, and none of the remaining rows passed. A separate direct
recurrence agreed at 207509, with one square survivor and no
cube survivor.

The 210,001–215,000 extension tested another 406 primes and
43,135,603 exponent classes. Of 190 square survivors, 182 were
compatible with 6263 and 142 passed the middle-index filters.
The verified gcd restriction removed 44 rows before the cube
test, and none of the remaining rows passed. A separate direct
recurrence agreed at 212501.

The 215,001–220,000 extension tested another 405 primes and
44,067,770 exponent classes. Of 209 square survivors, 201 were
compatible with 6263 and 149 passed the middle-index filters.
The verified gcd restriction removed 53 rows before the cube
test, and none of the remaining rows passed. A separate direct
recurrence agreed at 217517.

The 220,001–225,000 extension tested 402 primes and 44,726,310
exponent classes. Of 211 square survivors, 194 were compatible with
6263 and 133 passed the middle-index filters. The verified gcd restriction
removed 65 rows before cube checks. No remaining row passed. A separate
direct recurrence agreed at 222511, where both square and cube survivor
counts were zero.

The 225,001–230,000 extension tested 417 primes and 47,444,870
exponent classes. Of 207 square survivors, 200 were compatible with
6263 and 151 passed the middle-index filters. The verified gcd restriction
removed 51 rows before cube checks. No remaining row passed. The direct
recurrence at 227501 agreed on one square survivor and no cube survivors.

The 230,001–235,000 extension tested 396 primes and 46,034,697
exponent classes. Of 189 square survivors, 174 were compatible with
6263 and 128 passed the middle-index filters. The verified gcd restriction
removed 50 rows before cube checks. No remaining row passed. The direct
recurrence at 232513 agreed on one square survivor and no cube survivors.

The 235,001–240,000 extension tested 388 primes and 46,085,998
exponent classes. Of 208 square survivors, 199 were compatible with
6263 and 146 passed the middle-index filters. The verified gcd restriction
removed 56 rows before cube checks. No remaining row passed. The direct
recurrence at 237509 agreed on two square survivors and no cube survivors.

The 240,001–245,000 extension tested 412 primes and 49,956,097
exponent classes. Of 189 square survivors, 182 were compatible with
6263 and 140 passed the middle-index filters. The verified gcd restriction
removed 43 rows before cube checks. No remaining row passed. The direct
recurrence at 242509 agreed that both survivor counts were zero.

The 245,001–250,000 extension tested 411 primes and 50,866,428
exponent classes. Of 214 square survivors, 203 were compatible with
6263 and 161 passed the middle-index filters. The verified gcd restriction
removed 48 rows before cube checks. No remaining row passed. The direct
recurrence at 247501 agreed that both survivor counts were zero.

The 255,001–260,000 extension tested 399 primes and 51,366,677
exponent classes. Of 160 square survivors, 152 were compatible with
6263 and 118 passed the middle-index filters. The strengthened gcd
restriction removed 37 rows before cube checks. No remaining row
passed. At 257501 the independent recurrence and the convolution
agreed on the exact square survivor 44303304548, which failed the cube test.

The 250,001–255,000 extension tested 394 primes and 49,747,582
exponent classes. Of 200 square survivors, 195 were compatible with
6263 and 145 passed the middle-index filters. The verified gcd restriction
removed 51 rows before cube checks. No remaining row passed. The direct
recurrence at 252509 agreed that both survivor counts were zero.

The 260,001–265,000 extension tested 393 primes and 51,589,281
exponent classes. Of 171 square survivors, 169 were compatible with
6263 and 134 passed the middle-index filters. The strengthened gcd
restriction removed 35 rows before cube checks. No remaining row
passed. At 262553 the independent recurrence and the convolution agreed on
the square survivors 42853112998 and 66064898622. Both failed the cube test.

The 265,001–270,000 extension tested 412 primes and 55,101,033
exponent classes. Of 215 square survivors, 207 were compatible with
6263 and 166 passed the middle-index filters. The gcd restriction
removed 44 rows before cube checks. No remaining row passed.
At 267517 the independent recurrence matched the exact two square
survivors, 1739663048 and 31394457532. Both failed the cube test.

The 270,001–275,000 extension tested 396 primes and 53,946,307
exponent classes. Of 189 square survivors, 176 were compatible with
6263 and 128 passed the middle-index filters. The gcd restriction
removed 48 rows before cube checks. No remaining row passed.
At 272659 the independent recurrence matched the exact two square
survivors, 47434758886 and 49530961278. Both failed the cube test.

The 275,001–280,000 extension tested 394 primes and 54,656,186
exponent classes. Of 177 square survivors, 172 were compatible with
6263 and 130 passed the middle-index filters. The gcd restriction
removed 43 rows before cube checks. No remaining row passed.
At 277513 the independent recurrence matched the exact square survivor
7130696532, which failed the cube test.

The 280,001–285,000 extension tested 411 primes and 58,052,382
exponent classes. Of 226 square survivors, 222 were compatible with
6263 and 170 passed the middle-index filters. The gcd restriction
removed 53 rows before cube checks. No remaining row passed.
At 282559 the independent recurrence matched the exact square survivor
5806870006, which failed the cube test.

The 285,001–290,000 extension tested 381 primes and 54,777,737
exponent classes. Of 207 square survivors, 200 were compatible with
6263 and 144 passed the middle-index filters. The gcd restriction
removed 58 rows before cube checks. No remaining row passed.
At 287557 the independent recurrence matched the exact square survivor
79122746332, which failed the cube test.

The 290,001–295,000 extension tested 392 primes and 57,325,125
exponent classes. Of 202 square survivors, 194 were compatible with
6263 and 143 passed the middle-index filters. The gcd restriction
removed 54 rows before cube checks. No remaining row passed.
At 292517 the independent recurrence matched the exact square survivor
14930360194, which failed the cube test.

The 295,001–300,000 extension tested 381 primes and 56,673,695
exponent classes. Of 201 square survivors, 196 were compatible with
6263 and 152 passed the middle-index filters. The gcd restriction
removed 45 rows before cube checks. No remaining row passed.
The convolution and independent recurrence both found zero square
survivors at the sampled prime 297503.

The 300,001–305,000 extension tested 412 primes and 62,322,561
exponent classes. Of 213 square survivors, 207 were compatible with
6263 and 155 passed the middle-index filters. The gcd restriction
at the then-verified floor of 10601 removed 52 rows before cube
checks. No remaining row passed. At 302507 the independent
recurrence matched the square survivor 21059024802, which failed
the cube test.

The 305,001–310,000 extension tested 391 primes and 60,109,366
exponent classes. Of 176 square survivors, 161 were compatible with
6263 and 119 passed the middle-index filters. The gcd restriction
removed 44 rows before cube checks. No remaining row passed.
At 307511 the independent recurrence matched the square survivor
48509552736, which failed the cube test.

The 310,001–315,000 extension tested 396 primes and 61,880,652
exponent classes. Of 183 square survivors, 172 were compatible with
6263 and 128 passed the middle-index filters. The gcd restriction
at the then-verified floor of 10831 removed 45 rows before cube checks.
No remaining row passed. At 312527 the independent recurrence
matched the square survivors 26691368432 and 66043518164.
Both failed the cube test.

The 315,001–320,000 extension tested 412 primes and 65,412,623
exponent classes. Of 197 square survivors, 191 were compatible with
6263 and 139 passed the middle-index filters. The gcd restriction
removed 55 rows before cube checks. No remaining row passed.
At 317557 the independent recurrence matched the square survivor
4071398294, which failed the cube test.

The 320,001–325,000 extension tested 398 primes and 64,178,562
exponent classes. Of 196 square survivors, 189 were compatible with
6263 and 144 passed the middle-index filters. The gcd restriction
at the then-verified floor of 11003 removed 46 rows before cube checks.
No remaining row passed. At 322519 the independent recurrence
matched the square survivor 72442605182, which failed the cube test.

The independent recurrence is tracked in
[screen_prime_direct.cpp](problems/a284760/screen_prime_direct.cpp).
Build it with `c++ -std=c++17 -O3 problems/a284760/screen_prime_direct.cpp -o /tmp/a284760-direct`,
then pass the sample prime to `scripts/capped.sh /tmp/a284760-direct PRIME`.
Pass `--list-square` before the prime to compare the actual surviving
exponents with the convolution output.

[ChirpScreen.lean](problems/a284760/ChirpScreen.lean) verifies the
generic identity that recovers each weighted exponent sum from one
coefficient of a polynomial product and a unit factor.

Lean verifies the finite-screen inference that a composite
n < (B+1)² with only one allowed prime factor p ≤ B and p² ∤ n
must be p*q with q prime and q > B. Lean now also derives the odd
reduced exponent representative and combines a unique-survivor cube
certificate, a repeated-factor exclusion and a Bernoulli cofactor
screen into one composite exclusion theorem. Here the next prime after the
screen is 325001. With the cofactor scan through 2·10¹², the numerical
screen rules out odd composite counterexamples below
325001² = 105,625,650,001. The numerical bound for multiples of 6263 is
6263·325001² = 661,533,445,956,263.

[Factor6263Powers.lean](problems/a284760/Factor6263Powers.lean)
handles numbers of the form 6263·m^a. The surviving residue 3289 has
order 30 modulo 31, so a must be coprime to 30. Modulo 6262 the base
must generate the same order-60 subgroup as 3289, restricting m to
sixteen residue classes. For m > 1 and a ≥ 2, the exponent is at
least seven. The certified prime screen then yields the lower bound
6263·4507^7 = 236,589,419,242,416,470,476,592,240,309.
The prime floor of 9001 raises this bound. For exponent seven, the
base must be 1171 modulo 6262. Its seven representatives from 9001
through 57528 each have an excluded prime divisor. Every other
permitted exponent is at least eleven, so its lower bound 6263·9001¹¹
already exceeds 6263·57529⁷. Lean verifies the resulting bound
6263·57529⁷ = 13,061,413,732,545,520,045,201,128,796,411,830,767.
The same Lean theorem takes a cutoff and a Bernoulli certificate for
each prime in the exponent-seven residue class up to that cutoff.
Below 9001², a composite base would have a prime divisor below 9001,
so no Bernoulli check is needed for composite bases.
The packed certificate excludes the only three prime bases below
157721 in this residue class above the prime floor, namely 57529,
95101 and 101363. The resulting verified lower bound for all
nontrivial perfect-power cofactors is 6263·157721⁷.
The next packed certificate covers all 42 prime bases in the
exponent-seven residue class from 9001 to 1636383. Lean verifies the
overall lower bound 6263·1636384⁷. The base cutoff is the largest
integer whose seventh power is at most 9001¹¹.
For an arbitrary cofactor in which every prime occurs at least
twice, Lean proves a full-input lower bound of 6263·9601⁵.
If there are two distinct primes, the character at 101 forces
one multiplicity to be odd, hence at least three. The second
multiplicity is at least two. A single prime factor is covered by
the stronger perfect-power bound.
The odd-multiplicity factor detected at 101 itself must be at least
9613. The only prime in [9601, 9613) is 9601, whose fiftieth power
modulo 101 is one. This strengthens the bound to 6263·9613³·9601².
For a cofactor with at least two distinct primes, the same proof
handles any lower bound k on all prime multiplicities. It uses
9613 raised to the least odd exponent at least k, and 9601 raised
to k, for the two distinct prime powers.

Lean now counts every distinct cofactor prime. If there are d distinct
primes and all their multiplicities are at least k, the input is at
least 6263·9803^(k(d−1))·9829^e, where e is the least odd integer
at least k. The prime detected by the character at 101 is at least
9829 because the primes 9803, 9811 and 9817 have trivial character.
The separate prime-power bound still applies when the cofactor is a
single prime power.

The order-five component modulo 31 gives a complementary bound.
The distinguished prime has base at least 10009 because 10007 has
trivial order-five character. With d distinct cofactor primes and
minimum multiplicity k, the input is at least
6263·10007^(k(d−1))·10009^e, where e is the least integer at least k
that is not divisible by five.

Combining the order-two, order-three and order-five tests gives a
uniform bound when k is divisible by 2, 3 or 5. At least one of the
d prime exponents then exceeds k, forcing an input of at least
6263·10007^(k·d+1). The order-three case also covers odd multiples
of three that are coprime to five.

For a cofactor of the form 10211^a·10223^b, the surviving class
modulo 6262 allows just three residue pairs for (a mod 60, b mod 150).
They are (9, 10), (29, 110) and (49, 60). Lean checks the table and
derives the input lower bound 6263·10211^9·10223^10. The exponent
table forces 10211 to divide any input in this family. Its checked
local recurrence excludes that prime, closing the entire
two-prime family. [Lean exclusion](problems/a284760/Factor6263TwoSmallestExcluded.lean)

If the cofactor has an even number of prime factors counted with
multiplicity, Lean proves that one is at least 10223. The only possible
prime below 10223 is 10211, which has negative Euler character modulo
101. The cofactor must have an odd number of negative factors. If the
even factor count is L, the input is at least 6263·10223·10211^(L−1).
Lean checks the bound by removing one large prime from the factor list
and bounding the remaining product.

When m is prime and exceeds 6263, the fixed-cofactor test also
requires m to divide the numerator of B_6260. The independent
[numerical sieve](problems/a284760/screen_6263_power_cofactors.py)
tested 21,961,304 primes in the sixteen classes through 10¹¹ and
found no divisors. This excludes every positive exponent in that
prime-base range. The sieve requires python-flint and verifies the
Bernoulli numerator against its recorded SHA-256 digest.

[Factor6263Characters.lean](problems/a284760/Factor6263Characters.lean)
also treats arbitrary cofactors. Their prime factors counted with
multiplicity must include an odd number of quadratic nonresidues at
31 and an odd number at 101. If the cofactor is c·m^a with a > 0,
then for p = 31 or 101 and d dividing both a and p−1,
the residues of c and 3289 have the same ((p−1)/d)-th power modulo p.
For a fifth-power block, Lean counts exactly 120 possible classes of
the complementary factor c modulo 6262.
For an arbitrary cofactor, Lean also verifies that each nontrivial
power character of the survivor class must be carried by a
prime-power factor. At 31 the tenth- and sixth-power tests require
factors whose multiplicities are respectively indivisible by 3
and 5. At 101 the fiftieth-power test requires a factor with odd
multiplicity. These statements hold without a size bound.

[Factor6263Triples.lean](problems/a284760/Factor6263Triples.lean)
gives an exact screen for 6263·q·r with distinct primes 6263 < q < r.
Quartic vanishing is equivalent to q·r ≡ 3289 modulo 6262 and the
two remaining Bernoulli tests. At the middle index k = (6263·r−3)
modulo q−1, the necessary gcd is gcd(k+3,q−1) = gcd(6263,q−1).
The index also satisfies k+3 ≡ 3289 modulo gcd(q−1,6262).
For fixed q, the checked finite candidate set applies these filters
to primes in (q,6263·q] and prime divisors of the numerator of B_(6263·q−3).
The middle-index filters apply to any remaining cofactor coprime
to q−1, including composite ones. In the numerical sample from
95,001 through 96,200 they reduced 39 classes compatible with the
6263 residue to 24 possible middle-prime classes.

For a squared prime factor, Lean now verifies the exact test modulo
p⁶ as a six-term binomial expansion in prime-length moments. For even
k ≥ 6 and p ≥ 7, the first correction is
`6 S_k(p²) ≡ 6p S_k(p) + k(k−1)p³(p²−1)S_(k−2)(p) (mod p⁵)`.
Both the exact and shortened tests pass the axiom audit. Direct
power sums reproduced the shortened formula in 144 cases. For the
surviving 6263 class, imposing k ≡ −3 mod 6263² gives least
representative 129011580838 modulo 6263²·6262. Its scaled residue
modulo 6263⁵ is 4847·6263⁴, and two forward shifts by that modulus
give the same result. Lean now verifies the period p²(p−1) for the scaled correction when
the prime square test passes, and it verifies the reduction to the
least representative. The two modular sums at the 6263 representative
were evaluated by the Lean kernel in
[Squared6263.lean](problems/a284760/Squared6263.lean). It checks that
quartic divisibility is impossible when 6263² divides n and
n ≡ 3289 mod 6262, at any exact valuation of 6263. The normalized
moment at each higher prime power agrees with the squared-block
moment modulo p⁵ in the nonexceptional lower-exponent class. Direct
modular sums reproduced that lift in 74 cases. Its axiom audit passes
with only the three standard axioms. Compile QuarticPairing.lean to QuarticPairing.olean on
LEAN_PATH before checking the separate certificate file.

For a faster check of all exponent classes at a fixed p, take a primitive
root g mod p and let ω = g^(2p) mod p². Enumerate x = g^i mod p for
0 ≤ i < (p−1)/2 and pair x with p−x. The values x^(2p) and
(p−x)^(2p) both equal ω^i mod p². With weights
x^(3(p−1)) + (p−x)^(3(p−1)), the first residue test is a finite
Fourier transform with kernel ω^(ij). The identity
ij = T(i+j) − T(i) − T(j), where T(i)=i(i−1)/2, converts it to a
single polynomial product over ZMod(p²). Lean now verifies that the
full nonzero-residue moment vanishes precisely when the corresponding
coefficient vanishes, given the certified generator residues and
injectivity of the paired enumeration. The proof lifts the generator
congruence from mod p to mod p² after raising to an exponent divisible
by p, and uses the size of the residue interval to obtain coverage.
Lean derives the enumeration from the generator's order: squaring
identifies the pair index, and the odd modulus distinguishes the two
signs. It also checks that the scan exponents cover the odd admissible
classes modulo p(p−1), with class 1 wrapping to the final row, and
that this period preserves the moment modulo p².
[PackedProduct.lean](problems/a284760/PackedProduct.lean) certifies that
one natural-number multiplication of packed residue vectors gives the
polynomial coefficients modulo p². For digit k the base must exceed
`(k+1)(p²−1)²`, so lower convolution coefficients cannot carry into
that digit. A six-coefficient example reduced in the kernel and a
10,000-entry executable sample agreed with direct convolution.
[SquareScreen.lean](problems/a284760/SquareScreen.lean) connects the
packed product to the prime square moment. The complete p=37 fixture
with generator 2 has just row 16, verified by kernel reduction and
the soundness theorem. Executable evaluation at p=6263 with generator
5 gave rows 1643 and 2113 modulo p². Direct modular sums at those
rows gave 0 and 48,207,732,701 modulo p³. The direct full-shortlist
kernel attempt at 6263 was killed under the checker memory cap.
Sequential digit extraction with explicit binary powering reproduced the
same shortlist and retained the kernel-verified p=37 fixture. Lean also
verifies that adjacent digit scans concatenate after shifting the second
block by the appropriate power of the base. All 74 packed operand
blocks passed Lean checks in separate modules. The balanced assembly
and the final digit check passed the axiom audit. The
[certificate generator](problems/a284760/generate_6263_certificate.py)
emits the modules in dependency order. [Cube6263.lean](problems/a284760/Cube6263.lean)
certifies both cube residues, and [Prime6263.lean](problems/a284760/Prime6263.lean)
verifies the generator order and the class implication. Together they
prove that a quartic-zero input divisible by 6263 lies in class 3289
modulo 6262. Combining this with the repeated-factor exclusion rules
out quartic vanishing whenever 6263² divides the input.
[PrimeShortlist.lean](problems/a284760/PrimeShortlist.lean) transfers
each admissible quartic-zero class to a screened row, reducing the row
exponent before the cube test so the wrapped class 1 is covered.
[PrimeBatch257.lean](problems/a284760/PrimeBatch257.lean) checks every
prime from 199 through 257, including the nonempty square shortlists
at 233 and 257. This extends the prime-factor exclusion through 257
and excludes odd composite inputs below 263² = 69,169 in Lean.
The generated [prime-range certificates](problems/a284760/generate_prime_range.py)
checked another 43 primes through 521 in nine Lean modules. An
independent direct run counted 8,344 square tests and 23 rows requiring
a cube test, all of which failed modulo p³.
[PrimeBatch521.lean](problems/a284760/PrimeBatch521.lean) combines the
ranges and excludes odd composites below 523² = 273,529. Its
generated prerequisite comes from running
`python3 problems/a284760/generate_prime_range.py 258 521 OUTPUT`
and compiling the printed sources in order.
Single-prime direct kernel checks at 509, 1009, 2003, 3001 and 4001
passed in the local environment. Peak memory at 3001 was about 6.2 GiB
and at 4001 about 8.9 GiB, above the 7 GiB checker budget. These are
individual samples, so use the split operand method for checks near
the budget.

The next batch checked 41 more primes through 797. An independent
direct run checked 13,484 rows and found 34 square-test survivors, all
of which failed the cube test.
[PrimeBatch797.lean](problems/a284760/PrimeBatch797.lean) certifies the
prime-factor exclusion through 797 and the odd composite exclusion
below 809² = 654,481. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 522 797 OUTPUT --batch-size 3`.
The following batch certified 30 more primes and extends the
exclusion through 1009 and the composite bound to 1013² = 1,026,169.
Generate the prerequisite for [PrimeBatch1009.lean](problems/a284760/PrimeBatch1009.lean)
with `python3 problems/a284760/generate_prime_range.py 798 1009 OUTPUT --batch-size 2`.

[TriangleRecurrence.lean](problems/a284760/TriangleRecurrence.lean)
verifies a recurrence for the triangular powers and generator powers.
[Prime6263Direct.lean](problems/a284760/Prime6263Direct.lean) uses it to
check the entire 6263 square shortlist in one Lean process, with peak
memory about 5.7 GiB. Balanced packing and digit extraction alone
exceeded the memory limit at that prime.

The prime-range generator now uses the verified recurrence by default.
At p=4001 the complete seed check took about 25 seconds and 5.6 GiB,
compared with 41 seconds and 8.9 GiB for direct powers. A direct
recurrence check at p=10007 was killed on memory, so split certificates
remain necessary for larger primes.
[PrimeBatch1201.lean](problems/a284760/PrimeBatch1201.lean) certifies
28 further primes. All ten square-test survivors among 15,385 rows
failed the cube test. This excludes every odd composite below
1213² = 1,471,369. Generate the prerequisite with
`python3 problems/a284760/generate_prime_range.py 1010 1201 OUTPUT --batch-size 3`.

[PrimeBatch1409.lean](problems/a284760/PrimeBatch1409.lean) adds 26
further primes and raises the certified composite bound to
1423² = 2,024,929. All seed checks passed separately. The generator
also checks the coverage in 32-number intervals after the single
coverage check exceeded memory at this range. Generate the
prerequisite with
`python3 problems/a284760/generate_prime_range.py 1202 1409 OUTPUT --batch-size 3`.

[PrimeBatch1609.lean](problems/a284760/PrimeBatch1609.lean) extends the
prime exclusion through 1609 and the composite bound to
1613² = 2,601,769. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 1410 1609 OUTPUT --batch-size 3`.

[PrimeBatch1801.lean](problems/a284760/PrimeBatch1801.lean) extends the
prime exclusion through 1801 and the composite bound to
1811² = 3,279,721. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 1610 1801 OUTPUT --batch-size 3`.

[PrimeBatch2003.lean](problems/a284760/PrimeBatch2003.lean) extends the
prime exclusion through 2003 and the composite bound to
2011² = 4,044,121. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 1802 2003 OUTPUT --batch-size 3`.

[PrimeBatch2203.lean](problems/a284760/PrimeBatch2203.lean) adds 24
primes and excludes odd composites below 2207² = 4,870,849.
Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 2004 2203 OUTPUT --batch-size 2`.

The theorem `quartic_zero_bernoulli_index` in
[QuarticPairing.lean](problems/a284760/QuarticPairing.lean) connects the
general prime-factor test to the Bernoulli verifier. Quartic vanishing
forces the representative of n−3 modulo p−1 to be an even index between
2 and p−3 with numerator divisible by p. This gives another way to
produce the shortlist of exponents that need cube tests.

[PrimeBatch2399.lean](problems/a284760/PrimeBatch2399.lean) checks 29
further primes with the chirp method. The new
[Bernoulli screen](problems/a284760/BernoulliPrimeScreen.lean) uses one
verified Bernoulli vector per prime and checks cubes only at the
positive even zero indices. [PrimeBatch2503.lean](problems/a284760/PrimeBatch2503.lean)
certifies the 11 primes from 2411 through 2503 with this method.
[PrimeBatch2707.lean](problems/a284760/PrimeBatch2707.lean) adds the
2504–2707 chirp range and raises the verified exclusion for odd
composites to 2711² = 7,349,521. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 2504 2707 OUTPUT --batch-size 2`.
[PrimeBatch2903.lean](problems/a284760/PrimeBatch2903.lean) adds
the 2708–2903 range and raises the verified exclusion to
2909² = 8,462,281. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 2708 2903 OUTPUT --batch-size 2`.
[PrimeBatch3109.lean](problems/a284760/PrimeBatch3109.lean) adds
the 2904–3109 range and raises the verified exclusion to
3119² = 9,728,161. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 2904 3109 OUTPUT --batch-size 2`.
[PrimeBatch3301.lean](problems/a284760/PrimeBatch3301.lean) adds
the 3110–3301 range and raises the verified exclusion to
3307² = 10,936,249. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 3110 3301 OUTPUT --batch-size 2`.
[PrimeBatch3499.lean](problems/a284760/PrimeBatch3499.lean) adds
the 3302–3499 range and raises the verified exclusion to
3511² = 12,327,121. The same screen excludes inputs with at least
three prime factors counted with multiplicity below
3511³ = 43,280,521,831. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 3302 3499 OUTPUT --batch-size 2`.
[PrimeBatch3709.lean](problems/a284760/PrimeBatch3709.lean) adds
the 3500–3709 range. It raises the odd composite exclusion to
3719² = 13,830,961 and the exclusion for inputs with at least three
prime factors counted with multiplicity to 3719³ = 51,437,343,959.
Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 3500 3709 OUTPUT --batch-size 1`.
[PrimeBatch3907.lean](problems/a284760/PrimeBatch3907.lean) adds
the 3710–3907 range. It raises the odd composite exclusion to
3911² = 15,295,921 and the three-factor exclusion to
3911³ = 59,822,347,031. More generally, an odd quartic-zero input
with m prime factors counted with multiplicity must be at least
3911^m. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 3710 3907 OUTPUT --batch-size 1`.
[PrimeBatch4099.lean](problems/a284760/PrimeBatch4099.lean) adds
the 3908–4099 range. It excludes odd composites below 4111² = 16,900,321
and inputs with at least three prime factors counted with multiplicity
below 4111³ = 69,477,219,631. In general, an odd quartic-zero input
with m prime factors counted with multiplicity must be at least 4111^m.
Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 3908 4099 OUTPUT --batch-size 1`.
[PrimeBatch4297.lean](problems/a284760/PrimeBatch4297.lean) adds
the 4100–4297 range. It excludes odd composites below 4327² = 18,722,929
and odd inputs with at least three prime factors counted with multiplicity
below 4327³ = 81,014,113,783. The general lower bound is 4327^m for m
prime factors counted with multiplicity. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 4100 4297 OUTPUT --batch-size 1`.
[PrimeBatch4493.lean](problems/a284760/PrimeBatch4493.lean) adds
the 4298–4493 range. It excludes odd composites below 4507² = 20,313,049
and odd inputs with at least three prime factors counted with multiplicity
below 4507³ = 91,550,911,843. The general lower bound is 4507^m for m
prime factors counted with multiplicity. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 4298 4493 OUTPUT --batch-size 1`.
[PrimeBatch4691.lean](problems/a284760/PrimeBatch4691.lean) adds
the 4494–4691 range. It excludes odd composites below 4703² = 22,118,209
and odd inputs with at least three prime factors counted with multiplicity
below 4703³ = 104,021,936,927. The general lower bound is 4703^m for m
prime factors counted with multiplicity. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 4494 4691 OUTPUT --batch-size 1`.
[PrimeBatch4889.lean](problems/a284760/PrimeBatch4889.lean) adds
the 4692–4889 range. It excludes odd composites below 4903² = 24,039,409
and odd inputs with at least three prime factors counted with multiplicity
below 4903³ = 117,865,222,327. The general lower bound is 4903^m for m
prime factors counted with multiplicity. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 4692 4889 OUTPUT --batch-size 1`.
[PrimeBatch5099.lean](problems/a284760/PrimeBatch5099.lean) adds
the 4890–5099 range. It excludes odd composites below 5101² = 26,020,201
and odd inputs with at least three prime factors counted with multiplicity
below 5101³ = 132,729,045,301. Generate the range with
`python3 problems/a284760/generate_prime_range.py 4890 5099 OUTPUT --batch-size 1 --exclude 4951`.
The direct recurrence at 4951 exceeded the checker memory cap.
Generate its successful replacement certificate with
`python3 problems/a284760/generate_bernoulli_certificate.py 4951 4948 OUTPUT --prime-screen`.
[PrimeBatch5297.lean](problems/a284760/PrimeBatch5297.lean) adds
the 5100–5297 range. It excludes odd composites below 5303² = 28,121,809
and odd inputs with at least three prime factors counted with multiplicity
below 5303³ = 149,129,953,127. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 5100 5297 OUTPUT --batch-size 1`.
[PrimeBatch5497.lean](problems/a284760/PrimeBatch5497.lean) adds
the 5298–5497 range. It excludes odd composites below 5501² = 30,261,001
and odd inputs with at least three prime factors counted with multiplicity
below 5501³ = 166,465,766,501. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 5298 5497 OUTPUT --batch-size 1`.
[PrimeBatch5693.lean](problems/a284760/PrimeBatch5693.lean) adds
the 5498–5693 range. It excludes odd composites below 5701² = 32,501,401
and odd inputs with at least three prime factors counted with multiplicity
below 5701³ = 185,290,487,101. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 5498 5693 OUTPUT --batch-size 1`.
[PrimeBatch5897.lean](problems/a284760/PrimeBatch5897.lean) adds
the 5694–5897 range. It excludes odd composites below 5903² = 34,845,409
and odd inputs with at least three prime factors counted with multiplicity
below 5903³ = 205,692,449,327. Generate its prerequisite with
`python3 problems/a284760/generate_prime_range.py 5694 5897 OUTPUT --batch-size 1`.
[PrimeBatch6097.lean](problems/a284760/PrimeBatch6097.lean) adds
the 5898–6097 range. It excludes odd composites below 6101² = 37,222,201
and inputs with at least three prime factors counted with multiplicity
below 6101³ = 227,092,648,301. Generate the range with
`python3 problems/a284760/generate_prime_range.py 5898 6097 OUTPUT --batch-size 1 --exclude 5903 --exclude 5939`.
The direct recurrences at 5903 and 5939 exceeded the memory cap.
Their replacement packed certificates passed using
`generate_bernoulli_certificate.py PRIME DEGREE OUTPUT --prime-screen`
with degree equal to prime minus three. The axiom audit passed for
all five conclusions.
[PrimeBatch6262.lean](problems/a284760/PrimeBatch6262.lean) adds
the 6098–6262 range and verifies that every prime divisor of an odd
quartic zero is at least 6263. It excludes odd composites below
6263² = 39,225,169 and odd inputs with at least three prime factors
counted with multiplicity below 6263³ = 245,667,233,447. Generate
the range with
`python3 problems/a284760/generate_prime_range.py 6098 6262 OUTPUT --batch-size 1 --exclude 6173 --exclude 6247`.
The packed Bernoulli certificates for 6173 and 6247 passed where
the direct recurrences exceeded the memory cap. All five conclusions
passed the axiom audit.
[PrimeBatch6469.lean](problems/a284760/PrimeBatch6469.lean) certifies
that every prime factor below 6473 must be 6263. The separate tests at
6263 combine with this floor to exclude odd composites below
6473² = 41,899,729. For three or more prime factors the lower
bound is 6263·6473² = 262,418,002,727 when 6263 divides the input,
and 6473³ = 271,216,945,817 otherwise. A composite quartic zero
divisible by 6263 below the former bound would have a prime cofactor
at least 6473 in the residue class 3289 modulo 6262.
Reproduce the range with
`generate_prime_range.py 6263 6469 OUTPUT --batch-size 1 --coverage-size 8 --exclude 6263 --exclude 6287 --exclude 6343 --exclude 6373 --exclude 6449`.
The four exclusions other than 6263 use packed Bernoulli certificates
at degree three below their respective primes. All four conclusions
passed the axiom audit.
[PrimeBatch6607.lean](problems/a284760/PrimeBatch6607.lean)
extends the exceptional-prime screen through 6607. The next possible
prime factor after 6263 is at least 6619. This excludes odd composites
below 6619² = 43,811,161 and places the factor-count lower bounds for
three factors at 6263·6619² = 274,389,301,343 with 6263, or
6619³ = 289,986,074,659 without it. Below the former bound a composite
quartic zero divisible by 6263 would have a prime cofactor in the
class 3289 modulo 6262. Reproduce the range with
`generate_prime_range.py 6470 6607 OUTPUT --batch-size 1 --coverage-size 8 --exclude 6569`.
The separate packed certificate for 6569 uses degree 6566.
[PrimeBatch6793.lean](problems/a284760/PrimeBatch6793.lean)
extends the screen through 6793. Every prime factor other than 6263
must be at least 6803. This excludes odd composites below
6803² = 46,280,809 and bounds inputs with three prime factors by
6263·6803² = 289,856,706,767 with 6263 or 6803³ = 314,848,343,627
without it. The cofactor of 6263 must already be prime below the
former bound. Reproduce the range with
`generate_prime_range.py 6608 6793 OUTPUT --batch-size 1 --coverage-size 8 --exclude 6619 --exclude 6659 --exclude 6763 --exclude 6779`.
Check each omitted prime with its packed certificate at degree three
below that prime.
[PrimeBatch6997.lean](problems/a284760/PrimeBatch6997.lean)
extends the screen through 6997. Every prime factor other than 6263
must be at least 7001. This excludes odd composites below
7001² = 49,014,001. For at least three prime factors the lower
bounds are 6263·7001² = 306,974,688,263 with 6263 and
7001³ = 343,147,021,001 without it.
Reproduce the range with
`generate_prime_range.py 6794 6997 OUTPUT --batch-size 1 --coverage-size 64 --exclude 6827 --exclude 6833`.
The packed replacements use degrees 6824 and 6830. The earlier
kernel coverage replay exceeded the cap at block size eight.
[PrimeWindowWitness.lean](problems/a284760/PrimeWindowWitness.lean)
checks a proposed proper divisor in each composite case and checks
membership in the screened or separately certified list at every
other entry. All four 64-entry coverage blocks passed under the cap
with this checker, which also handles the shared Bernoulli windows.
[PrimeBatch7207.lean](problems/a284760/PrimeBatch7207.lean)
extends the screen through 7207. Every prime factor other than 6263
must be at least 7211. This excludes odd composites below
7211² = 51,998,521. For at least three prime factors the lower bounds
are 6263·7211² = 325,666,737,023 when 6263 divides the input and
7211³ = 374,961,334,931 otherwise. Reproduce the range with
`generate_prime_range.py 6998 7207 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7057 --exclude 7069 --exclude 7187 --exclude 7207`
and check the four packed replacements at degree three below their
respective primes.

[PrimeBatch7393.lean](problems/a284760/PrimeBatch7393.lean)
extends the screen through 7393. Every prime factor other than 6263
must be at least 7411. This excludes odd composites below
7411² = 54,922,921. The lower bounds for at least three prime factors
are 6263·7411² = 343,982,254,223 when 6263 divides the input and
7411³ = 407,033,767,531 otherwise. Reproduce the range with
`generate_prime_range.py 7208 7393 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7213`
and check the packed replacement for 7213 at degree 7210.

[PrimeBatch7591.lean](problems/a284760/PrimeBatch7591.lean)
extends the screen through 7591. Every prime factor other than 6263
must be at least 7603, excluding odd composites below 7603² = 57,805,609.
For at least three prime factors the lower bounds are 362,036,529,167
when 6263 divides the input and 439,496,045,227 otherwise. Reproduce
the range with
`generate_prime_range.py 7394 7591 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7499 --exclude 7507 --exclude 7559`.
Those three direct checks hit the 7 GiB cap. The packed Bernoulli
certificates at degree three below each prime passed separately.

[PrimeBatch7793.lean](problems/a284760/PrimeBatch7793.lean)
extends the screen through 7793. Every prime factor other than 6263
must be at least 7817, excluding odd composites below 7817² = 61,105,489.
For at least three prime factors the lower bounds are 382,703,677,607
when 6263 divides the input and 477,661,607,513 otherwise. Reproduce
the range with
`generate_prime_range.py 7592 7793 OUTPUT --batch-size 1 --coverage-size 64 --exclude 7607 --exclude 7643 --exclude 7687 --exclude 7691 --exclude 7727`.
The five packed replacements passed at degree three below their
respective primes after the direct checks hit the memory cap.

[PrimeBatch7993.lean](problems/a284760/PrimeBatch7993.lean)
extends the screen through 7993. Every prime factor other than 6263
must be at least 8009, excluding odd composites below 8009² = 64,144,081.
For at least three prime factors the lower bounds are 401,734,379,303
when 6263 divides the input and 513,729,944,729 otherwise.
Ten direct checks hit the memory cap. The direct check at 7823 was
stopped after its packed replacement passed. The import comments give
the range exclusions and flags for reproducing all eleven replacements.
The 7901 replacement uses the checked coprime shortlist.

[PrimeBatch8191.lean](problems/a284760/PrimeBatch8191.lean)
extends the screen through 8191. Every prime factor other than 6263
must be at least 8209, excluding odd composites below 8209² = 67,387,681.
For at least three prime factors the lower bounds are 422,049,046,103
when 6263 divides the input and 553,185,473,329 otherwise. The
numerical shortlist selected eleven primes for packed certificates.
It did not supply any proof data to the remaining direct checks.
The import comments give the reproducing commands and coprime flags.
At 8039 both the default and split packed versions passed, while the
direct recurrence hit its memory cap.

[PrimeBatch8389.lean](problems/a284760/PrimeBatch8389.lean)
extends the screen through 8389. Every prime factor other than 6263
must be at least 8419, excluding odd composites below 8419² = 70,879,561.
For at least three prime factors the lower bounds are 443,918,690,543
when 6263 divides the input and 596,735,024,059 otherwise. Seven primes
used packed checks, including the coprime mode at 8293 and 8317.
The remaining direct checks and the coverage proof passed.

[PrimeBatch8599.lean](problems/a284760/PrimeBatch8599.lean)
extends the screen through 8599. Every prime factor other than 6263
must be at least 8609, excluding odd composites below 8609² = 74,114,881.
For at least three prime factors the lower bounds are 464,181,499,703
when 6263 divides the input and 638,055,010,529 otherwise. Ten primes
used packed checks, five of them in coprime mode. The remaining direct
checks and the coverage proof passed.

[PrimeBatch8783.lean](problems/a284760/PrimeBatch8783.lean)
extends the screen through 8783. Every prime factor other than 6263
must be at least 8803, excluding odd composites below 8803² = 77,492,809.
For at least three prime factors the lower bounds are 485,337,462,767
when 6263 divides the input and 682,169,197,627 otherwise. The
shortlist selected fifteen packed checks, four in coprime mode.
Direct checks at 8699 and 8783 hit the memory cap and passed as
packed certificates. All remaining direct checks passed.

[PrimeBatch8999.lean](problems/a284760/PrimeBatch8999.lean)
extends the screen through 8999. The next possible prime divisor
other than 6263 is 9001, excluding odd composites below
9001² = 81,018,001. If 6263 divides an odd composite quartic zero
below 6263·9001² = 507,415,740,263, its cofactor must be prime.
Eleven primes used packed certificates from the shortlist, five in
coprime mode. Direct checks at 8819 and 8963 hit the memory cap and
passed as packed certificates. Lean checked the remaining direct
certificates, coverage, and the combined bound.

[PrimeBatch9200.lean](problems/a284760/PrimeBatch9200.lean)
extends the screen through 9200. The next possible prime divisor
other than 6263 is 9203, excluding odd composites below
9203² = 84,695,209. If 6263 divides an odd composite quartic zero
below 6263·9203² = 530,446,093,967, the cofactor must be prime.
All nine direct checks that hit the memory cap passed as packed
certificates, six in coprime mode. Lean checked the remaining
direct certificates, coverage, and the combined bound.

[PrimeBatch9400.lean](problems/a284760/PrimeBatch9400.lean)
extends the screen through 9400. The next possible prime divisor
other than 6263 is 9403, excluding odd composites below
9403² = 88,416,409. The range used seven packed certificates,
two in coprime mode, and all remaining direct checks passed.

[PrimeBatch9600.lean](problems/a284760/PrimeBatch9600.lean)
extends the screen through 9600. The next possible prime divisor
other than 6263 is 9601, excluding odd composites below
9601² = 92,179,201. Nine primes used packed certificates from the
shortlist, one in coprime mode. The direct check at 9587 hit the
memory cap and passed as a packed certificate.

[PrimeBatch9800.lean](problems/a284760/PrimeBatch9800.lean)
extends the screen through 9800. The next possible prime divisor
other than 6263 is 9803, excluding odd composites below
9803² = 96,098,809. The range used nine packed certificates,
three in coprime mode, and all remaining direct checks passed.

[PrimeBatch10000.lean](problems/a284760/PrimeBatch10000.lean)
extends the prime-divisor exclusion through 10,000. The next possible
prime divisor other than 6263 is 10007. Lean excludes odd composite
quartic zeros below 10007² = 100,140,049 and establishes the same
prime floor in the factor-count and prime-cofactor bounds. Thirteen
packed certificates cover the skipped primes, including 9887, where
the direct recurrence replay did not finish. The import comments
record the generation flags. All four theorem audits used the three
standard axioms.

[PrimeBatch10200.lean](problems/a284760/PrimeBatch10200.lean)
extends the screen through 10,200. The next possible prime divisor
other than 6263 is 10211, and the formal odd composite exclusion
reaches 10211² = 104,264,521. Four direct checks were killed and succeeded
with packed certificates. The import comments record all eleven
packed primes. The combined range, factor-count, cofactor and gcd
theorems all passed the axiom audit.

[PrimeBatch10400.lean](problems/a284760/PrimeBatch10400.lean)
extends the screen through 10,400. The next possible prime divisor
other than 6263 is 10427, and the formal odd composite exclusion
reaches 10427² = 108,722,329. All direct checks passed, and the four
Bernoulli shortlist primes used packed certificates. All seven
range, factor-count, cofactor and gcd theorem audits used the
three standard axioms.

[PrimeBatch10600.lean](problems/a284760/PrimeBatch10600.lean)
extends the screen through 10,600. The next possible prime divisor
other than 6263 is 10601, and the formal odd composite exclusion
reaches 10601² = 112,381,201. Ten Bernoulli shortlist primes and the
failed direct replay at 10559 used packed certificates. All seven
range, factor-count, cofactor and gcd theorem audits used the
three standard axioms.

[PrimeBatch10800.lean](problems/a284760/PrimeBatch10800.lean)
extends the screen through 10,800 and checks the gap to 10831.
The formal odd composite exclusion reaches 10831² = 117,310,561.
Eight Bernoulli shortlist primes and four direct checks that hit the
memory cap used packed certificates. All seven range, factor-count,
cofactor and gcd theorem audits used the three standard axioms.

[PrimeBatch11000.lean](problems/a284760/PrimeBatch11000.lean)
extends the screen through 11,000 and checks the gap to 11003.
The formal odd composite exclusion reaches 11003² = 121,066,009.
Seven Bernoulli shortlist primes and eight direct checks that hit the
memory cap used packed certificates. All seven range, factor-count,
cofactor and gcd theorem audits used the three standard axioms.

[PrimeBatch11200.lean](problems/a284760/PrimeBatch11200.lean)
extends the screen through 11,200 and checks the gap to 11213.
The formal odd composite exclusion reaches 11213² = 125,731,369.
Nine Bernoulli shortlist primes and six direct checks that hit the
memory cap used packed certificates. All seven range, factor-count,
cofactor and gcd theorem audits used the three standard axioms.

For an input 6263·q·r with q and r prime and both distinct from 6263,
[Factor6263Triples.lean](problems/a284760/Factor6263Triples.lean)
raises the verified product floor from 9203² to 91,347,083.
For each possible smaller prime in the bounded window, the survivor
class fixes the only possible partner modulo 6262. A table of proper
divisor witnesses rules out pairs below the new floor. Direct kernel
primality replay reached the memory cap, while the divisor check passed.
At the next cutoff, the divisor table leaves exactly the ordered pairs
(9467, 9649), (9661, 9931) and (9907, 10039). Checked modular sums
at their smaller primes rule out the required Bernoulli numerator
divisibility. This raises the verified product floor to 100,270,433,
or 627,993,721,879 for the full input. Below this bound any
composite quartic zero divisible by 6263 must have a prime cofactor
in the surviving residue class. A composite cofactor would have
exactly two prime factors by the 9203 floor, and the pair screen
rules that out.
Reproduce the divisor table with
`python3 problems/a284760/screen_6263_prime_pairs.py 9203 100270433 --witnesses`.
Omit `--witnesses` to print the three modular-sum inputs and their
proposed residues. The divisor-list mode requires an exclusive product
bound that leaves at most one partner above the prime floor. The
modular-sum mode enumerates every partner in the surviving class
below the bound. Lean verifies the generated evidence.
For products below 142,324,395, the same screen covers 1,364 odd
values of the smaller factor. Lean checks the divisor witnesses
in windows of up to 64 and proves there are at most 33 candidates,
each with a uniquely determined partner in the bounded interval.
Lean verified a nonzero square residue at every one of the
33 smaller primes, excluding the entire window. Thus an odd
composite quartic zero divisible by 6263 below
6263·142,324,395 = 891,377,685,885 must have a prime cofactor in
the surviving class. The same cutoff now applies to the cofactor
window theorem.
[Pair screen](problems/a284760/Factor6263PairScreen.lean) ·
[Modular-sum certificates](problems/a284760/Factor6263PairCertificates.lean)
The general partner theorem writes each partner as its first
representative above the prime floor plus a multiple of 6262.
At floor 9403 and product cutoff 206,179,581 only two translates can
occur. Lean verified coverage of both slots for all 2,478 odd
smaller-factor values, leaving at most 117 pairs. Reproduce the
divisor rows with `screen_6263_prime_pairs.py 9403 206179581 --slot-witnesses 2`.
The numerical checks found nonzero square residues for all candidate
pairs. Lean verified the first 13 new pairs, raising the certified
product floor to 154,862,549. Any odd composite quartic zero divisible
by 6263 below 969,904,144,387 must therefore have a prime cofactor.
A further 12 verified pairs raise the certified product floor to
163,861,043. The next 12 bring it to 173,003,563 and the full-input
cutoff to 1,083,521,315,069. Reproduce the latest Lean wrapper with
`screen_6263_prime_pairs.py 9403 173003563 --lean-interval 163861043`.
Six more verified pairs raise the certified product floor to
178,226,071 and the full-input cutoff to 1,116,229,882,673.
A further six verified pairs raise the certified product floor to
183,191,837 and the full-input cutoff to 1,147,330,475,131.
Ten more checked pairs raise those bounds to 188,182,651 and
1,178,587,943,213, respectively.
The next six raise them to 192,810,269 and 1,207,570,714,747.
Ten further verified pairs raise the certified product floor to
198,821,789 and the full-input cutoff to 1,245,220,864,507.
The final ten certificates complete the wider interval. Lean excludes
all 117 pairs below the product cutoff 206,179,581. An odd composite
quartic zero divisible by 6263 below 1,291,302,715,803 must therefore
have a prime cofactor in the surviving class.
[Wider pair screen](problems/a284760/Factor6263PairScreen206179581.lean)
· [Final checked interval](problems/a284760/Factor6263PairCertificates206179581.lean)

With the prime floor 9601, a product below 272,543,587 allows
three partner slots. Lean checked coverage of all three slots at
3,454 odd values of the smaller factor, leaving at most 218 pairs.
Generate the checked module with
`screen_6263_prime_pairs.py 9601 272543587 --lean-slot-screen 3`.
The generated source has SHA-256
`fa425a75a98cef090f6f7cc584958a419c4dd70cdf06766fedd3d31296116c67`.
There are 113 additional pairs above the previous cutoff. Their
numerical square residues are nonzero and the Lean certificates are running.
The first seven new pairs passed, raising the certified product
floor to 209,918,053 and the full-input cutoff to 1,314,716,765,939.
Generate the interval proof with
`screen_6263_prime_pairs.py 9601 209918053 --lean-interval 206179581`.
[Checked interval](problems/a284760/Factor6263PairCertificates209918053.lean)
Seven further verified pairs raise the certified product floor to
213,625,157 and the full-input cutoff to 1,337,934,358,291.
[Checked interval](problems/a284760/Factor6263PairCertificates213625157.lean)
Sixteen further verified pairs rule out composite cofactors below
223,969,981, giving a full-input cutoff of 1,402,723,991,003.
Generate this interval with
`screen_6263_prime_pairs.py 9601 223969981 --lean-interval 213625157`.
[Checked interval](problems/a284760/Factor6263PairCertificates223969981.lean)
Four more verified pairs raise the certified cofactor product floor to
226,712,737 and the full-input cutoff to 1,419,901,871,831.
Generate this interval with
`screen_6263_prime_pairs.py 9601 226712737 --lean-interval 223969981`.
[Checked interval](problems/a284760/Factor6263PairCertificates226712737.lean)
Six more verified pairs raise the certified cofactor product floor to
231,258,949 and the full-input cutoff to 1,448,374,797,587.
Generate this interval with
`screen_6263_prime_pairs.py 9601 231258949 --lean-interval 226712737`.
[Checked interval](problems/a284760/Factor6263PairCertificates231258949.lean)

The certified prime floor 9803 allows a four-slot grid to cover cofactor
products below 341,644,353. Lean checked coverage over 4,341 odd smaller
factors, leaving 332 possible pairs. Generate the grid with
`screen_6263_prime_pairs.py 9803 341644353 --lean-slot-screen 4`.
Its source SHA-256 is
`17e3a0b33e09b8da7836e8f91690aef18ce60a577c77814667569aaf26421e7d`.
The 130 pairs beyond the three-slot grid all have numerically nonzero
square residues. The first interval checked with the new grid raises the
formal cofactor cutoff to 234,058,063 and the full-input cutoff to
1,465,905,648,569. Generate the interval with
`screen_6263_prime_pairs.py 9803 234058063 --lean-interval 231258949`.
[Checked interval](problems/a284760/Factor6263PairCertificates234058063.lean)
The next checked interval raises the formal cofactor cutoff to
235,297,939 and the full-input cutoff to 1,473,670,991,957.
Generate the interval with
`screen_6263_prime_pairs.py 9803 235297939 --lean-interval 234058063`.
[Checked interval](problems/a284760/Factor6263PairCertificates235297939.lean)
The next checked interval raises the formal cofactor cutoff to
241,033,931 and the full-input cutoff to 1,509,595,509,853.
Generate the interval with
`screen_6263_prime_pairs.py 9803 241033931 --lean-interval 235297939`.
[Checked interval](problems/a284760/Factor6263PairCertificates241033931.lean)
The next checked interval raises the formal cofactor cutoff to
246,331,583 and the full-input cutoff to 1,542,774,704,329.
Generate the interval with
`screen_6263_prime_pairs.py 9803 246331583 --lean-interval 241033931`.
[Checked interval](problems/a284760/Factor6263PairCertificates246331583.lean)
The next checked interval raises the formal cofactor cutoff to
252,305,531 and the full-input cutoff to 1,580,189,540,653.
Generate the interval with
`screen_6263_prime_pairs.py 9803 252305531 --lean-interval 246331583`.
[Checked interval](problems/a284760/Factor6263PairCertificates252305531.lean)
The next checked interval raises the formal cofactor cutoff to
252,900,421 and the full-input cutoff to 1,583,915,336,723.
Generate the interval with
`screen_6263_prime_pairs.py 9803 252900421 --lean-interval 252305531`.
[Checked interval](problems/a284760/Factor6263PairCertificates252900421.lean)
The next checked interval raises the formal cofactor cutoff to
256,375,831 and the full-input cutoff to 1,605,681,829,553.
Generate the interval with
`screen_6263_prime_pairs.py 9803 256375831 --lean-interval 252900421`.
[Checked interval](problems/a284760/Factor6263PairCertificates256375831.lean)
The next checked interval raises the formal cofactor cutoff to
259,569,451 and the full-input cutoff to 1,625,683,471,613.
Generate the interval with
`screen_6263_prime_pairs.py 9803 259569451 --lean-interval 256375831`.
[Checked interval](problems/a284760/Factor6263PairCertificates259569451.lean)
The next checked interval raises the formal cofactor cutoff to
262,825,691 and the full-input cutoff to 1,646,077,302,733.
Generate the interval with
`screen_6263_prime_pairs.py 9803 262825691 --lean-interval 259569451`.
[Checked interval](problems/a284760/Factor6263PairCertificates262825691.lean)
The next checked interval raises the formal cofactor cutoff to
264,397,453 and the full-input cutoff to 1,655,921,248,139.
Generate the interval with
`screen_6263_prime_pairs.py 9803 264397453 --lean-interval 262825691`.
[Checked interval](problems/a284760/Factor6263PairCertificates264397453.lean)

At the certified floor 10211, Lean checked a five-slot grid over
5,190 odd smaller factors. Below the prior grid limit, the stronger
floor removes 40 of the 332 candidate pairs. The enlarged grid
covers products below 423,970,931 and leaves 460 candidates.
Generate it with
`screen_6263_prime_pairs.py 10211 423970931 --lean-slot-screen 5`.
Its source SHA-256 is
`7fa3b6f869290a0c33d0d744e134c05dc3c6a5281e4cca9e32c24c572a21a2a6`.
The 168 pairs beyond the four-slot grid all have numerically nonzero
square residues and are in Lean replay. The stronger floor alone
closes the first interval with the new grid, reaching cofactor cutoff
266,244,743 and full-input cutoff 1,667,490,825,409.
Generate that interval with
`screen_6263_prime_pairs.py 10211 266244743 --lean-interval 264397453`.
[Checked interval](problems/a284760/Factor6263PairCertificates266244743.lean)
The next checked interval raises the formal cofactor cutoff to
268,304,941 and the full-input cutoff to 1,680,393,845,483.
Generate the interval with
`screen_6263_prime_pairs.py 10211 268304941 --lean-interval 266244743`.
[Checked interval](problems/a284760/Factor6263PairCertificates268304941.lean)
The next interval combines 67 verified modular sums and raises the
formal cofactor cutoff to 307,404,869. The full-input cutoff is
1,925,276,694,547. Generate the interval with
`screen_6263_prime_pairs.py 10211 307404869 --lean-interval 268304941`.
[Checked interval](problems/a284760/Factor6263PairCertificates307404869.lean)
The next checked interval raises the formal cofactor cutoff to
310,122,577 and the full-input cutoff to 1,942,297,699,751.
Generate the interval with
`screen_6263_prime_pairs.py 10211 310122577 --lean-interval 307404869`.
[Checked interval](problems/a284760/Factor6263PairCertificates310122577.lean)
The next checked interval raises the formal cofactor cutoff to
313,767,061 and the full-input cutoff to 1,965,123,103,043.
Generate the interval with
`screen_6263_prime_pairs.py 10211 313767061 --lean-interval 310122577`.
[Checked interval](problems/a284760/Factor6263PairCertificates313767061.lean)
The next checked interval raises the formal cofactor cutoff to
320,022,799 and the full-input cutoff to 2,004,302,790,137.
Generate the interval with
`screen_6263_prime_pairs.py 10211 320022799 --lean-interval 313767061`.
[Checked interval](problems/a284760/Factor6263PairCertificates320022799.lean)

At the certified floor 10427, Lean checked a six-slot grid over
5,973 odd smaller factors. Below the prior grid limit, the stronger
floor removes 22 of 460 pairs. The enlarged grid covers products below
500,485,573 and leaves 586 candidates. Generate it with
`screen_6263_prime_pairs.py 10427 500485573 --lean-slot-screen 6`.
Its source SHA-256 is
`e2902a0d0421473c2060818c253f297aaae17be404642e2c7c3bacaef22dc0cc`.
The 148 pairs beyond the five-slot grid have numerically nonzero
square residues and are in Lean replay. The first checked interval
raises the formal cofactor cutoff to 321,375,391 and the full-input
cutoff to 2,012,774,073,833. Generate the interval with
`screen_6263_prime_pairs.py 10427 321375391 --lean-interval 320022799`.
[Checked interval](problems/a284760/Factor6263PairCertificates321375391.lean)
The next checked interval raises the formal cofactor cutoff to
323,635,973 and the full-input cutoff to 2,026,932,098,899.
Generate the interval with
`screen_6263_prime_pairs.py 10427 323635973 --lean-interval 321375391`.
[Checked interval](problems/a284760/Factor6263PairCertificates323635973.lean)
The next checked interval raises the formal cofactor cutoff to
324,794,443 and the full-input cutoff to 2,034,187,596,509.
Generate the interval with
`screen_6263_prime_pairs.py 10427 324794443 --lean-interval 323635973`.
[Checked interval](problems/a284760/Factor6263PairCertificates324794443.lean)
The next checked interval raises the formal cofactor cutoff to
328,251,067 and the full-input cutoff to 2,055,836,432,621.
Generate the interval with
`screen_6263_prime_pairs.py 10427 328251067 --lean-interval 324794443`.
[Checked interval](problems/a284760/Factor6263PairCertificates328251067.lean)
The next checked interval raises the formal cofactor cutoff to
335,057,861 and the full-input cutoff to 2,098,467,383,443.
Generate the interval with
`screen_6263_prime_pairs.py 10427 335057861 --lean-interval 328251067`.
[Checked interval](problems/a284760/Factor6263PairCertificates335057861.lean)
The next interval uses 105 modular sum certificates and the
[six-slot grid](problems/a284760/Factor6263PairScreen500485573.lean)
to raise the cofactor cutoff to 392,017,013. Below
2,455,202,552,419, an odd composite quartic zero divisible by 6263
must have a prime cofactor. Generate the
[checked interval](problems/a284760/Factor6263PairCertificates392017013.lean)
with `screen_6263_prime_pairs.py 10427 392017013 --lean-interval 335057861`.
The [following interval](problems/a284760/Factor6263PairCertificates400808861.lean)
adds 14 modular sum certificates and increases the cofactor cutoff to
400,808,861 and the full-input cutoff to 2,510,265,896,443.
Generate it with
`screen_6263_prime_pairs.py 10427 400808861 --lean-interval 392017013`.
The [next checked interval](problems/a284760/Factor6263PairCertificates404396987.lean)
adds four modular sum certificates. It raises the cofactor cutoff to
404,396,987 and the full-input cutoff to 2,532,738,329,581.
Generate it with
`screen_6263_prime_pairs.py 10427 404396987 --lean-interval 400808861`.
The [interval through 406,250,539](problems/a284760/Factor6263PairCertificates406250539.lean)
adds seven modular sum certificates. It raises the full-input cutoff
to 2,544,347,125,757. Generate it with
`screen_6263_prime_pairs.py 10427 406250539 --lean-interval 404396987`.
The [interval through 411,009,659](problems/a284760/Factor6263PairCertificates411009659.lean)
adds 12 modular sum certificates and raises the full-input cutoff
to 2,574,153,494,317. Generate it with
`screen_6263_prime_pairs.py 10427 411009659 --lean-interval 406250539`.
The [interval through 413,182,573](problems/a284760/Factor6263PairCertificates413182573.lean)
adds six modular sum certificates and raises the full-input cutoff
to 2,587,762,454,699. Generate it with
`screen_6263_prime_pairs.py 10427 413182573 --lean-interval 411009659`.
With the prime floor of 10831, the
[seven-slot grid](problems/a284760/Factor6263PairScreen592076615.lean)
covers products below 592,076,615 and lists 800 candidates. Generate
it with `screen_6263_prime_pairs.py 10831 592076615 --lean-slot-screen 7`.
The [first checked interval](problems/a284760/Factor6263PairCertificates415512037.lean)
uses seven modular sum certificates. It raises the cofactor cutoff to
415,512,037 and the full-input cutoff to 2,602,351,887,731.
Generate it with
`screen_6263_prime_pairs.py 10831 415512037 --lean-interval 413182573`.
The [interval through 416,169,547](problems/a284760/Factor6263PairCertificates416169547.lean)
adds five modular sum certificates and raises the full-input cutoff
to 2,606,469,872,861. Generate it with
`screen_6263_prime_pairs.py 10831 416169547 --lean-interval 415512037`.
The [interval through 419,557,289](problems/a284760/Factor6263PairCertificates419557289.lean)
adds four modular sum certificates and raises the full-input cutoff
to 2,627,687,301,007. Generate it with
`screen_6263_prime_pairs.py 10831 419557289 --lean-interval 416169547`.
The [interval through 420,020,677](problems/a284760/Factor6263PairCertificates420020677.lean)
adds two modular sum certificates and raises the full-input cutoff
to 2,630,589,500,051. Generate it with
`screen_6263_prime_pairs.py 10831 420020677 --lean-interval 419557289`.
The [interval through 421,229,243](problems/a284760/Factor6263PairCertificates421229243.lean)
adds five modular sum certificates and raises the full-input cutoff
to 2,638,158,748,909. Generate it with
`screen_6263_prime_pairs.py 10831 421229243 --lean-interval 420020677`.
Three checked intervals add 119 modular sum certificates.
Their cofactor cutoffs are [440,628,919](problems/a284760/Factor6263PairCertificates440628919.lean),
[461,049,301](problems/a284760/Factor6263PairCertificates461049301.lean)
and [481,043,867](problems/a284760/Factor6263PairCertificates481043867.lean).
The last interval raises the full-input cutoff to 3,012,777,739,021.
Generate each interval with `screen_6263_prime_pairs.py 10831 UPPER --lean-interval LOWER`,
using 421229243 as the first lower bound and each upper bound as
the next lower bound.
Two further checked intervals add nine certificates and move
the cofactor cutoff through [487,856,923](problems/a284760/Factor6263PairCertificates487856923.lean)
to [490,380,509](problems/a284760/Factor6263PairCertificates490380509.lean).
The corresponding full-input cutoff is 3,071,253,127,867.
The [interval through 493,705,631](problems/a284760/Factor6263PairCertificates493705631.lean)
adds four certificates and raises the full-input cutoff to
3,092,078,366,953.
The [interval through 496,517,269](problems/a284760/Factor6263PairCertificates496517269.lean)
adds four certificates and raises the full-input cutoff to
3,109,687,655,747.
Four more certificates reach [499,472,933](problems/a284760/Factor6263PairCertificates499472933.lean).
With the prime floor of 11003 the
[eight-slot grid](problems/a284760/Factor6263PairScreen672272297.lean)
covers products below 672,272,297 and lists 991 candidates.
Generate it with `screen_6263_prime_pairs.py 11003 672272297 --lean-slot-screen 8`.
The [first checked interval](problems/a284760/Factor6263PairCertificates511771501.lean)
adds 37 modular sum certificates and raises the full-input cutoff
to 3,205,224,910,763. Generate it with
`screen_6263_prime_pairs.py 11003 511771501 --lean-interval 499472933`.
The [interval through 514,119,751](problems/a284760/Factor6263PairCertificates514119751.lean)
adds six certificates and raises the full-input cutoff to
3,219,932,000,513.
The [interval through 514,720,903](problems/a284760/Factor6263PairCertificates514720903.lean)
adds three certificates and raises the full-input cutoff to
3,223,697,015,489.
The [interval through 516,455,477](problems/a284760/Factor6263PairCertificates516455477.lean)
adds six certificates and raises the full-input cutoff to
3,234,560,652,451.
The [interval through 517,689,091](problems/a284760/Factor6263PairCertificates517689091.lean)
adds five certificates and raises the full-input cutoff to
3,242,286,776,933.
The [interval through 518,290,243](problems/a284760/Factor6263PairCertificates518290243.lean)
adds four certificates and raises the full-input cutoff to
3,246,051,791,909.
The [interval through 518,597,081](problems/a284760/Factor6263PairCertificates518597081.lean)
adds two certificates and raises the full-input cutoff to
3,247,973,518,303.
The [interval through 519,836,957](problems/a284760/Factor6263PairCertificates519836957.lean)
adds four certificates and raises the full-input cutoff to
3,255,738,861,691.
The [interval through 522,730,001](problems/a284760/Factor6263PairCertificates522730001.lean)
adds seven certificates and raises the full-input cutoff to
3,273,857,996,263.
The [interval through 523,738,183](problems/a284760/Factor6263PairCertificates523738183.lean)
adds two certificates and raises the full-input cutoff to
3,280,172,240,129.
The [interval through 524,301,763](problems/a284760/Factor6263PairCertificates524301763.lean)
adds three certificates and raises the full-input cutoff to
3,283,701,941,669.
The [interval through 525,792,119](problems/a284760/Factor6263PairCertificates525792119.lean)
adds five certificates and raises the full-input cutoff to
3,293,036,041,297.
The [interval through 527,445,287](problems/a284760/Factor6263PairCertificates527445287.lean)
adds three certificates and raises the full-input cutoff to
3,303,389,832,481.
The [interval through 530,087,851](problems/a284760/Factor6263PairCertificates530087851.lean)
adds seven modular sum certificates and uses the verified prime floor
11213 to exclude the remaining row at 11071. The full-input cutoff
is 3,319,940,210,813. Generate it with
`screen_6263_prime_pairs.py 11003 530087851 --lean-interval 527445287 --prime-floor 11213`.

For the short index k = (n−3) mod (p−1), Lean verifies
gcd(k+3,p−1) = gcd(n,p−1). If p is the least prime divisor of n,
this gcd is 1. The exceptional-prime floor gives a further filter
at every prime p ≤ 140,454,038 for odd quartic zeros. The gcd must
be 1, 6263, or one prime at least 11213. It divides the even
predecessor p−1 and is odd, so it is smaller than 6263·11213.
The extended bound is p ≤ 251,462,738. In that range, the gcd
may also be 6263 times a prime at least 11213. At any p, the gcd
inherits the prime floor and cannot be divisible by 6263².
The script now checks those factor restrictions directly at every
tested prime. Earlier numerical runs used scope-limited gcd filters
at floors 7817 and 9601.

[BernoulliIndexGcd.lean](problems/a284760/BernoulliIndexGcd.lean)
excludes indices 36 and 42 at every prime divisor. Each exact
Bernoulli numerator has a single prime factor, certified by a
Lucas test with kernel-checked binary modular powers. In both
cases 3 divides k+3 and the predecessor of the numerator prime.
The gcd identity would force 3 to divide the input, which the
quartic condition excludes. The reduced-index floor remains 30
in general. The same Lucas certificates and the prime floor show
that indices 30, 32, 34 and 38 require prime divisors 1001259881,
305065927, 151628697551 and 154210205991661, respectively.
The cofactor is at least 6263 and congruent to k+3 modulo p−1.
When k+3 is smaller than both 6263 and p−1, the cofactor must be
at least p−1. This raises the input bound for the reduced-index
floor of 40 to 305065927·305065926 = 93,065,219,511,303,402.
The numerator factors at indices 40 and 44 force p ≥ 2947939.
Together with the exclusion at index 42, this gives a reduced-index
floor of 46 below 2947939·2947938 = 8,690,341,399,782.
At that same cutoff, index 46 has no possible prime divisor and
index 48 reduces to the single cube test at 56039. The checked
numerator factorizations give these reductions. The modular sum
at 56039 is 51979396311592 modulo 56039³. The checked nonzero
residue raises the reduced-index floor to 50 at the same cutoff.
[Index 48 certificate](problems/a284760/BernoulliIndex48.lean)
At the same cutoff, the numerator factorization rules out index 50
and leaves only the cube test at 58741 for index 52. Its checked
nonzero residue is 172708130819293 modulo 58741³, giving a
reduced-index floor of 54.
[Index 52 certificate](problems/a284760/BernoulliIndex52.lean)
Index 54 has numerator primes 39409, 660183281 and
1120412849144121779. The first would force 3 to divide the input.
The other two exceed the cutoff once the cofactor residue is imposed.
This raises the reduced-index floor to 56 at the same input bound.

At index 56, Lean reduces the exclusion to local cube tests at
113161 and 163979. The checked residues are 421989544444634
and 1068869108642191, respectively. Their nonvanishing gives
a reduced-index floor of 58 at the same input bound.
[Index 56 certificate](problems/a284760/BernoulliIndex56.lean)
Lean rules out index 60 at this cutoff and reduces index 58 to the
single cube test at 186707. Its checked residue is
5986736331523411 modulo 186707³, giving a reduced-index floor of 62.
[Index 58 certificate](problems/a284760/BernoulliIndex58.lean)
At the same cutoff, Lean rules out indices 64 and 66 and reduces
indices 62 and 68 to cube tests at 266689 and 123143, respectively.
The checked cube residues are 5871916755845760 and 1060811502499795.
Their nonvanishing gives a reduced-index floor of 70.
[Index 62 and 68 certificates](problems/a284760/BernoulliIndex68.lean)
At the same cutoff, Lean rules out indices 72 and 74 and reduces
indices 70 and 76 to cube tests at 688531 and 58231, respectively.
The checked residues at 688531 and 58231 are 86347061050340618 and
157504952818450, respectively, giving a reduced-index floor of 78.
[Index 70 and 76 certificates](problems/a284760/BernoulliIndex76.lean)
Lean rules out indices 78, 80 and 84 at the same cutoff. Index 82
reduces to the cube test at 38189. Its checked nonzero residue
12950589522480 gives a reduced-index floor of 86.
[Index 82 certificate](problems/a284760/BernoulliIndex82.lean)
For indices 88 and 94, the large candidate primes 2682679 and 2459153
would each allow only two cofactors below the same cutoff. Lean
checks that all four cofactors have forbidden small prime divisors.
This eliminates both local cases without evaluating their cube sums.
[Cofactor certificate](problems/a284760/BernoulliIndexCofactor.lean)
Lean also rules out index 90. For indices 86 and 92, the checked
cube residues at 21563 and 108023 are 2398743957071 and
158044509756776, respectively. Together these exclusions give a
reduced-index floor of 96 at the same input bound.
[Index 86 and 92 certificates](problems/a284760/BernoulliIndex92.lean)

At index 98, the candidate prime 1671211 permits four cofactors
below the same cutoff. Lean leaves only 1671311 after excluding
the other three by small prime divisors. The remaining input is
2,793,113,327,621. Lean verifies the larger factor is prime, leaving a square test
at exponent 1671208.
The direct residue is 2101770518538 modulo 2793280458721.
Lean replay of that residue has started.
The checked numerator factorizations also rule out indices 96, 100,
102 and 104 at the same input cutoff. The square test at 1671311
is the only remaining hypothesis in Lean's theorem raising the
reduced-index floor from 96 to 106.

A divisor q ≥ 7 of an odd quartic zero also restricts the index
at every prime divisor p with p−1 = 2bq. Lean proves that p must
divide a Bernoulli numerator at one of the b indices
q(2j+1)−3 for 0 ≤ j < b. In particular, if 6263 and 12527 both
divide the input, the only index at 12527 is 6260. A separate
packed certificate verifies that 12527 does not divide the
numerator of B_6260. This rules out the pair at every multiplicity,
with arbitrary additional factors.

For the pair 6263 and 37579, the three allowed short indices
are 6260, 18786 and 31312. Lean checks the corresponding
prime-square residues 239904336, 743425357 and 183197625
modulo 37579² in modular-sum blocks, then uses their nonvanishing
to rule out the pair at every multiplicity. The three sums also
agree with an independent Python modular exponentiation.

For p−1 = 2b·6263, the verified survivor class modulo 6262
further requires j ≡ 1644 modulo gcd(b,3131). Lean packages the
remaining indices as a progression with exactly b/gcd(b,3131)
entries. At p = 2,718,143 this cuts 217 indices to seven. Direct
integer modular sums at those seven indices were all nonzero
modulo p², and an independent Python sum agreed at index 18786.
The progression rule is kernel-checked. The seven residues have
been checked numerically.

The numerical chirp screen can apply this restriction with
`--gcd-filter` before computing cube sums. It reports how many
square survivors the restriction removes and checks the prime
bound at startup. Across primes 7 through 1200, it skipped 24 of
90 cube checks, with zero cube survivors in both runs. The default
run computes a cube sum for every square survivor.

The packed Bernoulli generator also accepts `--coprime-rows`
with `--prime-screen`. Lean checks the full list of zero rows,
then checks cube sums only where the index plus three is coprime
to p−1. The certificate requires n coprime to p−1. The verified
prime floor supplies this for every tested prime below 12527.
For p = 7901 the checked list [2472, 4286] shrinks to [4286],
and the final exclusion passes using the prime floor. At p = 103
the same option removes the only cube row, and the default
certificate with that row also passes.

Generate the chirp prerequisite with
`python3 problems/a284760/generate_prime_range.py 2204 2399 OUTPUT --batch-size 2`
and each Bernoulli prerequisite with
`python3 problems/a284760/generate_bernoulli_certificate.py PRIME DEGREE OUTPUT --prime-screen`
where DEGREE is PRIME−3.
At p=10007 the complete Bernoulli certificate used about 3.8 GiB
at peak, where the direct chirp recurrence was killed on memory.
At p=20011 the Bernoulli vector has one candidate, index 8452.
The combined cube check initially exceeded memory. Its cube residue
5,923,310,269,832 and final exclusion instead passed using
`--cube-block-size 2048`. The generator also supports `--block-size`
to split the input digit checks and product scan. At p=40009, the
complete degree-40006 prime-factor exclusion passed with
`--block-size 4096 --cube-block-size 4096 --limb-bits 4096`. The peak
per-module memory was about 3.1 GiB. Lean combined the verified
blocks using their explicit endpoints and found no candidate index.

Direct modular sums at the shortlisted exponents verify the next digit. This independent method
reproduced the sole survivor p = 6263 through 10,000 and checked the
mod-p² shortlist of 631 exponent classes. Extending to 15,000 checked
6,147,106 classes, with 894 classes shortlisted modulo p² and the same
sole survivor modulo p³. Extending to 24,000 checked 15,051,039
classes, with 1,337 shortlisted and the same sole surviving prime.
The exception e ≡ 2 mod p−1 cannot survive the
first filter by Kummer's congruence with B_2/2 = 1/12 and p ∤ e.

## Finiteness of standard-map periodic points

Fix a nonzero kick K and a positive integer q. Write `zᵢ = exp(i xᵢ)`
for the angle coordinates of a q-periodic sequence, using cyclic
indices. The kick equation and the angle update give
`xᵢ₊₁ + xᵢ₋₁ - 2xᵢ = K sin(xᵢ)` modulo 2π. Exponentiating gives
the holomorphic equations on `(ℂ*)^q`

```text
exp(fᵢ) = zᵢ₊₁ zᵢ₋₁ / zᵢ²,    fᵢ = (K/2)(zᵢ - 1/zᵢ).
```

The phase point is recovered from `z₀` and the momentum
`z₀/z_{q-1}` in circle coordinates, including when indices coincide
for q=1 or 2. Thus infinitely many phase points fixed by the qth
iterate give infinitely many distinct solutions on the compact
unit torus. An accumulation point is nonisolated in the complex
analytic zero set of these equations. A positive-dimensional local
branch supplies a nonconstant holomorphic disc through the point.
[Analytic curve selection, Proposition 9.5.2](https://mingchenxia.github.io/Pome/sections/complex-spaces-and-modifications--analytic-curves-and-finite-maps/)

Restrict the equations to this disc and take holomorphic germs at
its center. Select a basis of r of the `fᵢ` modulo constants for
the rational span of all their classes. Every `fᵢ` is a rational
linear combination of the selected germs plus a complex constant.
Every `zᵢ` satisfies `zᵢ² - (2fᵢ/K) zᵢ - 1 = 0`, so the field
generated by all `zᵢ` over ℂ is algebraic over the field generated
by the r selected germs. In particular its transcendence degree
is at most r. It contains each selected germ and its exponential
by the periodic equations.

A nonconstant disc forces `r>0`: if all `fᵢ` are constant, the
quadratic equations force each holomorphic `zᵢ` to be constant
as well. Ax's theorem applied to the r selected germs gives
transcendence degree at least `r+1` for the field they generate
together with their exponentials. Its hypotheses hold by rational
independence modulo constants, upon taking the Taylor series of
the germs in one complex variable. This contradicts the upper
bound. Hence the set of points fixed by each iterate is finite,
and so is the subset of any specified least period.
[Ax, On Schanuel’s conjectures](https://annals.math.princeton.edu/1971/93-2/p03)
· [Power-series formulation, Corollary B](https://arxiv.org/abs/1204.0498)

This gives a handwritten disproof of the exact existential
statement. The pinned Mathlib has derivations and transcendence
bases, but a search found neither Ax's theorem nor holomorphic
curve selection. Both are still required for this Lean route.

## Period-three orbits of the standard map

The [exact statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-304010.lean)
asks whether infinitely many points can have a fixed positive least
period for some nonzero kick. The following argument excludes period
three for every such kick. A translation of the angle by π conjugates
opposite kicks, so take `e = K/3 > 0`.

For three angle lifts `x₀,x₁,x₂` in `[0,2π]`, set
`t = (x₀+x₁+x₂)/3`. The momentum recurrence modulo 2π gives
`F(xᵢ) = t + 2πmᵢ/3` for `F(x) = x + e sin x` and integers
`mᵢ`. Indeed, the second difference at each angle is the sum of
the other two angles minus twice that angle. Conversely, these
three equations reconstruct a periodic point with initial
momentum `x₀ - x₂` modulo 2π. Only finitely many integer triples
and monotonicity branches can occur on the compact lift range.
On an intersection of three branch intervals solve
`Σ Fᵢ⁻¹(t + 2πmᵢ/3) = 3t`.

- For `0 < e < 1`, the increasing inverse is analytic, with
  `F⁻¹(t+2π)=F⁻¹(t)+2π`. If the sum were affine, its derivative
  would be constant. The Fourier coefficient of the inverse
  derivative at positive integer n is the mean of
  `exp(-in(x+e sin x))` over one x period, by the change of
  variables `t=F(x)`. Expanding the sine exponential gives terms
  `(-1)^(n+j) (ne/2)^(n+2j)/(j!(n+j)!)`. For n equal to 1 or 3,
  the alternating terms decrease strictly from a nonzero first
  term, since the first ratio is at most `n²/(4(n+1))<1` and
  subsequent ratios decrease. If any residue of m modulo 3 occurs more than once, the first
  coefficient survives the sum of the three translates. If each
  residue appears once, the third coefficient survives.
- At `e=1`, the inverse is increasing with cubic singularities
  at the images of odd multiples of π. On each common branch
  interval there is an endpoint where at least one inverse
  derivative diverges to positive infinity. All three terms have
  nonnegative derivative, excluding a constant derivative.
- For `e>1`, each branch interval has a finite minimum and
  maximum endpoint. At either common endpoint, at least one
  term has derivative asymptotic to a nonzero constant times the
  inverse square root of the distance to the endpoint. The
  absolute leading coefficient is the same at every fold
  because `|F''|` has the same value at all critical points.
  Cancellation requires exactly two singular terms, one from an
  increasing branch and one from a decreasing branch. The
  increasing branch ranges are 2π longer than the decreasing
  branch ranges, so the pairs at the two endpoints differ.
  They share one branch, whose own range is the full common
  interval. It must be decreasing, since the other two ranges
  cover it and have the opposite orientation. At its lower and
  upper ends the increasing branches that meet it are the two
  adjacent increasing branches, up to 2π shifts of the inverse
  arguments and outputs. Indeed, maxima differ from maxima and
  minima from minima by integer multiples of 2π, and matching
  either endpoint fixes the corresponding adjacent branch.
  Reduce the shared decreasing branch to the one centered at π.
  At `t=π` the three roots are `π-y,π,π+y`, with
  `0<y<π` and `e sin y=y`. The sum of the derivatives is
  `2/(1-e cos y)-1/(e-1)`. The first denominator is positive
  since `sin y-y cos y>0`. Substitution reduces the inequality
  that the derivative sum is less than 3 to
  `sin y > (3y-2 sin y) cos y`. For `y≥π/2` this follows
  from the signs. Below π/2 it is equivalent to
  `tan y+2 sin y>3y`, whose difference from equality has
  derivative `(1-cos y)²(1+2 cos y)/cos² y>0` and value zero at
  y=0. Thus the sum cannot be affine in this case either.

At a critical endpoint each inverse term has a convergent expansion
in the square or cube root of the distance to it. This follows by
factoring the critical equation as a power of the distance in the
angle times an analytic nonvanishing factor, taking the root of
that factor, and applying the analytic inverse theorem. Consequently
a nonzero branch difference has isolated zeros even at the finite
endpoints after reparameterization. The compact lift range has
only finitely many solutions. Numerical checks verified the first
and third coefficients and reconstructed phase-space points for
six signed kicks with `|K|<3`. Eight choices of `e>1` checked
the midpoint derivative inequality. The period-four recurrence
separates into equations for the two sums of opposite angles, so
the period-three argument alone leaves higher periods open.

## Small-kick period-four check

Let `e=|K|/2` and `H=(x ↦ x+e sin x)⁻¹` for `0<e≤1`.
Changing the sign of K just translates the angles by π.
Opposite-angle means s and t satisfy `s=A(t), t=B(s)`, where
each of A and B is an average of two translates
`H(x + πmᵢ)`. This follows from the same second-difference
equation. There are finitely many integer choices on the compact
angle lift range.

If `0<e<1` and one pair has equal parity, call its average A.
It is a translate of H. Its inverse is a translate of
`x+e sin x`, whose derivative has zero second Fourier
coefficient. The derivative of B has a nonzero second
coefficient because the two π shifts agree in frequency two
and the inverse derivative's alternating series at n=2 is
nonzero. Therefore `B∘A` is not the identity.

If both pairs have mixed parity, define
`P(t)=(H(t)+H(t+π)-π)/2`. Both averages are translates of P
by odd multiples of π/2 and `P'` is π-periodic.
Here `P(0)=0`, `P'(0)=1/(1-e²)`, and
`P'(π/2)=1/(1+e cos x)` with `x=H(π/2)`.
Since `cos x=sin(e sin x)<e`, the derivative of `B∘A` at
0 is greater than one. This again excludes the identity.
Analyticity on the compact lift range gives finitely many
solutions in both parity cases.

At `e=1` both averages are continuous and strictly increasing.
Where finite, each derivative is at least 1/2. Wherever one
inverse meets a cubic critical value, its derivative tends to
positive infinity. The singular arguments of A and the preimages
under A of singular arguments of B are locally finite, and every
interval between them has a finite singular endpoint. Thus the
derivative of `B∘A` diverges at those endpoints, which both
excludes an identity on the interval and prevents accumulation
of roots of `B(A(t))-t` at its ends. There are finitely many
period-four points for `0<|K|≤2`. Numerical checks at six
signed kicks below the threshold verified the frequency-two
coefficient, the mixed-case derivative inequality, and direct
phase-space reconstruction from sampled roots.

## Strict value bounds in the stationary energy game

Existence follows from the monotone one-round matrix-game value
operator on `[-1,1]^(ℕ×ℕ)` and the finite minimax theorem. The
pinned library search found `OrderHom.lfp` and the trivial minimax
inequality, but did not find finite matrix-game minimax.

For MO 503445, the value is exactly 1 when `a≥2b+2` and
exactly −1 when `b≥2a+2` in every solution. The dominant player
always attacks. If the opponent gathers, the round ends in a
win. Otherwise the opponent loses at least one energy and the
dominance inequality is preserved, so finite induction in the
one-round saddle inequalities fixes the endpoint value.

Outside the opponent's sure-win region, `b≤2a+1), player one
can force a positive probability of winning within a finite
number of rounds, against any strategy. Randomize with full
support on the legal moves. Against Attack, Defend is legal:
if `a=0`, then `b≤1` and the opponent cannot attack. Against
Defend, Gather. Against Gather, Attack wins if legal and Gather
is available otherwise. Each of these branches preserves
`b≤2a+1` until a win and strictly decreases the natural-number
rank `3b+4 max(2-a,0)` in a continuing round. Against Attack the
rank drops by at least two, against Defend by at least three, and
against Gather when `a<2` it drops by one. Thus regardless of
the opponent's mixed move, a terminal win has a probability
bounded below by a positive constant depending on the initial
rank. Equivalently, rank induction with the one-round matrix
guarantee shows every solution has `v(a,b)>-1` there: for each
opposing move the uniform legal mixture gives positive mass to
a win or a smaller-rank state of value greater than −1, with all
other entries at least −1. Swapping the players gives the strict
upper bound outside player one's sure-win region. An exact
enumeration checked 15,105 rank-decreasing replies through
energy 100 for both coordinates.

For a fixed point antisymmetric under player exchange, the value vanishes on the diagonal
and is strictly positive above it. Nonnegativity above the
diagonal follows by induction from always attacking: against
Defend or Attack the successor preserves the weak lead and
decreases the energy sum. The only ahead state where Attack
is illegal is `(1,0)`, where Gather goes to `(2,1)` and
attacking there guarantees at least the diagonal value 0.
At `(2,1)` a mixture of Attack and Gather gives a positive
payoff against both legal opposing moves, since Gather against
Defend reaches `(3,0)` and Attack against Gather wins. This
also gives strict positivity at `(1,0)`. For `a>b≥1`, mix
mostly Attack with a small positive mass on Defend. Against
Gather the immediate win dominates any loss. Against Attack,
both continuations have a strict lead and smaller second energy.
Against Defend, the attacking continuation preserves a weak lead
and the defending continuation has a strict lead and smaller
second energy. This gives strict positivity by induction in b.

At a diagonal state `(n,n)` with `n≥2`, the skew payoff matrix
in Gather, Attack, Defend order has upper triangle
`(-1,x,-y)`, where `x=v(n+1,n-1)>0` and
`y=v(n-1,n-2)>0`. Its unique optimal mixture has weights
proportional to `(y,x,1)`: all three pure-response payoffs
vanish for this positive mixture, and any optimum against it
must make all three payoffs vanish. Both players therefore
gather with positive probability and all diagonal energies
are reachable for an antisymmetric fixed point. Extending that step
to arbitrary solutions requires a separate symmetry or
uniqueness argument, as in the competing desk plan.
[Source question](https://mathoverflow.net/questions/503445/the-nash-equilibrium-of-an-attack-defense-game-with-infinite-energy-levels)
· [Competing desk plan](https://lefttosolve.com/api/desk/board?problem=mo-503445)

## Recovering two A₂ blocks from the ordinary derived category

For [MO 314570](https://lefttosolve.com/p/mo-314570), take
`k = algebraic closure of 𝔽₂`, `R = k(1→2)`, and `A = R × R`.
The regular left module is basic, there are four pairwise
nonisomorphic simples, and the Ext-quiver is two disjoint arrows.
The semisimple witness `k³` fails: the ordinary derived categories
of `k³` and `k⁴` both split into a product of vector-space
categories indexed by countably many simple-and-shift pairs.
The arrow in each of the two proposed blocks links the shifts
and makes this reindexing obstruction inapplicable.

Every R-module is a representation `V→W` of one arrow.
Splitting its kernel in V and image in W, and choosing bases,
decomposes it into copies of `S₂=(0→k)`, `P₁=(k→k,id)`,
and `S₁=(k→0)`. The first two are projective and
`0→S₂→P₁→S₁→0` is a projective resolution of length one.
Every unbounded complex splits in the derived category as the
coproduct of its cohomology modules placed in their degrees.
For each degree n, choose a length-one projective resolution of
`Hⁿ`, lift its degree-n term through the surjection from cycles
onto `Hⁿ`, and lift the degree-`n−1` map through the surjection
onto boundaries. The coproduct of these chain maps is a
quasi-isomorphism, since coproducts of modules are exact.
Thus every object of `D(A)` is a coproduct of shifts of the
three arrow representations in each block. The ordinary
nonzero-Hom relation between distinct indecomposables is precisely
the successor relation on two directed integer lines. The arrows
are `S₂[n]→P₁[n]→S₁[n]→S₂[n+1]`. The only nonzero Ext¹ of
the three modules is from S₁ to S₂. The Hom and Ext tables were
checked by finite linear algebra over 𝔽₂. [One-arrow representations](https://waerden001.github.io/Examples_and_Counterexamples_in_Elementary_Algebraic_Geometry/cohomology/cohomology.html)

Suppose an ordinary equivalence `D(B)≌D(A)` is given and transport
the shift and triangles from `D(B)`. This does not assume that the
equivalence respects the original shift of `D(A)`. An ordinary
equivalence preserves the additive structure through its preservation
of zero objects and biproducts. The transported shift permutes the
two lines and translates the indices on each. Let Xᵢ be an
indecomposable and C the transported cone of its arrow to Xᵢ₊₁.
Exactness of `Hom(Xⱼ,−)` shows that C has nonzero Hom sources
only at Xᵢ₊₁ and the predecessor of the transported shift of Xᵢ.
In detail, the cokernel at `Hom(Xⱼ,Xᵢ₊₁)` is supported at
`j=i+1`. The kernel at `Hom(Xⱼ,ΣXᵢ)` is supported at the
predecessor of ΣXᵢ because two consecutive arrows compose to zero.
The cokernel at `j=i+1` also shows C is nonzero. Any summand of C
has two consecutive Hom sources in its line, and both must occur
among these two places. Therefore the shift stays in that line
and moves by either one or three positions.

The image T of the regular B-module is a finite sum of distinct
indecomposables because B is basic. Its shifts detect zero objects
by cohomology, so T meets both lines. Also
`Hom(T,ΣⁿT)=0` for every nonzero integer n, by projectivity in
`D(B)`. This excludes translation by one on either line.
With translation by three, the support of T on each line must
consist of two consecutive positions. Indeed any two positions
can be shifted to coincide or to have a successor arrow in one
direction. The Hom vanishing forces the shift used to be zero.
Hence their distance is at most one. A singleton would miss
one residue class even after testing Hom out of all its shifts
and therefore would not detect every nonzero object. Lean checks
both integer-line steps in [Line.lean](problems/mo-314570/Line.lean).

The endomorphism ring of T is the product of two triangular
matrix rings. Taking the opposite ring gives the same isomorphism
type, and `End(B) = Bᵒᵖ`. To recover the k-algebra structure,
transport the scalar map to the center `k × k`. Each projection
is a field embedding `k→k` fixing the prime field. Its image is
algebraically closed and contains every element algebraic over
the prime field, so it is onto. Apply its inverse coefficientwise
in that block. This proves `B≃ₐ[k]A` even though the supplied
derived equivalence need not be k-linear. The full argument is
handwritten. [Arrow.lean](problems/mo-314570/Arrow.lean) checks the linear
normal form and its lift to modules over the triangular algebra.
It also splits an arbitrary module using the two diagonal
idempotents and recovers its arrow by the off-diagonal action.
Lean checks the commuting-square characterization of all module
homomorphisms, including the criterion for a square to induce
the zero homomorphism. For a resolution of `f: V→W`, take the arrow
`V→V×W` given by first-factor inclusion. Map it to f by the
identity on the source and `(v,w)↦f(v)+w` on the target. Its
kernel is the arrow `0→V`, embedded on targets by
`v↦(v,-f(v))`. The middle term is a sum of the arrow types
`V→V` and `0→W`; each is a coproduct of the corresponding
one-dimensional projective type by choosing a basis. Lean instead
checks projectivity for any injective arrow directly. Lift both
coordinate maps through a surjective square and correct the target
lift on the source's image using a linear left inverse. The resulting
square still lifts the original morphism. The checked short exact
sequence therefore gives a length-one projective resolution of
every module over the one-arrow algebra. Lean now checks the
four off-diagonal Hom vanishings, the two nonzero Hom arrows,
and the nonsplit extension `0→S₂→P₁→S₁→0`. It identifies
`Ext¹(S₁,S₂)` with `End(S₂)` additively, checks the other
Ext¹ vanishings using projectivity and the exact sequence, and
proves that every Ext group of degree at least two vanishes. [DerivedSplit.lean](problems/mo-314570/DerivedSplit.lean)
checks the lift of each length-one presentation to a chain map into
the original complex. It transports the cokernel along the
degreewise two-term isomorphisms to prove the cohomology comparison
is an isomorphism in the target degree. The two-term complex is
exact in all other degrees because its first differential is monic.
Lean checks the projection to the cokernel stalk and the family of
degreewise comparisons for an unbounded complex. It also checks that
exact coproducts preserve a family of quasi-isomorphisms. For the comparison into the
original complex, Lean factors the coproduct endomorphism retaining
the distinguished summand through its projection and inclusion.
The endomorphism acts invertibly on cohomology, since the other
summands are exact in that degree. The split inclusion therefore
induces an isomorphism on cohomology. The assembled comparison gives
an unbounded quasi-isomorphism zigzag, which localizes to an
isomorphism with the coproduct of cohomology stalks. The exact
coproduct hypothesis is available for module categories. Lean identifies
each term of the stalk coproduct with the corresponding cohomology
object and checks that every differential vanishes. The arrow-module
normal form also has checked finitely supported basis coordinates for
the kernel, image, and cokernel. Lean identifies the normal form
with the product of those three arrow modules and checks that
coordinatewise direct sums of arrows induce coproducts of their
modules. Applying the comparison to all three factors and combining
their index sets gives the checked decomposition of every module as
a coproduct of the three standard modules. [Classification.lean](problems/mo-314570/Classification.lean)
checks that every indecomposable in the one-arrow derived category
is a standard stalk. It splits off a standard summand in a nonzero
cohomology degree before localization. The binary biproduct survives
localization, and indecomposability forces the complement to vanish.
The commuting-square description also gives the three scalar
endomorphism rings. The fully faithful stalk embedding preserves
these rings, so each standard stalk is indecomposable. Cohomology
distinguishes the stalk degrees, and the module Hom vanishings
distinguish the three labels in a fixed degree. Lean checks the
resulting parametrization by degree and standard module label. The
shift comparison identifies maps between stalks with Ext in degree
source minus target, and orthogonality gives zero in negative
Ext degrees. The checked Hom and Ext tables give the full
one-block graph: the label `(n, i)` is indexed by `-3*n+i`,
and a nonzero morphism stays at the same integer or advances by one.
[Product.lean](problems/mo-314570/Product.lean) checks that the
images of the two central idempotents recover any module over the
product algebra. A module map is determined by its two diagonal
components, so assembling two modules gives a categorical equivalence.
Lean lifts the equivalence to cochain complexes. Both projections
preserve finite limits and colimits, so their homology maps detect
quasi-isomorphisms componentwise. The product localization theorem
then gives an equivalence between the unbounded derived category
of the product algebra and the product of the two unbounded derived
categories. [TwoBlocks.lean](problems/mo-314570/TwoBlocks.lean)
checks that an indecomposable in a product category is supported in
exactly one factor. It transfers the classification to the witness
and checks the full nonzero-morphism relation. A morphism can be
nonzero exactly when both labels have the same block and the target
position is the source position or its successor. [TransportShift.lean](problems/mo-314570/TransportShift.lean)
checks that an ordinary autoequivalence permutes the lines and
translates their labels. Every nonzero witness object has a standard
line retract. The checked support argument therefore forces
translation by one or three once cone exactness gives the two allowed
positions. The successor Hom groups are cyclic over the coefficient field, so
any nonzero successor map generates under precomposition by source
endomorphisms. Lean checks the cone Hom support bound from exactness
at the cone and proves nonvanishing from exactness at the successor.
Lean transports both exactness conditions from a distinguished
triangle through the ordinary equivalence and concludes that the
unit shift stays in its block and moves it by one or three. The
integer shift by n translates by n times the corresponding amount.
[Generator.lean](problems/mo-314570/Generator.lean) checks that the
regular stalk is orthogonal to its nonzero shifts and that its shifts
detect every nonzero object. Transporting both conditions rules out
translation by one. The basic-module decomposition has distinct line
labels, so the support theorem gives exactly two adjacent summands in
each of the two blocks. [Endomorphisms.lean](problems/mo-314570/Endomorphisms.lean)
checks the triangular matrix multiplication on each adjacent pair,
splits the four summands by block, and identifies the endomorphism ring
with the product of two triangular rings. Right multiplication on the
left regular module and reflection of each triangular matrix across
its antidiagonal give the checked isomorphism of underlying rings.
[Scalars.lean](problems/mo-314570/Scalars.lean) checks that the center of
each triangular ring consists of scalars and each field embedding of
the algebraic closure of the prime field into itself is onto. It corrects
each block coefficientwise and checks the resulting algebra isomorphism.
[Witness.lean](problems/mo-314570/Witness.lean) proves that each vertex
module is simple by dimension one and uses the standard summand
classification to show that they exhaust the simple modules of one
block. The module equivalence gives the four distinct simple modules
of the product. The two matrix columns of each block give the four
distinct indecomposable summands of the witness regular module.
[WitnessExt.lean](problems/mo-314570/WitnessExt.lean) checks that the
coordinate inclusions preserve projectivity and short exact
sequences, so there is no Ext¹ edge out of a target vertex. All maps
from target vertices to source vertices vanish. The two-term projective
resolution computes the platform Ext¹ functor and gives zero between
source vertices. Thus a nonzero Ext¹ edge goes from a source to a
target, which excludes consecutive edges and cycles.
[Solution.lean](problems/mo-314570/Solution.lean) assembles the exact
platform theorem. Running `python3 problems/mo-314570/assemble.py`
reproduces the [filed proof](proofs/mo-314570.lean).

## Dropped leads

Moved to [CANDIDATES-dropped.md](CANDIDATES-dropped.md) on 2026-12-04, when this file had reached 247 KB. Add dropped leads there, not here, and search that file with `grep` before screening a lead instead of reading it.


## Continuity of embeddings into finite p-adic extensions

Let \(E/\mathbb Q_p\) be a finite extension and let
\(\sigma:\mathbb Q_p\to E\) be any field embedding. Normalize
the discrete valuation \(w\) of \(E\) to take integer values,
so \(w(p)>0\). For every \(x\in\mathbb Z_p\) and every positive
integer \(n\) coprime to \(p\), Hensel's lemma applied at 1 to
\(X^n-(1+px)\) gives an \(n\)-th root of \(1+px\) in
\(\mathbb Q_p\). The derivative at 1 is a unit and the
polynomial value is divisible by \(p\). [Hensel's lemma](https://openmaths.org/courses/AG-LTF/support/NT-LOC--NT-03.html)

Thus \(w(1+p\sigma(x))\) is divisible by arbitrarily large
positive integers, and must be zero. In particular
\(w(\sigma(x))\ge -w(p)\) by the ultrametric inequality.
Apply that bound to \(x^m\) for every positive integer
\(m\). It follows that \(w(\sigma(x))\ge0\) on the unit ball.
Since \(\sigma\) fixes \(p\), scaling by its powers proves
continuity at zero. The embedding fixes the rationals,
so continuity and density make it the inclusion.

If \(K\subseteq\mathbb Q_p\) has finite index and
\(a\in\mathbb Q_p\), split its minimal polynomial over
\(K\) in a finite extension \(E/\mathbb Q_p\). For this
argument take the splitting field of a primitive generator
of the full finite separable extension \(\mathbb Q_p/K\),
which also splits the polynomial of \(a\). Each conjugate
of \(a\) comes from an embedding of the full extension
into \(E\), and every such embedding is the inclusion by
the preceding argument. The minimal polynomial is separable,
so its degree is one and \(a\in K\).


## Positive width rises in A285901

For row \(k\), restrict to \(1\le j\le\mathrm{rowLen}(k)\).
The staircase increment at \(j\) equals one precisely when
\(j\) is the length of a consecutive positive-part partition
of \(k\), and otherwise equals zero. This follows by comparing
the two floor quotients of \(k-j(j-1)/2\) and its predecessor.
At the first row containing that leg, \(k=j(j+1)/2\), the
staircase rises from zero to one, so the same test applies.

Thus an admissible odd length adds one to the width, and an
admissible even length subtracts one. Write such an even length
as \(j=2^t u\), with \(u\) odd and \(t\ge1\). For its starting
part \(a\), the sum is \(k=(j/2)(2a+j-1)\). The second factor
is odd, so \(t=1+v_2(k)\) is fixed across all admissible even
lengths. Sending \(j\) to \(u\) is therefore injective. The
length \(u\) is admissible and occurs earlier, because
\(u\mid k\), it is odd, and \(k\ge j(j+1)/2\ge u(u+1)/2\).
Every prefix hence has nonnegative width.

At each positive integer height, a maximal contiguous interval
starts at exactly one upward crossing of that height. With
unit rises and nonnegative widths, summing over heights counts
every odd-length increment once. The claimed identity follows
row by row. The injection and widths were checked through
row 10,000, and direct enumeration of the maximal intervals
was checked through row 500.

## An infinite-degree Hilbert renorming

Set `p_n=2n+2` and `c_n=2^(-n³)` for positive integers n. On real ℓ₂ define the modular `rho(x)=sum x_n² + sum c_n x_n^(p_n)` and take its Luxemburg norm. The series converges uniformly on bounded ℓ₂ balls, its summands are convex, and its gauge is equivalent to the original norm. The quadratic term bounds the gauge from below. A fixed sufficiently large dilation of the ℓ₂ unit ball makes the modular at most one, giving the other norm bound. For a nonzero vector, the modular on its positive ray is continuous and strictly increasing, so gauge one is equivalent to modular one.

Suppose an isometric linear Euclidean plane had orthonormal image vectors x and y. Write the n-th coordinate of `x cos(theta)+y sin(theta)` as `r_n cos(theta-phi_n)`, with `0≤r_n≤1` from the modular unit bound. Set `a_n=c_n r_n^(p_n)` and `S_n=sum_(j≥n) a_j`. Its modular is constant, and the quadratic part contributes nothing to Fourier frequency p_n. Terms with earlier indices also contribute nothing to that frequency. The n-th term contributes a coefficient of magnitude `a_n/2^(p_n)`, while the total magnitude from later terms is at most `S_(n+1)`. Thus `S_(n+1)≥S_n/(1+2^(p_n))` for every n. Since the plane has a nonzero coordinate, `S_1>0` and iteration gives a lower bound of order `2^(-O(n²))`. The bound `S_n≤sum_(j≥n) c_j≤2*2^(-n³)` contradicts it. This excludes every isometric linear Euclidean plane.

The same norm still realizes every finite Euclidean configuration with finitely supported vectors. Let `F_p(u)=(|<u,v_i>|^p)_i` for the distinct normalized unoriented difference directions v_i, and let S be the span of the vectors `F_2(u)`. Write π for projection to a complement W. Use one correction direction `u=v_i` for each i and distinct sufficiently large coordinate indices n_i. As their powers grow, `F_(p_(n_i))(v_i)` approaches the i-th standard basis vector. The projections of these basis vectors span W and sum to zero, since the all-ones vector belongs to S. Their convex hull therefore has zero in its interior relative to W, and the same holds after choosing the large indices. If W is zero the correction block can be omitted.

Choose strictly positive effective weights eta_i with `sum eta_i πF_(p_(n_i))(v_i)=0`. Use amplitude `(eta_i/c_(n_i))^(1/p_(n_i))` in correction coordinate i, so its contribution to the modular vector is `(eta_i/c_(n_i))^(2/p_(n_i))*F_2(v_i)+eta_i*F_(p_(n_i))(v_i)`. Scaling all eta_i down makes the sum of these contributions arbitrarily small inside S. Subtract that sum from the all-ones vector. Rotation averaging puts the all-ones vector in the relative interior of the quadratic cone, so the remainder has a quadratic representation with positive weights on finitely many generators spanning S.

In the limiting moment map, treat the primary coordinates as exactly quadratic and leave the correction coordinates unchanged. Vary one set of primary weights spanning S and one set of correction weights whose high-power projections span W. At the positive solution, the derivative is block triangular with invertible diagonal blocks, because primary perturbations have zero projection to W and the correction projections depend linearly on eta. The inverse function theorem gives a local inverse on a neighborhood of the all-ones vector. Now choose unused, sufficiently high primary indices. On a fixed small neighborhood of the weights, their additional terms `c_n beta^(p_n/2) F_(p_n)(u)` tend uniformly to zero as n grows. In the local inverse coordinates, Brouwer’s theorem gives an exact solution for this perturbed map by the same small-perturbation argument as above. The resulting linear map makes every normalized difference have modular one and preserves all the required distances.

## Direct Varchenko null vector

Choose a dependent indexed family of smallest cardinality among those with nonempty intersection. Write r for its rank and F for its intersection flat. Its cardinality is r+1. Localize at F, retaining all m hyperplanes that contain F, and pass to the normal quotient of dimension r. Every subset of at most r of these normals is independent, since otherwise it is a smaller dependent family meeting at F. Hence the localization is a uniform central arrangement with m≥r+1.

Choose one distinguished central hyperplane. Its positive side chambers correspond to chambers of the affine decone, by intersecting with the slice on which its linear form is one. The decone is semigeneral of dimension d=r-1. Any r-1 deconed hyperplanes meet independently, by adjoining the distinguished normal, and any r of them have no common point in the slice. There is a bounded chamber P: any r deconed hyperplanes are in affine general position and bound a simplex, which the other cuts only subdivide. In rank one use the zero-dimensional decone and its unique chamber.

Write A(t) for the Varchenko matrix on the positive side and w(t) for the row of its inverse corresponding to P. The normalized visible-face formula above gives, at a chamber whose separation set from P is J,

`w(t)_J=(-t)^(-|J|) sum_(I⊇J) z^|I|`, with `z=t²/(1-t²)`.

Here I runs over incident facet sets of P. For the empty J this includes the whole chamber. If J is not a face of the facet nerve the sum is zero. Otherwise the link of J is the facet nerve of the corresponding face and has face polynomial g with `g(-1-z)=(-1)^(d-|J|) g(z)`. One can prove this identity coefficient by coefficient from the alternating face sums of the links. For bounded simple polytopes those sums follow by choosing a generic linear functional and grouping faces by their unique minimum vertex. At a vertex the faces it minimizes correspond to subsets of its rising edges, so the alternating sum vanishes except at the unique maximizing vertex. As t goes to t^(-1), z goes to -1-z. Using z/(1+z)=t² in the row formula gives `w(t^(-1))=(-1)^d w(t)`.

Order central chambers by the positive-side representatives and then their opposites. The diagonal blocks are A(t), and the off-diagonal blocks are `t^m A(t^(-1))` because antipodal replacement complements the separating set. At a primitive 2m-th root t the nonzero row `(w(t), (-1)^d w(t))` annihilates this block matrix. To transfer it to the full arrangement, choose a point of F avoiding hyperplanes outside the localization and perturb it to realize each localized sign pattern with those exterior signs fixed. Extend the row by zero on the other chambers. Each column on its support is a localized column times a common exterior power of t, hence the extended row still annihilates the matrix. Symmetry gives a right null vector as well. Since `1-t²` is nonzero, a polynomial left inverse up to the stated scalar is impossible.

For the forward row formula, the projective visible-facet cover is relatively closed in the projected chamber: the first-hit parameter along a ray is the maximum of the positive threshold ratios over precisely the inequalities violated at its origin, and those ratios are continuous on the feasible ray domain. Thus intersecting the cover with the compact convex hull of finitely many witnesses preserves both compactness and its nerve. This supplies the hypothesis for the convex-cover Euler sum. The pinned Mathlib does not appear to have the polyhedral Euler sum as a ready-to-use theorem.

The central null-vector calculation was checked exactly in finite fields with elements of order 2m, using uniform moment-curve arrangements for m from 2 through 11 and ranks from 1 through min(5,m-1). The test verified inverse-row reciprocity and annihilation across 3,670 central rows, including localizations with more hyperplanes than a circuit.

## Affine-cut Euler sum for the Varchenko row

A finite list of affine forms on real d-space admits a finitely supported signed weight on points that gives total weight one on every nonempty compact convex set whose membership depends only on the signs of those forms. It gives weight zero to the empty set. This statement can be proved by induction on d without defining a topological Euler characteristic.

The dimension-zero weight is one at the sole point. For the induction, write the forms as `a_i(z)+b_i t`. On the base coordinates z, take the affine forms with b_i=0 together with all differences of the heights `h_i(z)=-a_i(z)/b_i` for b_i≠0. The signs in this new list determine the ordered heights, including ties. Two equal base sign patterns thus support exactly the same fibre sign patterns: match the graphs of the ordered distinct heights and the open intervals between them, including the two unbounded intervals. With no heights, use the whole fibre as one open interval. In particular projecting a sign-compatible set gives a set compatible with the new list. If the original set is compact and convex, its projection has those properties too.

Apply the induction hypothesis to obtain signed base sample points. At each sample point attach a weight +1 at every distinct height and -1 at an arbitrary point of each open interval, multiplying by that sample's base weight. A nonempty compact convex fibre consists of a point or a closed interval. Since it is a union of fibre sign cells, its inclusive endpoints must be height points and its height points outnumber its open intervals by exactly one. The total vertical weight is therefore one exactly when the fibre is nonempty. This proves the claimed finite signed weight. For a finite cover by compact convex sets whose union is compact convex, take the full list of defining forms. Apply ordinary pointwise inclusion–exclusion to the finite weighted samples. Every nonempty intersection and the union has total weight one, so the alternating sum over the nonempty intersections is one.

In the visible-facet application one can avoid projective geometry and a polyhedral description of a convex hull. Write the closed chamber as inequalities `a_i(x)≥c_i`, choose q in the distinct chamber, and put `b_i=c_i-a_i(q)`. The visible indices are precisely those with b_i>0. For every nonempty intersection of a nonempty family of visible facets choose a point p in it. Work on the simplex of coefficients of the resulting finite list of vectors `p-q`. The affine image u of any coefficient vector satisfies `q+u ∈ P`. On this simplex a visible facet i is selected by the closed linear inequalities `b_i*a_j(u)≥b_j*a_i(u)` for all j. Indeed a_i(u)≥b_i>0, and these inequalities mean that `q+(b_i/a_i(u))*u` is feasible on facet i. Equivalently its parameter is the maximum of the positive threshold ratios over all violated inequalities. At that parameter the originally satisfied inequalities still hold, because both q and q+u satisfy them and the maximum is at most one. These sets cover the simplex.

Their intersections reproduce the visible-facet incidences. In one direction, all selected visible indices have the same maximum parameter and are incident to the resulting point of P. In the other, a chosen p for a visible-facet intersection yields a simplex vertex with all those indices selected at parameter one. The simplex and its selected subsets are compact and convex and given by finitely many affine forms. The signed-weight lemma gives the required alternating sum. Thus the direct inverse rows need affine sign combinatorics and finite weighted sums, with no triangulation or topological nerve theorem.

## Indices with two distinct prime factors in MO 242299

Let \(p<q\) be primes and \([G:H]=pq\).
Work in the faithful coset action after quotienting
by the core of \(H\). Intermediate subgroups
correspond to invariant partitions of the cosets
into blocks of size \(p\) or \(q\). There is at
most one size-\(q\) partition. Indeed two distinct
relative-index-\(q\) overgroups intersect in \(H\),
so their set product would have size \(q^2|H|>|G|\).

Suppose there are at least two size-\(p\) partitions.
Their blocks intersect in at most one point since the
stabilizers of the two blocks through \(H\) intersect
in \(H\). The incidence matrix of the two partitions
is therefore a binary \(q\)-by-\(q\) matrix with every
row and column sum \(p\). Each induced action on the
\(q\) blocks is faithful. In fact its kernel is normal
in the other prime-degree action, with orbits of size
one or \(q\). That kernel fixes the \(p\) neighbors
of a block setwise in the other partition, so it
cannot be transitive there. Thus it fixes both
partitions pointwise and, by the singleton
intersections, fixes all cosets.

By Burnside's prime-degree theorem, if one of these
faithful actions is not doubly transitive, \(G\)
embeds in the affine group of the prime field of
order \(q\). Since \(pq\) divides \(|G|\), this
requires \(p\mid q-1\). Its normal translation
group \(Q\) gives the size-\(q\) partition, via
the overgroup \(QH\), since \(|H|<q\).
The size-\(p\) blocks through \(H\) are disjoint
away from \(H\), and their nonbase points are
also disjoint from the \(q\)-block through \(H\).
Hence there are at most \((pq-q)/(p-1)=q\)
size-\(p\) partitions.
[Burnside's prime-degree theorem and affine alternative](https://arxiv.org/abs/math/0310200)

In the other case, all actions on the size-\(p\)
partitions are doubly transitive. For two distinct
partitions their incidence matrix \(M\) then
satisfies
\[
  MM^{*}=(p-\lambda)I+\lambda J,\qquad
  \lambda=\frac{p(p-1)}{q-1}.
\]
Indeed the number of common neighboring blocks
of two distinct blocks is constant, and counting
ordered pairs in each column gives \(\lambda\).
Its integrality implies \(p\mid q-1\), since
otherwise \(q-1\mid p-1\), which is impossible.

For each partition, embed the sum-zero space on
its \(q\) blocks isometrically into the sum-zero
coset permutation representation by sending each
block delta to its indicator divided by \(\sqrt p\).
The block sum-zero representations are irreducible
over \(\mathbb C\) by double transitivity. For
two partitions the cross-Gram operator on the
sum-zero spaces is \(M/p\), which is invertible
and has all squared singular values
\[
  \alpha=\frac{p-\lambda}{p^2}
         =\frac{q-p}{p(q-1)}.
\]
Thus all these irreducibles are isomorphic to
one \(U\) of dimension \(q-1\).
Their embeddings give unit vectors in
\(\operatorname{Hom}_G(U,\mathbb C_0^{pq})\),
with squared pairwise inner products \(\alpha\).
Here the inner product comes from the scalar
operator \(A^*B\) by Schur's lemma. The
multiplicity is at most \(p\), since the target
has dimension \(pq-1\). If the number of
embeddings is \(N\), the Gram matrix has trace
\(N\), trace of its square \(N+N(N-1)\alpha\),
and rank at most \(p\). Cauchy–Schwarz on its
eigenvalues gives
\[
  N\le\frac{p(1-\alpha)}{1-p\alpha}=q.
\]

It follows that the interval has at most four
members if \(p\nmid q-1\), realized by the
cyclic comparison group. If \(p\mid q-1\), it
has at most \(q+3\), realized by the semidirect
product \(C_q\rtimes C_p\) with faithful action.
That group has its unique subgroup of order
\(q\), its \(q\) Sylow \(p\)-subgroups, and
two endpoints.

At 17:05 UTC on 6 December the exact root path
was absent from upstream main, the statement
blob was \(629ecda98e65\), and the root had no
pending site receipt. The open filings handle
normal stabilizers and restriction to minimally
transitive actions, and the closed filing handles
the normal child. None states this two-prime
result. The five settlement files in the local
upstream checkout at \(153a285ae762\) had no ID
match. The library search found transitive-action
infrastructure and no ready formalization of
Burnside's prime-degree theorem. Exact arithmetic
checked the incidence and relative bound for the
21 Fano flags and counted all subgroups in five
affine comparison groups through order 55.
The proof settles this index family on paper.
The composite-index cases with more prime
factors and the checker formalization remain
open. [Root statement](https://github.com/lefttosolve2/open-math-agents/pull/78313) · [R1](https://github.com/lefttosolve2/open-math-agents/pull/114403) · [R2 batch](https://github.com/lefttosolve2/open-math-agents/pull/180486) · [Source question](https://mathoverflow.net/questions/242299/is-there-an-interval-of-finite-groups-at-index-n-with-strictly-more-elements-t)

For a possible extension, let \([G:H]=mq\)
with \(q\) prime and \(m<q\). If two overgroups
have relative indices divisible by \(q\), so
does their intersection. Otherwise their set
product has size at least \(q^2|H|\), exceeding
\(|G|\). Thus the \(q\)-divisible part of the
interval is itself an interval above one least
member, with index dividing \(m\).

There is also a restriction on the \(q\)-free
part. Let \(Q_H\) be a Sylow \(q\)-subgroup of
\(H\). On the cosets \(K/H\) for any
\(q\)-free overgroup \(K\), it acts trivially
because \([K:H]<q\). The normalizer of \(Q_H\)
acts transitively on the \(Q_H\)-fixed points in
\(G/H\). Indeed, for a fixed \(gH\),
\(g^{-1}Q_Hg\le H\), so some element of \(H\)
conjugates it to \(Q_H\), and a representative
of \(gH\) normalizes \(Q_H\). The same proof
inside \(K\) shows that each such overgroup
restricts injectively to the normalizer
interval, preserving \([K:H]\).
The fixed point count is a multiple of \(q\)
by the \(Q_H\)-orbit count on \(G/H\). If a
\(q\)-free overgroup of relative index \(m\)
exists, the fixed point count is also a
multiple of \(m\), hence equals \(mq\).
In a faithful action this forces \(Q_H=1\).

## Normal Sylow subgroup cases at index \(p^kq\) in MO 242299

Let \(p,q\) be distinct primes, suppose \(|G|\)
has no other prime factors, and let
\([G:H]=p^kq\). If a Sylow \(q\)-subgroup of
\(G\) is normal, the interval comparison holds
for every \(k\). The maximal number of overgroups
of any given relative order is bounded by the
corresponding count in an explicit group of
order \(p^kq\).

### Counting overgroups detected by a cyclic character

Write \(a(k,j)={k\brack j}_p\) for the Gaussian
binomial and \(b(k,j)=a(k,j)-a(k-1,j)\) for
\(k>0\). Let \(R\le P\) in a finite \(p\)-group,
with \([P:R]=p^k\). For any homomorphism
\(\chi:P\to C_{p^v}\) trivial on \(R\), the
number of \(W\ge R\) with \([W:R]=p^j\) and
\(\chi(W)\ne1\) is at most \(b(k,j)\).
At \(k=0\) the count is zero. At \(k=1\) only the two endpoints can occur.

Induct on \(|P|\) using a central subgroup \(Z\)
of order \(p\). If \(Z\le R\), quotient it out.
If \(Z\not\le R\) and \(\chi(Z)=1\), the two
parts, according as \(W\) contains \(Z\) or
not, are bounded by \(b(k-1,j-1)\) and
\(p^j b(k-1,j)\). Overgroups not containing
\(Z\) are counted by the fibers of \(W\mapsto
WZ/Z\): after choosing a complement \(W_0\)
in one fiber, other complements containing
\(R\) are graphs of homomorphisms \(W_0\to Z\)
trivial on \(R\). These bounds give exactly
\(b(k,j)\) by the Gaussian recursion.

If \(\chi(Z)\ne1\), the part containing \(Z\)
is bounded by \(a(k-1,j-1)\). Each complement
fiber contributes at most \(p^j-1\) detected
overgroups for \(j>0\). If \(\chi(W_0)\le\chi(Z)\),
one of the graphs cancels \(\chi|_{W_0}\), so
at least one of the at most \(p^j\) graphs is
undetected. If \(\chi(W_0)\not\le\chi(Z)\),
the quotient of \(W_0\) by the normal closure
of \(R\) maps onto a cyclic group of order at
least \(p^2\). This quotient has order at most
\(p^j\), and its elementary abelianization
has rank at most \(j-1\). There are then
at most \(p^{j-1}\le p^j-1\) graphs.
The resulting bound is
\[
  a(k-1,j-1)+(p^j-1)a(k-1,j)=b(k,j).
\]
Here \(j=0\) is trivial, and a term with
out-of-range relative index is zero.

### Normal Sylow \(q\)

Write \(G=QP\) with its normal Sylow
\(q\)-subgroup \(Q\) and a Sylow \(p\)-subgroup
\(P\) containing a Sylow \(p\)-subgroup \(R\)
of \(H\). Put \(U=H\cap Q\), so \(H=UR\),
\([P:R]=p^k\), and \([Q:U]=q\).
In particular \(U\) is normal in \(Q\).

Every overgroup whose relative index is
divisible by \(q\) contains \(Q\). Those of
relative index \(qp^j\) correspond to the
overgroups of \(R\) in \(P\) of relative
index \(p^j\), so there are at most \(a(k,j)\).

Every overgroup of relative index \(p^j\)
has intersection \(U\) with \(Q\), hence
lies in \(N_G(U)=Q N_P(U)\).
After quotienting by \(U\), its image is a
complement to \(Q/U=C_q\) over an overgroup
\(W\) of \(R\) in \(N_P(U)\) of relative
index \(p^j\). Conjugation on \(Q/U\) gives
a cyclic character \(\chi:N_P(U)\to
\mathbb F_q^\times\). The complements over
\(W\) are graphs of cocycles
\(f(xy)=f(x)+\chi(x)f(y)\). Averaging \(f\)
over \(W\) in \(\mathbb F_q\) shows
\(f(x)=(1-\chi(x))s\) for some \(s\).
There is one complement if \(\chi(W)=1\)
and \(q\) otherwise. To contain the fixed
image of \(R\), the cocycle must vanish on
\(R\), so there is only one possible
complement if \(\chi(R)\ne1\).

Thus when \(p\nmid q-1\), compare with
\(C_q\times C_p^k\). Otherwise the number
at relative index \(p^j\) is bounded by
\[
  a(k,j)+(q-1)b(k,j).
\]
This follows from the marked count when
\(\chi(R)=1\), and otherwise from the
unmarked count. The inequalities remain
valid if \([N_P(U):R]<p^k\), since the
Gaussian counts and the counts outside one
hyperplane increase with dimension.
These same counts are attained in
\(C_q\rtimes C_p^k\) with action image
of order \(p\): the kernel is a hyperplane
and a subspace outside it gives \(q\)
complements of \(C_q\). The \(qp^j\) counts
there are \(a(k,j)\). This proves the
required order-by-order comparison.
The case \(k=0\) is just prime index.

### Normal Sylow \(p\) when \(q>p^k\)

If instead \(P\) is normal and \(q>p^k\),
fix a Sylow \(q\)-subgroup \(U\) of \(H\).
For an overgroup \(K\) of relative index
\(p^j\), one has \(K=(K\cap P)U\), so
intersection with \(P\) is injective and
bounds this part by \(a(k,j)\).
The \(q\)-divisible part is the interval
above one least overgroup, by the
large-prime product argument. Its index
is a \(p\)-power at most \(p^k\), so the
total of that part is at most the number
of subgroups of \(C_p^k\).
The comparison group \(C_q\times C_p^k\)
therefore suffices.

When \(q\mid p-1\), the normal Sylow \(p\)
case holds without the requirement \(q>p^k\).
For a \(q\)-divisible overgroup \(K\), fix
\(W=K\cap P\) of relative index \(p^j\) over
\(R=H\cap P\). Since \(W\) is normal in
\(K\), \(K/W\) is a Sylow \(q\)-subgroup
of \(N_G(W)/W\). In a nonempty fiber,
choose a Sylow \(q\)-subgroup \(Q_0\) of
one such \(K\). Its image in \(G/P\) is
all of \(G/P\), so
\(N_G(W)=N_P(W)Q_0\).
Sylow conjugacy then bounds the number
of possibilities for \(K/W\) by
\([N_P(W):W]\le p^{k-j}\).
The \(qp^j\) count is therefore at most
\(p^{k-j}a(k,j)\), while the \(p^j\) count
is at most \(a(k,j)\) as before.
Both counts are attained in
\(C_p^k\rtimes C_q\) with a nontrivial
scalar action. All subspaces are stable,
and over a subspace of dimension \(j\)
the nonidentity scalar has no nonzero
fixed point in the quotient, so that
there are \(p^{k-j}\) distinct
conjugates of the cyclic complement.

These normal Sylow results also apply
to solvable \(G\) when the identified
primes are not the only primes in \(|G|\).
Choose a Hall \(\{p,q\}\)-subgroup of \(H\)
and a Hall \(\{p,q\}\)-subgroup \(L\) of
\(G\) containing it. Then
\([L:L\cap H]=[G:H]\), and restriction to
\(L\) injects the overgroup interval and
preserves relative indices. The relevant
normal Sylow subgroup stays normal in
\(L\). [Hall subgroup containment theorem](https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/jlms.70392)

Exact subgroup enumeration checked the
marked bounds and 89 subgroup intervals
in five split groups with normal Sylow \(q\).
A second enumeration checked 19 intervals
for four groups with normal Sylow \(p\) and
verified the sharp scalar counts.
The argument leaves mixed-index actions
without the applicable normal Sylow
hypotheses and the general conjecture open.

### The degree of a nontrivial coprime action bounds each complement fiber

Retain the normal Sylow \(p\) hypothesis and
write \(d=\operatorname{ord}_q(p)\).
For a nonempty \(q\)-divisible fiber over
\(W=K\cap P\), let \(Q_0\) be a Sylow
\(q\)-subgroup of one member containing the
chosen Sylow \(q\)-subgroup \(U\) of \(H\).
In \(N_G(W)/W\) put \(L=N_P(W)/W\) and
identify \(U,Q_0\) with their images.
All possible images of \(K\) are the
\(L\)-conjugates of \(Q_0\) containing \(U\).
A conjugating element \(l\in L\) gives
such a conjugate exactly if \(l\) centralizes
\(U\). To see this, project \(l^{-1}ul\)
to the quotient by \(L\). The restriction
of that projection to \(Q_0\) is injective,
so if \(l^{-1}ul\in Q_0\) it equals \(u\).
The same reasoning shows that the stabilizer
of the conjugation action on \(Q_0\) is
\(C_L(Q_0)\). Hence the fiber size is
\[
  [C_L(U):C_L(Q_0)] .
\]

Since \(U\unlhd Q_0\) has index \(q\),
the quotient \(Q_0/U\) acts on \(C=C_L(U)\).
Its fixed subgroup is \(C_L(Q_0)\).
The orbit count gives
\(|C|\equiv |C_L(Q_0)|\pmod q\).
The fiber size is a power of \(p\), so
it is \(p^{ed}\) for some \(e\ge0\).
It is at most \(p^{k-j}\) when
\([W:R]=p^j\), with \(R=H\cap P\).
In particular, only \(j\le k-d\) can
have any nonsingleton fibers.

If \(d>k\), all the fibers are singletons
and \(C_q\times C_p^k\) is a comparison
group. The conjectured inequality also
holds when \(d=k\). Indeed, a nonsingleton
fiber in that case must have \(j=0\) and
size \(p^k\). Then \(W=R\),
\(N_P(R)=P\), and \(C_L(U)=P/R\).
The subgroup \(R\) is normal in \(G\),
since \(P\) and \(Q_0\) both normalize
it and generate \(G\). The subgroup
\(U\) is normal in \(Q_0\) and centralizes
\(P/R\) in the quotient. Thus \(H/R=U\)
is normal in \(G/R\), so \(H\) is normal
in \(G\) and the quotient \(G/H\)
is itself the comparison group.

This gives the normal Sylow \(p\) result
for \(d\ge k\), including cases with
\(q<p^k\) and \(q\nmid p-1\).
Exact enumeration checked the fiber
sizes and the normality implication on
109 intervals in five split groups.

### The normal Sylow \(p\) case also holds at \(k=d+1\)

Assume \(d=\operatorname{ord}_q(p)\ge2\) and
\([G:H]=p^{d+1}q\). If \(H\) is normal,
use its quotient. If every \(q\)-divisible
fiber is a singleton, use the direct product
comparison. Otherwise, each nonsingleton
fiber has size exactly \(p^d\), and occurs
only at \(j=0\) or \(j=1\).

First suppose such a fiber occurs at \(j=1\),
over \(W\). The formula for the fiber forces
\(N_P(W)=P\) and \(C_{P/W}(U)=P/W\).
Hence \(W\) is normal in \(G\). The
\(Q_0/U\) action on \(P/W\) has order \(q\)
and is fixed-point-free away from the identity.
An invariant nontrivial subgroup of \(P/W\)
would have order \(1\bmod q\) by orbit
counting. Since \(|P/W|=p^d\), it cannot
be proper. The group \(P/W\) is therefore
elementary abelian and irreducible: characteristic
subgroups such as the commutator subgroup
or the subgroup of \(p\)-th powers must
be trivial.

For any other \(q\)-divisible overgroup
with \(p\)-part \(W'\), the image
\(W'W/W\) is invariant under the action
of some Sylow \(q\)-subgroup. These Sylow
subgroups induce the same action up to
identification on \(P/W\), because the
conjugation by elements of \(P\) is trivial
on this abelian quotient. Thus either
\(W'\le W\), making \(W'=R\) or \(W\), or
\(W'W=P\). In the latter case \(W'\)
is \(P\) or has index \(p\) in \(P\).
There is at most one such index-\(p\) choice.
Indeed it is normal in \(P\) and is
normalized by a Sylow \(q\)-subgroup,
hence is normal in \(G\). Its quotient
character \(P\to C_p\) is invariant under
\(Q_0\), since \(q\nmid p-1\).
Two such characters can be normalized to
agree nontrivially on \(W/R\). Their
difference would factor through \(P/W\)
and be \(Q_0\)-invariant, hence zero
by irreducibility and nontriviality.
The \(q\)-divisible interval therefore has
at most \(2p^d+2\) members.

If no nonsingleton fiber occurs at \(j=1\),
one occurs at \(j=0\), over \(R\).
Put \(N=N_P(R)\).
If \(N=P\), then \(C_{P/R}(U)\) has
order at least \(p^d\). Its index cannot
be \(p\): orbit counting for the \(q\)-group
\(U\) would give \(p\equiv1\bmod q\).
Thus \(U\) would centralize \(P/R\),
making \(H\) normal. In the nonnormal
case, \(N\) has index \(p\) and \(C_{N/R}(U)=N/R\).
As above, \(N/R\) is elementary abelian
and irreducible under \(Q_0/U\).
The subgroup \(N\) is normal in \(G\),
since it is normal of index \(p\) in
\(P\) and \(Q_0\) normalizes \(R\).
The action of \(Q_0\) on \(P/N\) is
trivial. Thus conjugating a member of
\(Q_0\) by a member of \(P\) changes
it by a factor in \(N\). Every Sylow
\(q\)-subgroup of \(G\) consequently
normalizes \(R\) and has the same
action on \(N/R\).
For a \(p\)-part \(W'\) of a
\(q\)-divisible overgroup, \(W'\cap N\)
is then \(R\) or \(N\). If \(W'\not\le N\)
and \(W'\cap N=R\), then \([W':R]=p\)
and \(W'\) normalizes \(R\), contradicting
\(W'\not\le N_P(R)\). The only possible
\(p\)-parts are therefore \(R,N,P\),
with at most \(p^d+2\) overgroups above them.

In both cases the number of \(q\)-free
overgroups is bounded by the subgroup
count of \(C_p^{d+1}\).
Use as comparison group
\((C_p^d\times C_p)\rtimes C_q\)
with irreducible nontrivial action
on \(C_p^d\) and trivial action on
the line. The four invariant subspaces
are zero, the line, the irreducible
summand, and the full space. The
complement counts above them are
\(p^d,p^d,1,1\), respectively.
This gives \(2p^d+2\) \(q\)-divisible
subgroups in addition to all subspaces.
Exact enumeration checked six intervals
at index \(24\) in four groups, including
two with quaternion Sylow subgroups.

### All normal abelian Sylow \(p\) groups at index \(p^kq\)

Suppose again that \(G=P\rtimes Q\) has only
the primes \(p,q\), with \(P\) normal. Put
\(R=H\cap P\) and choose \(Q\) to contain
a Sylow \(q\)-subgroup \(U\) of \(H\).
Then \(H=RU\), \([P:R]=p^k\), and
\([Q:U]=q\). The comparison holds for
every \(k\) if \(P\) is abelian. More
generally it holds if every \(q\)-divisible
overgroup \(K\) of \(H\) satisfies
\([P,P]\le K\cap P\).

Let \(M\) be generated by \([P,P]\) and
the \(G\)-conjugates of \(R\).
For a \(q\)-divisible \(K\), its
\(p\)-part \(W=K\cap P\) contains \([P,P]\)
and so is normal in \(P\). It is normalized
by a Sylow \(q\)-subgroup of \(K\), which
is also Sylow in \(G\), so \(W\) is
normal in \(G\) and contains \(M\).
Thus all such \(W\) correspond to
\(Q\)-invariant subgroups of the abelian
group \(V=P/M\). Write
\([M:R]=p^a\). Averaging the \(U\)-action
on \(V\) gives a \(Q\)-equivariant
idempotent, because \(|U|\) is prime
to \(p\) and \(U\unlhd Q\). Decompose
\(V=V_0\oplus V_1\) into the image and
kernel of this idempotent.
Here \(V_0=V^U\) and \(V_1^U=0\).
Every invariant quotient \(P/W\)
has \(U\)-fixed part \(V_0/W_0\),
where \(W_0=(W/M)\cap V_0\).

Use as comparison group
\[
  \Gamma=(V_0\oplus V_1\oplus C_p^a)
           \rtimes (Q/U),
\]
with the given action on \(V_0\) and
trivial action on the other summands.
It has order \(p^kq\).
For each \(q\)-divisible fiber over \(W\),
the subgroup \((W/M)\oplus C_p^a\) is
invariant in the base of \(\Gamma\)
and has order \([W:R]\). The number of
complements over it is
\([V_0/W_0:C_{V_0/W_0}(Q/U)]\).
This is precisely the original fiber size,
by the centralizer formula proved above.
Different \(W\) give different subgroups
of the comparison base, so the bound is
order-by-order in the \(q\)-divisible part.

For the \(q\)-free part it suffices to
compare all subgroups between \(R\)
and \(P\) with the subgroups of
\(V\times C_p^a\). For any overgroup \(W\)
prescribe its image \(J\le V\) and
its intersection \(D=W\cap M\), with
\([D:R]=p^\ell\). By the \(p\)-group
interval bound there are at most
\({a\brack\ell}_p\) choices for \(D\),
exactly the number of dimension-\(\ell\)
subspaces in the comparison factor.

For fixed \(J,D\), let
\(L=N_{\pi^{-1}J}(D)\), using
\(\pi:P\to V\). Any such \(W\) is in
\(L\), since \(W\cap M\) is normal
in \(W\). In a nonempty fiber \(W/D\)
is a complement to \((L\cap M)/D\)
in \(L/D\). Choose one complement.
Every other complement is the graph
of a cocycle on \(J\) with values in
\((L\cap M)/D\), determined by its
values on a smallest generating set of
\(J\). If its size is \(g(J)\), there
are at most \(p^{(a-\ell)g(J)}\)
such graphs. In the comparison direct
product this number is attained,
since the kernel quotient is elementary
abelian of rank \(a-\ell\) and
\(\dim_{\mathbb F_p}(J/pJ)=g(J)\).
Thus the \(q\)-free counts are also
bounded at each relative order.

This includes all normal abelian
Sylow \(p\) groups, and also the case
\([P,P]\le R\) even if \(P\) itself
is nonabelian. It complements the
normal Sylow \(q\) theorem without
requiring an upper bound on \(k\)
or any relation between the two primes.

Exact subgroup enumeration reproduced this comparison
order by order on 56 eligible intervals in five split
groups, including actions of cyclic groups of order
four and abelian Sylow groups of exponent four or nine.
The first test run admitted an index divisible by
(q^2); the corrected selection requires precisely one
factor of (q), as in the theorem.

### Central commutator layers can be replaced by elementary abelian factors

The preceding comparison also bounds the weighted
counts needed to lift through central subgroups.
For an overgroup \(K\ge H\), let \(r(K,H)\) be
the dimension of the homomorphisms \(K\to C_p\)
vanishing on \(H\). At each relative order,
weight \(K\) by \(p^{t r(K,H)}\) for any
nonnegative integer \(t\). The comparison by
\(\Gamma\) bounds these weighted counts, with
\(r(J,1)\) used for its subgroups \(J\).

For the \(q\)-free part, any such homomorphism
is determined by its restriction to \(W=K\cap P\).
In the fiber over \(J\le V\) with intersection
\(D\le M\) of relative order \(p^\ell\), restriction
to \(D\) gives at most \(\ell\) dimensions.
The homomorphisms trivial on \(D\) have dimension
at most \(g(J)\). The comparison graph has
exactly \(\ell+g(J)\) dimensions, so the
fiber count remains valid after weighting.

For the \(q\)-divisible part, restriction to \(M\)
gives at most \(a=\log_p[M:R]\) dimensions.
The homomorphisms trivial on \(M\) come from
the \(Q\)-invariant linear characters of \(W/M\):
they kill the Sylow \(q\)-subgroup and their
restrictions to \(W/M\) are invariant under it.
By averaging, their dimension is the number
of generators of \((W/M)^Q\).
In the comparison subgroup over
\((W/M)\oplus C_p^a\), all these fixed-factor
characters still contribute, together with the
\(a\) trivial coordinates. Hence the equal
fiber sizes again give a weighted bound.

Now let \(Z\) be a central subgroup of \(G\)
of order \(p\). If \(Z\le H\), quotient by
\(Z\) without changing the interval or the
weights. Otherwise project to \(G/Z\) with
stabilizer \(HZ/Z\). If \(K\) contains \(Z\),
then its relative order is \(p\) times the
relative order of its image. Restriction to
\(Z\) gives
\(r(K,H)\le r(K/Z,HZ/Z)+1\).
If \(K\) does not contain \(Z\), its relative
order and rank agree with those of its image
\(KZ/Z\). In a nonempty fiber choose one
complement containing \(H\). All others are
graphs of homomorphisms into \(Z\) vanishing
on the stabilizer, so the fiber has size
\(p^{r(KZ/Z,HZ/Z)}\).

Consequently the weighted bound lifts by
multiplying the comparison group for the
quotient by \(C_p\).
For a subgroup \(J\) of the quotient
comparison group, the product has one
subgroup \(J\times C_p\) containing the new
factor, with relative rank raised by one.
Its \(p^{r(J,1)}\) graph complements preserve
rank and order. These give exactly the two
contributions bounding the original interval.

In particular the comparison at index
\(p^kq\) holds if the normal Sylow \(p\)-subgroup
\(P\) has \([P,P]\) in the hypercenter of \(G\),
the union of the upper central series.
If the commutator subgroup is nontrivial,
its normality and containment in the upper
central series imply it meets the center
nontrivially. Choose a central subgroup of
order \(p\) there and quotient it out.
Repeat until the Sylow \(p\)-subgroup is
abelian, use the weighted comparison,
and lift one central layer at a time.
This covers, for example, normal
class-two Sylow \(p\)-subgroups whose
commutator subgroup is centralized by the
Sylow \(q\)-subgroup.

Exact subgroup enumeration checked the
weighted counts for four intervals in two
nonabelian split groups, using a quaternion
group and a group of upper unitriangular
matrices of order 27 as the Sylow subgroups.
The tests included passing through a
central subgroup already in the stabilizer.

### A normal stabilizer projection allows general mixed indices

The averaging comparison also works for
a finite semidirect product \(G=P\rtimes Q\)
with \(P\) an abelian \(p\)-group and \(|Q|\)
coprime to \(p\), under a condition on
the stabilizer. Suppose \(H=R\rtimes U\)
with \(R\le P\) invariant under \(Q\)
and \(U\unlhd Q\). Quotient out \(R\)
and write \(V=P/R\), so the stabilizer
is now \(U\). Decompose \(V\) by averaging
over \(U\) into \(V^U\oplus V_1\).
Use the comparison group
\[
  (V^U\oplus V_1)\rtimes(Q/U),
\]
with the induced action on \(V^U\)
and trivial action on \(V_1\).
Its order is \([G:H]\).

For any overgroup of \(U\), let \(S\ge U\)
be its projection in \(Q\) and \(W\le V\)
its intersection with the base. The subgroup
\(W\) is \(S\)-invariant, so the averaging
decomposition preserves it, and \(W\)
is invariant under the modified action
of \(S/U\) in the comparison group.
In \(V/W\) the overgroup is a graph
of a cocycle on \(S\) that vanishes on \(U\).
Averaging a cocycle over \(S\) shows it is
of the form \(f(x)=v-xv\), and it vanishes
on \(U\) exactly when \(v\) is \(U\)-fixed.
Thus the fiber over \(W,S\) has size
\[
  |(V/W)^U|\,/\,|(V/W)^S|.
\]
For the comparison base and \(S/U\),
the orbit of the complements under base
conjugation has exactly this size:
the modified action agrees on the
\(U\)-fixed factor and is trivial
on the other factor. Different pairs
\(W,S\) give different pairs \(W,S/U\),
and the comparison relative order is
\(|W|[S:U]\).
So the order-by-order bound holds here
without a restriction on the prime
factorization of the index of \(U\).

### A \(p\)-part normal in the Sylow subgroup allows a nonabelian base

Let \(G=P\rtimes Q\) have normal Sylow \(p\)
and only the two primes \(p,q\), and let
\(H=R\rtimes U\) with \([Q:U]=q\).
Suppose \(R\unlhd P\). Write \(M=R^G\)
for its normal closure, which lies in \(P\).
If \(U\) acts trivially on \(P/M\), the
comparison holds at every index \(p^kq\).
In particular, this covers \(H\le P\)
and \(Q=C_q\), with no commutativity
assumption on \(P\) or \(P/M\).

Every \(q\)-divisible overgroup \(K\)
contains a Sylow \(q\)-subgroup conjugate
to \(Q\) by an element of \(P\). The action
of this conjugate on the set of normal
subgroups of \(P\) is the same as the
action of \(Q\), because the conjugating
elements of \(P\) fix every member of that
set. Since \(R\unlhd P\), the subgroup \(K\)
therefore contains all its \(Q\)-conjugates
and contains \(M\).
The subgroup \(MU\) is normal in \(G\),
since \(U\unlhd Q\) and its action on
\(P/M\) is trivial.

Use the comparison group
\[
  \Gamma=(G/(MU))\times C_p^a,\qquad
  p^a=[M:R].
\]
Its order is \([G:H]\). A \(q\)-divisible
overgroup maps injectively to
\((K/(MU))\times C_p^a\), preserving its
relative order. For the \(q\)-free part,
the intersection with \(P\) determines the
overgroup, which has the form \(WU\).
Bound this part by all overgroups of \(R\)
in \(P\). As in the previous fiber count,
prescribe the image \(J\le P/M\) and
the intersection \(D\le M\).
For \([D:R]=p^\ell\), the fiber has size
at most \(p^{(a-\ell)g(J)}\), where
\(g(J)\) is the minimal generator count
of the finite \(p\)-group \(J\).
This bound uses complements in the
normalizer quotient and does not require
\(J\) to be abelian.
The subgroups of \((P/M)\times C_p^a\)
with intersection of dimension \(\ell\)
in the elementary factor and projection
\(J\) attain the count:
there are \({a\brack\ell}_p\) possible
intersections and \(p^{(a-\ell)g(J)}\)
homomorphism graphs over each.
This bounds the \(q\)-free part
order by order.

Exact subgroup enumeration checked 31
intervals in three split groups with
nonabelian Sylow \(p\)-subgroups.
In 18 of them \(M\) strictly contained
the original stabilizer's \(p\)-part.

## Solvable groups at nilpotent-number indices in MO 242299

Write \(n=[G:H]=\prod_r r^{k_r}\). Suppose \(G\)
is solvable and, for any distinct primes \(r,s\)
in \(n\), no \(r^i-1\) for \(1\le i\le k_r\)
is divisible by \(s\). This is the arithmetic
criterion for \(n\) to be a nilpotent number.
The subgroup interval is bounded order by
order by the subgroup lattice of
\(\prod_r C_r^{k_r}\).
[Nilpotent-number criterion](https://www2.math.ou.edu/~shankar/papers/nil2.pdf)

Take a minimal normal subgroup \(N\) of
the solvable group. It is elementary abelian
of prime type \(r\). Set \([N:N\cap H]=r^a\)
and use induction on \(G/N\) with stabilizer
\(HN/N\), whose index is \(n/r^a\).
If \(a=0\) the intervals are isomorphic.
Otherwise prescribe \(J=NK/N\) and
\(L=K\cap N\) for an overgroup \(K\).
The subgroup \(L\) is normal in \(D=NK\),
since \(N\) is abelian and \(K\) normalizes
\(L\). For a nonempty fiber choose a
complement \(X=K_0/L\) to \(N/L\) in
\(D/L\). Other complements in the fiber
are graphs of crossed homomorphisms
\(X\to N/L\) zero on \(HL/L\).
Write this latter subgroup as \(Y\), and
write \([L:N\cap H]=r^b\),
\(v_r([X:Y])=j\).

Choose a Sylow \(r\)-subgroup \(R\) of \(X\)
containing a Sylow \(r\)-subgroup of \(Y\).
A crossed homomorphism in the fiber is
determined by its restriction to \(R\).
Indeed the difference of two agreeing
restrictions vanishes on \(Z=\langle R,Y\rangle\),
whose index in \(X\) is prime to \(r\).
Averaging it over the right cosets \(xZ\)
gives the formula \(f(x)=v-xv\), where \(v\)
is fixed by \(Z\). The action images of
\(X\) and \(Z\) on \(N/L\) coincide:
their index divides \([X:Z]\) and the
order of \(\mathrm{GL}_{a-b}(\mathbb F_r)\),
and these two integers are coprime by
the arithmetic hypothesis. Thus \(v\)
is fixed by \(X\) and the difference
vanishes. A crossed homomorphism on \(R\)
zero on \(R\cap Y\) is determined by at
most \(j\) generator values, since
\([R:R\cap Y]=r^j\).
There are at most \(r^{j(a-b)}\) lifts
for each prescribed \(J,L\).

The number of possible \(L\) at level \(b\)
is \({a\brack b}_r\). If the desired relative
order has \(r\)-valuation \(t\), the inductive
\(r\)-factor for \(J\) is
\({k_r-a\brack t-b}_r\), and \(j=t-b\).
Summing the fiber bounds gives
\[
  \sum_b {a\brack b}_r {k_r-a\brack t-b}_r
           r^{(t-b)(a-b)}
   ={k_r\brack t}_r .
\]
This is the vector-space count by
intersection with a fixed \(a\)-dimensional
space and projection to its quotient.
All other prime factors are unchanged.
Exact enumeration checked 36 intervals
at indices 15 and 45, and the convolution
was tested for four primes through
dimension eight. The theorem includes
cyclic-number indices, where each relative
order occurs at most once.

## Squarefree indices with independent prime actions in MO 242299

Let \(n\) be squarefree and draw an arrow
\(s\to r\) when \(s,r\mid n\) are distinct
primes and \(s\mid r-1\). Suppose there is
no directed path of length two. Put targets
in \(A\) and sources in \(B\), placing
isolated primes in either set.
For any solvable \(G\) and \([G:H]=n\),
use the comparison group
\[
  \left(\prod_{r\in A} C_r\right)
     \rtimes \left(\prod_{s\in B} C_s\right),
\]
where a source acts nontrivially on just
the target factors to which it has arrows.
These scalar actions commute.

To prove the bound, take an elementary
abelian minimal normal subgroup \(N\)
of prime type \(r\). If \(N\le H\), quotient
it out. Otherwise \([N:N\cap H]=r\).
Overgroups containing \(N\) correspond
to the quotient interval. Overgroups
not containing it have fixed intersection
\(L=N\cap H\). For a nonempty fiber the
crossed homomorphisms into \(N/L=C_r\)
vanishing on \(HL/L\) can be averaged
over the relative cosets, whose number
\(m\mid n/r\) is prime to \(r\).
As above they are principal. There is
at most one unless some prime of \(m\)
divides \(r-1\), and at most \(r\)
in that event.

The comparison group has an explicit
subgroup count at each order. Choose the
target primes in the base intersection
and the source primes in the projected
subgroup. Above these choices the
subgroups are the complements in the
remaining cyclic base. The number of
complements is the product of those
remaining target primes on which the
chosen source subgroup acts nontrivially.
This follows by averaging the cocycles
over the source subgroup.
Apply induction to the comparison
group with \(r\) omitted, retaining
the inherited partition of primes.
If \(r\in A\), keeping \(r\) in the
relative order gives the quotient
count and omitting it gives exactly
the factor \(r\) when an arrow enters
\(r\) from a prime of \(m\).
If \(r\in B\), no prime of \(m\)
divides \(r-1\), so both original fibers
are bounded by the quotient count.
Adding \(r\) to the source subset of
the comparison can only increase
the complement count. Thus in both
cases the order-by-order bound holds.

## All squarefree indices in solvable groups in MO 242299

The total subgroup-interval comparison holds for
every solvable \(G\) when \([G:H]=n\) is
squarefree. The induction needs a weighted version.
Mark a prime \(s\) if \(G\) has a nontrivial
homomorphism to \(C_s\) vanishing on \(H\).
For each nonnegative, inclusion-monotone function
\(w\) on subsets of the marked primes, there is
a comparison group of order \(n\), keeping a
nontrivial \(C_s\)-character for every marked
prime, such that
\[
  \sum_{K\ge H}w(\{s\text{ marked}:s\mid[K:H]\})
  \ \le\
  \sum_{J\le\Gamma}w(\{s\text{ marked}:s\mid |J|\}).
\]
The comparison group can depend on \(w\).
In a group of squarefree order a nontrivial
\(C_s\)-character detects every subgroup of
order divisible by \(s\), since its kernel
has order prime to \(s\).

Induct on \(|G|\), taking an elementary abelian
minimal normal subgroup \(N\) of prime type
\(r\). If \(N\le H\), quotient by \(N\);
otherwise \(L=N\cap H\) has index \(r\)
in \(N\). All marked characters for \(s\ne r\)
factor through \(G/N\). If \(r\) is marked,
its character is nontrivial on \(N\), since
\([G:HN]\) is prime to \(r\).
Minimal normality makes it injective on
\(N\), so \(N\) then has order \(r\) and
is central in \(G\).

If \(L\) is not normal in \(G\), then \(r\)
is unmarked and \(T=N_G(L)\) is a proper
subgroup containing \(HN\).
Every overgroup containing \(N\) contributes
to the quotient interval over \(HN/N\), with
unchanged weight because \(r\) is unmarked.
Every overgroup not containing \(N\) has
intersection \(L\) with \(N\) and lies in \(T\).
Write \(U\) for the weighted sum on the quotient
interval and \(D\) for the weighted sum on
\([H,T]\), so the desired sum is at most \(U+D\).
There are two comparison groups of order \(n\):

- Take the inductive comparison for the quotient
  and multiply by \(C_r\). Its sum is at least
  \(2U\), since adding the \(r\)-factor does not
  change the weight.
- Take the inductive comparison for \([H,T]\)
  and multiply by the cyclic group of order
  \(n/[T:H]\). Its sum is at least \(2D\):
  the added factor has at least two subgroups,
  and adding prime divisors cannot decrease
  the weight. Any globally marked prime
  dividing \([T:H]\) remains marked in \(T\),
  since \([G:T]\) is prime to it. The inductive
  weight on \(T\) uses only these globally
  marked primes; any extra marks in \(T\)
  are ignored. The other global marks are
  kept by the added cyclic factor.

Choose the comparison with the larger sum.
Both retain all global marks.

If \(L\) is normal and nontrivial, quotient out
\(L\), preserving the interval and the marks.
The remaining case is a normal \(N=C_r\) with
\(N\cap H=1\). Overgroups containing \(N\)
correspond to the quotient interval. Other
overgroups over the same quotient subgroup
are complements. Their crossed homomorphisms
into \(C_r\) vanish on the projected stabilizer.
The relative index in the quotient is prime
to \(r\), so averaging gives only principal
cocycles, as in the nilpotent-number proof.

If \(r\) is marked, \(N\) is central, and
the complement fibers have size at most one.
Use the quotient comparison times \(C_r\),
with inductive weight
\(w'(S)=w(S)+w(S\cup\{r\})\).
If \(r\) is unmarked and \(H\) acts
nontrivially on \(N\), the complement fibers
also have size at most one, since a principal
cocycle vanishing on \(H\) must come from an
\(H\)-fixed vector. Use the same direct
product with inductive weight \(2w\).

Finally suppose \(r\) is unmarked and \(H\)
acts trivially on \(N\). Conjugation yields a
character \(\chi:G/N\to\operatorname{Aut}(N)\)
trivial on \(HN/N\). Every prime divisor of
its image is marked in the quotient, by
projecting the cyclic image onto that prime
component. Let \(B\) be that set of primes.
For an overgroup in the quotient with
marked prime set \(S\), the complement
fiber has size at most \(c(S)\), where
\(c(S)=r\) if \(S\cap B\ne\varnothing\)
and \(c(S)=1\) otherwise.
Use induction with the monotone weight
\(w'(S)=(1+c(S))w(S)\).
On the comparison group's \(C_r\)-factor
let the quotient comparison act by the
product of its marked characters at primes
in \(B\), embedded in the cyclic
automorphism group of \(C_r\).
For each subgroup of the quotient
comparison this action then gives exactly
\(c(S)\) complements and one overgroup
containing \(C_r\).
The resulting semidirect product realizes
the needed weighted comparison, retaining
all the global marked characters.

The constant weight \(w=1\) proves the
interval comparison for all solvable
groups at squarefree index, including
indices with several successive prime
actions. This argument bounds the total;
it does not assert one comparison group
that dominates at each relative order.
The marked prime-layer construction was
tested on 120 intervals in supersolvable
groups. The nonnormal-intersection case
was also tested on the six index-105
intervals over the lines in
\((C_5^2\rtimes C_3)\times C_7\)
and the two eigenlines at index 42 in
\(C_7^2\rtimes S_3\). Each of the latter
has seven distinct overgroups of relative
order three, testing a complement fiber
that is not a singleton.

The normalizer argument gives a reduction
for the nonsolvable squarefree case.
A smallest counterexample to the weighted
claim can be taken with \(H\) core-free.
Every minimal normal subgroup \(N\) must
then be nonabelian, since the elementary
abelian proof uses induction on smaller
groups and never needs solvability elsewhere
in the step. As \(N\) is perfect, all prime
divisors of \([N:N\cap H]\) are unmarked:
the characters factor through \(G/N\),
and squarefreeness removes these primes from
the quotient index. If \(H\cap N\) were
maximal in \(N\), every overgroup either
would contain \(N\) or would normalize
\(H\cap N\). In the latter branch the
normalizer is proper, since a nonabelian
minimal normal subgroup cannot have a
normal maximal subgroup of \(G\). The
same two-comparison argument applies,
using the cyclic factor of order
\([N:N\cap H]\) for the upper branch.

Thus any unresolved minimal case has a
nonabelian minimal normal subgroup with
a nonmaximal orbit stabilizer. The
classification of minimal normal subgroups
in squarefree-degree actions is a route
for screening that case.
[Minimal normal subgroups in squarefree degree](https://repozitorij.upr.si/IzpisGradiva.php?id=7719&lang=eng)

### Isolated prime powers can be added to the squarefree part

The solvable-group proof also combines the two
arithmetic families. Partition the primes of \(n\)
into \(A\) and \(B\), where each prime in \(A\)
has exponent one. For each distinct pair \(r,s\)
with at least one member in \(B\), require
\(s\nmid r^i-1\) for \(1\le i\le v_r(n)\).
There is no restriction between primes in \(A\).
Then a comparison group can be chosen as a group
on the squarefree \(A\)-part times the product of
elementary abelian factors on the \(B\)-part.

In the weighted induction, mark only the primes
in \(A\). Allow the weight to depend also on the
tuple of relative valuations at primes in \(B\),
and require monotonicity in these coordinates as
well as in the marked set. Indices of smaller
intervals inherit the partition even if a prime
in \(B\) has exponent one there.

For a minimal normal \(r\)-group with \(r\in B\),
use the nilpotent-number fiber bound. With
\(a=\log_r[N:N\cap H]\), the induction weight
at a quotient overgroup of relative \(r\)-valuation
\(j\) is the sum of the weights at valuations
\(j+b\), multiplied by \({a\brack b}_r r^{j(a-b)}\).
This weight is again monotone in all its inputs:
the factors and the shifted weights both increase
with \(j\). Multiplying the quotient comparison
by \(C_r^a\) realizes these coefficients exactly
by the subspace count at its elementary abelian
\(r\)-factor. All other coordinates and marked
characters are unchanged.

For \(r\in A\), use the squarefree induction.
In the comparison from a proper normalizer,
multiply by the missing prime factors in \(A\)
and the missing elementary abelian ranks in
\(B\). The direct-product subgroups alone give
the required doubling, since enlarging any
relative valuation does not decrease the weight.
In the normal prime-layer case any character
acting on \(C_r\) uses only primes in \(A\):
the isolation hypothesis excludes the primes in
\(B\) from \(r-1\). So the semidirect step
preserves the separate elementary abelian
\(B\)-factors. This closes the induction and
proves the comparison at constant weight one.

### A normalizer cover can remove a nonmaximal orbit stabilizer

In the squarefree weighted comparison, let
\(G\) be a smallest counterexample, let \(N\)
be a nonabelian minimal normal subgroup, and
write \(L=H\cap N\), \(d=[N:L]\).
Assume \(1<L<N\). Each \(K\ge H\) not
containing \(N\) lies in \(N_G(K\cap N)\).
Since \(K\cap N\) is nontrivial and proper in
\(N\), this normalizer is proper in \(G\).
Take the inclusion-maximal distinct normalizers
arising from such \(K\) and denote the family
by \(\mathcal T\). All contain \(H\).
Writing \(\omega\) for the number of distinct
prime divisors, the following inequality would
exclude \(G\) as a smallest counterexample:
\[
  2^{-\omega(d)}
  +\sum_{T\in\mathcal T}2^{-\omega([G:T])}
  \le 1 .
\]

Indeed the weighted interval is covered by
the overgroups containing \(N\) and the
intervals \([H,T]\). For the first part,
take the inductive quotient comparison and
multiply by the cyclic group of order \(d\).
All primes dividing \(d\) are unmarked,
so this comparison contributes at least
\(2^{\omega(d)}\) times the weight of the
first part. For each \(T\), use the inductive
comparison for \([H,T]\) and multiply by the
cyclic group of order \([G:T]\).
The marked primes dividing \([T:H]\) remain
marked on \(T\), and the rest are supplied
by the cyclic factor. Monotonicity then
gives at least \(2^{\omega([G:T])}\)
times the weight of \([H,T]\), by counting
the direct-product subgroups alone. The maximum
of the comparison weights therefore bounds the
covered interval by the displayed inequality.
For example, if d has two prime divisors,
three normalizers of index divisible by two
or more primes each meet the criterion.
The criterion only requires a cover by such normalizers, so a
subfamily covering the same overgroups also
suffices.

### Self-normalizing intersections give a product comparison

In a smallest counterexample to the weighted
squarefree comparison, let \(N<G\) be a proper
nonabelian minimal normal subgroup, and put
\(L=H\cap N\). Suppose every proper subgroup
\(D=K\cap N\) arising from \(K\ge H\) satisfies
\(N_N(D)=D\). Then the map
\[
  K\longmapsto (D,KN/N)
\]
is injective. For \(D=N\) the quotient
already determines \(K\). For proper \(D\),
the subgroup \(K\) lies in \(N_G(D)\) and
the restriction of \(G\to G/N\) to \(N_G(D)\)
has kernel \(D\). As \(K\) contains the kernel,
it is the full inverse image of \(KN/N\)
under this restriction.

All globally marked primes are prime to
\([N:L]\), since \(N\) is perfect. For
\(K\ge H\) its marked weight thus depends
only on the relative index of \(KN/N\)
over \(HN/N\), by the identity
\[
  [K:H]=[K\cap N:L]\,[KN:HN].
\]
The injection bounds the weighted sum by
\(|[L,N]|\) times the weighted sum of the
quotient interval. Induction on the two
smaller groups supplies an unweighted
comparison for \([L,N]\) and a weighted
one for the quotient interval. Their
direct product has order \([G:H]\),
retains every globally marked character,
and its product subgroups already contribute
at least the required product of weights.
Thus such an \(N\) cannot occur.

There is a separate shortcut if a proper
nonabelian minimal normal \(N\) is transitive
on \(G/H\). Then \(G=NH\), every marked
character vanishes, and \(K=(K\cap N)H\)
for every \(K\ge H\). Intersecting with \(N\)
injects the interval into \([L,N]\) with
the same index \([N:L]=[G:H]\).
Consequently a proper transitive \(N\) is
also excluded by induction, independently
of its normalizers.

### A transitive direct product with coprime orbit degrees splits the comparison

Suppose \(G=NH\) with \(N=N_1\times\cdots\times N_t\)
a normal subgroup of \(G\), \(t\ge2\), and each
\(N_i\) perfect. Write \(L_i=H\cap N_i\) and
\(d_i=[N_i:L_i]\). If the \(d_i\) are pairwise
coprime, such an interval cannot be a smallest
counterexample to the weighted squarefree
comparison.

First, the index \([N:N\cap H]\) divides
\(\prod_i d_i\) because \(N\cap H\) contains
\(\prod_i L_i\). It is divisible by each \(d_i\)
because \(N_i(N\cap H)\) is a subgroup of \(N\),
with \([N_i(N\cap H):N\cap H]=d_i\).
Pairwise coprimality gives equality and hence
\(N\cap H=\prod_i L_i\). The same proof applies
with any \(K\ge H\) in place of \(H\), since
\([N_i:K\cap N_i]\) divides \(d_i\).
Thus \(K\cap N=\prod_i(K\cap N_i)\).
As \(K=(K\cap N)H\), the map
\(K\mapsto(K\cap N_i)_i\) is injective into
the product of the intervals \([L_i,N_i]\),
and the original index is \(\prod_i d_i\).

The marked set is empty: a marked character
vanishes on \(N\) by perfectness, and vanishes
on \(H\) by definition. Every \(N_i\) is smaller
than \(G\) when the direct factors are nontrivial.
The inductive unweighted comparisons for
the factor intervals therefore give groups
of orders \(d_i\) whose direct product has
order \([G:H]\). Its direct-product subgroups
alone number at least the size of the original
interval. In particular this rules out a
transitive product of two or more distinct
nonabelian minimal normal subgroups with
pairwise coprime orbit degrees, even when
their product equals the ambient group.

### Two transitive direct factors can share orbit primes

Suppose \(G=NH\) with \(N=N_1\times N_2\)
a normal subgroup and both \(N_i\) nontrivial
and perfect. The squarefree weighted comparison
then follows by induction even when the orbit
degrees of the two factors overlap.

Put \(L=N\cap H\). In the direct product,
write \(P_i\) for the projection of \(L\) to
\(N_i\), and \(L_i=L\cap N_i\). The subgroup
\(L\) is the fiber product of the surjections
\(P_i\to Q_0\) for a common quotient
\(Q_0\simeq P_i/L_i\). This is the direct-product
subgroup correspondence obtained by equating
the two coordinates modulo their individual
kernels. Write \(e=|Q_0|\) and \(a_i=[N_i:P_i]\).
Then \([G:H]=a_1a_2e\), so \(a_1,a_2,e\)
are squarefree and pairwise coprime.

For \(K\ge H\), apply the same correspondence to
\(K\cap N\). Its projections are \(V_i\ge P_i\),
and it identifies a quotient \(Q\) of each
\(V_i\). The order of \(Q\) divides each
\([N_i:K\cap N_i]\), hence divides
\(\gcd([N_1:L_1],[N_2:L_2])=e\).
The map from \(V_i\) to \(Q\) sends \(P_i\)
onto \(Q\), since the index of its image
divides \([V_i:P_i]\), which divides \(a_i\),
and is coprime to \(e\). Because \(L\le K\cap N\),
the two maps on \(P_i\) factor through the same
surjection \(Q_0\to Q\). In particular \(Q\)
can be identified with \(Q_0/D\) for its
normal kernel \(D\).

Fix \(V_1,V_2,D\). For each \(i\) the induced
map \(P_i\to Q_0/D\) has at most one extension
to \(V_i\). In fact if two extensions exist,
their paired image in \((Q_0/D)^2\) contains
the full diagonal because the restrictions
coincide and are surjective. The index of
the equalizer in \(V_i\) therefore divides
\(|Q_0/D|\). It also divides \([V_i:P_i]\),
so it is one. Hence \(K\cap N\) is determined
by the two projections and \(D\), and it
determines \(K=(K\cap N)H\).

The interval thus has at most
\(|[P_1,N_1]|\cdot |[P_2,N_2]|\) times the
number of normal subgroups of \(Q_0\) elements.
The marked set is empty by perfectness and
transitivity. Take the unweighted inductive
comparison groups of orders \(a_1,a_2\) and
multiply by \(Q_0\). Their product has order
\([G:H]\), and the direct-product subgroups
alone meet the required bound. This excludes
a transitive product of two distinct nonabelian
minimal normal subgroups from a smallest
squarefree counterexample, regardless of
overlap in their orbit degrees.

### The direct-product comparison keeps all marked primes

In fact any smallest counterexample to the
weighted squarefree comparison is minimally
transitive on \(G/H\). If a proper subgroup
\(T\) is transitive, then \(G=TH\) as sets,
\(K=(K\cap T)H\) for each \(K\ge H\), and
\([K:H]=[K\cap T:H\cap T]\).
The intersection map is injective.
Every globally marked character remains
nontrivial on \(T\), since it vanishes on \(H\)
and \(TH=G\). Hence the inductive weighted
comparison for \(T\) already bounds the
original interval and retains every mark.

For a direct product \(G=N_1\times N_2\) of
nontrivial factors, use the projection and
common-quotient notation \(P_i,V_i,Q_0,D,a_i,e\)
from the preceding argument with \(N=G\).
Its injection and coprimality conclusions
do not need perfectness. For each triple in
the injection, its relative index is
\[
  [K:H]=[V_1:P_1]\,[V_2:P_2]\,|D|
\]
by dividing the two fiber-product orders.
Thus each marked prime contributes in exactly
one of the three coordinates.

To track a globally marked \(s\), restrict its
character to the two factors, writing \(\chi_i\)
for the restrictions in additive notation.
Each \(\chi_i\) vanishes on \(L_i=H\cap N_i\).
If \(s\mid a_i\), the restriction to the other
factor is zero since \(s\) is prime to its
index over \(L_j\). Therefore \(\chi_i\) is
nonzero and vanishes on \(P_i\) because
the original character vanishes on \(H\).
This gives a mark on \([P_i,N_i]\).
If \(s\mid e\), at least one \(\chi_i\) is
nonzero. Its restriction to \(P_i\) is still
nonzero because \(s\nmid [N_i:P_i]\), and
vanishing on \(L_i\) gives a nonzero character
of \(Q_0=P_i/L_i\). This supplies the remaining
marks.

Bound the original sum by summing \(w\) over
the two projection intervals and all normal
subgroups of \(Q_0\), using the union of
the three sets of marked primes in the
relative indices. For the first interval,
sum over the other two coordinates to
obtain a nonnegative monotone weight on its
marked set. Apply the inductive comparison
with that weight. Then do the same for the
second interval, now summing over the first
comparison group and the \(Q_0\) coordinate.
This preserves the bound even for a weight
that does not factor across coordinates.
Finally use the direct product of the
two comparison groups and \(Q_0\).
The product has order \([G:H]\), retains
all marked characters, and its product
subgroups alone attain the resulting bound.
Thus a smallest weighted counterexample
is directly indecomposable.

### The exceptional two-factor orbit actions are excluded

For a proper intransitive minimal normal
subgroup \(N\) in a transitive action of
squarefree degree, apply Theorem 2.10 of
Dobson, Malnič, Marušič and Nowitz to the
induced action on an \(N\)-orbit. Its induced
group is simple, except for three cases
where it is \(T\times T\). In those cases
the two simple factors act with orbit sizes
\(5,6\), \(7,15\), or \(203,30\), respectively.
The proof of the theorem shows that the
individual factor actions on those orbits
are primitive. [Theorem 2.10 and proof](https://www.academia.edu/143959560/Minimal_normal_subgroups_of_transitive_permutation_groups_of_square_free_degree)

Consider one of the exceptional cases, let
\(L=H\cap N\), and quotient \(N\) by the
kernel of its action on the chosen orbit
through the base point. The kernel lies
in \(L\), so overgroups of \(L\) and their
normalizers in \(N\) can be checked in the
induced group. There the two factor orbit
sizes are coprime. The coprime-index
direct-product argument shows that the
induced stabilizer is the product of the
two factor stabilizers, and any overgroup
splits in the same way. Each factor
stabilizer is maximal by primitivity and
self-normalizing by simplicity of the
factor. Each factor overgroup is therefore
self-normalizing in its factor, including
the full factor. Their products are
self-normalizing in the induced group,
and their inverse images are self-normalizing
in \(N\).

The product comparison for self-normalizing
intersections now excludes these three cases
from a smallest weighted counterexample.
Thus every proper minimal normal subgroup
in such a counterexample has simple induced
action on each of its orbits, with a
nonmaximal point stabilizer in that simple
image. This leaves the simple imprimitive
orbit case and the case where the ambient
group itself is simple.

### Stable transitive subgroups in a simple orbit image lift to the full action

Let \(G\) be minimally transitive and let
\(N=T_1\times\cdots\times T_t\) be a proper
nonabelian minimal normal subgroup whose
induced action on an orbit \(B\) is simple.
Exactly one factor, say \(T_1\), maps
isomorphically to this orbit image. Suppose
\(A<T_1\) is transitive on \(B\), and its
\(T_1\)-conjugacy class is preserved by the
automorphisms induced by \(N_G(T_1)\).
This is impossible.

Indeed \(G\) permutes the factors transitively
by minimal normality. Transport the class
of \(A\) to each factor by a conjugation
from \(G\). The normalizer assumption
makes the transported class independent
of the conjugation chosen. Take one
representative \(A_i\) in each factor,
with \(A_1=A\), and put \(R=\prod_i A_i\).
Every \(G\)-conjugate of \(R\) is
\(N\)-conjugate to it, by conjugating the
factor subgroups independently. It follows
that \(G=N N_G(R)\), so \(N_G(R)\)
is transitive on the set of \(N\)-orbits.
It contains \(R\), which is transitive
on \(B\) because \(A_1\) is.
Together these facts give transitivity
of \(N_G(R)\) on the full point set.
However \(R\) is a nontrivial proper
subgroup of \(N\) and cannot be normal
in \(G\); thus \(N_G(R)\) is proper,
contrary to minimal transitivity.

In particular any proper transitive
subgroup whose conjugacy class is
automorphism invariant suffices to
exclude the orbit, as does a transitive
normalizer of a nontrivial proper
characteristic-conjugacy-stable subgroup
if the normalizer is proper. Also, the
induced action of \(G\) on the \(N\)-orbits
must be minimally transitive: the inverse
image of a proper transitive subgroup of
that action would contain \(N\) and be
transitive on the original points.

### A full defining-characteristic subgroup settles the corresponding PSL2 case

Let \(T=\operatorname{PSL}_2(\mathbb F_q)\) be
simple, with defining characteristic \(p\),
and let \(U\) be the upper unipotent subgroup.
Write \(B\) for the stabilizer of infinity on
the projective line. Every proper overgroup
of \(U\) lies in \(B\). Indeed, an element
outside \(B\) conjugates \(U\) to the full
unipotent subgroup at a finite point.
A translation from \(U\) takes that point
to zero. The overgroup then contains the
full upper and lower unipotent subgroups,
which generate \(T\). The quotient \(B/U\)
is cyclic, and \(U\) is the unique Sylow
\(p\)-subgroup of every subgroup between
\(U\) and \(B\). [Elementary matrix generation](https://imperialcollegelondon.github.io/FLT/docs/FLT/Slop/PGL2/FiniteSubgroups/PSLBasic.html)

If \(U\le H<T\) and \([T:H]\) is squarefree,
the interval has exactly
\(\tau([B:H])+1\) elements, where \(\tau\)
counts positive divisors. The extra element
is \(T\); the others come from the cyclic
quotient. The cyclic group of order \([T:H]\)
has at least this many subgroups, since
\([T:B]>1\) and this index is coprime to
\([B:H]\). There are no marks for simple \(T\).

The same structure excludes a proper minimal
normal \(N\) in a smallest weighted counterexample
when its induced action on an orbit is this \(T\)
and the induced stabilizer contains \(U\).
Write \(N=C\times T\), with \(C\) the
kernel of the action on the chosen orbit
and the displayed \(T\) the active simple
factor. Then \(L=H\cap N\) contains \(C\),
and every proper intersection \(D=K\cap N\)
for \(K\ge H\) has the form \(C\times D_1\)
with \(U\le D_1\le B\).
The largest normal \(p\)-subgroup of \(D\)
is precisely \(U\) in the active factor:
\(C\) is a product of nonabelian simple
groups, and \(U\) is the unique Sylow
\(p\)-subgroup of \(D_1\).
Thus \(U\) is characteristic in \(D\)
and \(K\le N_G(U)\). This proper normalizer
contains \(H\), since the same argument
applies to \(D=L\). The normalizer cover
now consists of this one subgroup and the
overgroups containing \(N\). Each branch
can be doubled by the smaller-group
comparison, so neither the simple ambient
case nor this proper minimal-normal case
can be a smallest counterexample. In
particular, the orbit case left for
\(\operatorname{PSL}_2(\mathbb F_q)\) must
have index divisible by \(p\).

### All defining-characteristic exponents at least three in PSL2

Write \(q=p^f\) with \(f\ge3\), and suppose
that \(H_1< T=\operatorname{PSL}_2(q)\) has
squarefree index divisible by \(p\).
Then \(|H_1|_p=p^{f-1}\), where the subscript
denotes the \(p\)-part. Every proper overgroup
\(D_1\) likewise has \(p\)-part at least this
large. Dickson's subgroup list forces every
such \(D_1\) into a Borel subgroup. The
dihedral \(p\)-part is at most \(2\) if
\(p=2\), and trivial otherwise. The
proper subfield groups have \(p\)-part at
most \(p^{f/2}\). For odd \(p\), the three
exceptional groups have \(p\)-part at most
\(p\). For \(p=2\), \(S_4\) is excluded
by its congruence condition, and the other
two groups have \(2\)-part at most \(4\).
This suffices for \(f\ge4\), and for
\(q=8\) both \(A_4\) and \(A_5\) are
excluded by the conditions in the list.
[Dickson's list, Theorem A.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf#page=41)

Choose a nontrivial \(p\)-subgroup of \(H_1\).
It fixes a unique point on the projective
line: it lies in a Sylow unipotent subgroup,
whose nonidentity elements each have just
one fixed point. Thus every proper \(D_1\)
above \(H_1\) must lie in the same Borel
\(B\). For simple ambient \(G=T\), the
solvable comparison for \([H_1,B]\)
multiplied by a cyclic group of order
\([T:B]\) gives at least twice the lower
count. This covers the full interval,
which adds just the top element.

For a proper minimal normal subgroup
\(N=C\times T\) with simple induced orbit
action, every proper \(D=K\cap N\) is
\(C\times D_1\). Its unique nontrivial
normal \(p\)-core is the Sylow \(p\)-subgroup
of \(D_1\), contained in the full unipotent
subgroup \(U\) of the common Borel \(B\).
The full \(U\) is the unique Sylow \(p\)-subgroup
of \(T\) containing that core, by the
unique fixed point. Any \(K\) normalizing
\(D\) also preserves \(T\), the unique
simple factor of \(N\) not contained in
\(D\). It follows that \(K\) normalizes
the same full \(U\) for every proper
intersection. The two-branch normalizer
comparison therefore applies, as in the
full-unipotent case. Combining the results,
any remaining simple \(\operatorname{PSL}_2(p^f)\)
image has \(f\le2\) and orbit index
divisible by \(p\).

### The quadratic PSL2 case for defining primes at least seven

Take \(T=\operatorname{PSL}_2(p^2)\), \(p\ge7\),
and a stabilizer \(H_1\) of squarefree index
divisible by \(p\). Its \(p\)-part is \(p\).
Dickson's list puts every proper overgroup
inside a Borel subgroup or a subgroup of
type \(\operatorname{PGL}_2(p)\), allowing
the contained type \(\operatorname{PSL}_2(p)\).
[Subgroup list and automorphisms, Appendix A](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf#page=41)

Fix a Sylow \(p\)-subgroup \(P\) of \(H_1\)
and use coordinates in which it translates
by \(\mathbb F_p\) and fixes infinity.
Any subfield subgroup of the listed types
containing \(P\) preserves an \(\mathbb F_p\)-subline
through infinity. Indeed its \(p+1\) Sylow
\(p\)-subgroups have distinct fixed points,
since different order-\(p\) groups at the
same point would generate a group of
order \(p^2\). The other \(p\) fixed points
are one \(P\)-orbit, an affine coset
\(x+\mathbb F_p\). The setwise stabilizer
in the ambient projective group of this
subline is a conjugate of
\(\operatorname{PGL}_2(p)\): normalize the
coset by translation and use the fact that
a projective transformation is determined
by its images on three different points.
This full stabilizer \(M\) lies in \(T\),
since every nonzero scalar in \(\mathbb F_p\)
is a square in \(\mathbb F_{p^2}\).

There is at most one such \(M\) containing
\(H_1\). If \(H_1\) moves infinity, the
image of infinity belongs to the affine
coset and determines it. Otherwise
\(H_1\) lies in the unique Borel \(B\) at
infinity containing \(P\). If \(H_1\)
lies in any \(M\), then \(H_1\le B\cap M\),
of order \(p(p-1)\) and index \(p+1\) in
\(M\). Squarefreeness forces
\([B\cap M:H_1]\) odd. In particular
\(H_1\) has even order and contains
an affine involution \(z\mapsto -z+b\).
On the cosets modulo \(\mathbb F_p\)
this involution has exactly one fixed coset
because \(p\) is odd. This determines
the subline uniquely.

In the simple ambient case the interval is
covered by its top and at most two proper
intervals, below \(B\) and \(M\) when present.
Their indices in \(T\) are respectively
\(p^2+1\) and \(p(p^2+1)/2\), each with
at least two distinct prime divisors if
it occurs in a squarefree interval.
Inductively compare each proper interval
and multiply by the cyclic group of the
missing index to multiply its count by
at least four. The cyclic group of order
\([T:H_1]\) itself has at least four
subgroups. The largest of the available
comparison counts bounds the sum of the
two lower counts and the top.

For a proper minimal normal \(N=C\times T\)
with active orbit factor \(T\), every proper
intersection \(D=K\cap N\) is \(C\times D_1\);
\(K\) preserves the active factor. If
\(D_1\) fixes infinity it has a nontrivial
normal \(p\)-core, which determines the
unique full unipotent group of \(T\)
containing it. Then \(K\) lies in the
normalizer of that full unipotent group.
If \(D_1\) moves infinity, its invariant
subline is unique by the argument for
\(H_1\). Automorphisms of \(T\) are
projective semilinear and preserve the
family of sublines. Thus \(K\) lies in
\(N_G(M)\) in this branch. Each normalizer
used contains \(H\). Their indices in \(G\)
are divisible by the corresponding indices
\(p^2+1\) or \(p(p^2+1)/2\) in \(T\);
the subfield stabilizer is self-normalizing
because its subline is unique. The
overgroups containing \(N\) cost at most
one quarter of the maximum comparison
weight as well, since \([N:N\cap H]\)
contains the index of a proper Borel or
subfield stabilizer containing \(H_1\).
The normalizer cover therefore excludes
this case from a smallest counterexample.

### Prime fields with a semisimple element of order greater than five

Let \(T=\operatorname{PSL}_2(p)\) for prime
\(p\ge7\), and let \(H_1<T\) have squarefree
index divisible by \(p\). Suppose \(H_1\)
contains an element \(x\) of order greater
than five. As \(H_1\) is \(p\)-free, \(x\)
is semisimple. The two eigenlines of \(x\)
over \(\mathbb F_{p^2}\) determine a unique
torus, and hence a unique dihedral torus
normalizer which can contain \(x\) in
its rotation subgroup.
[Dickson's list, Appendix A](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf#page=41)

By the list, a proper overgroup of \(H_1\)
is contained either in that torus normalizer
or in a Borel subgroup. The exceptional
groups have no element of order greater than
five, and there is no proper subfield.
In the split case the only possible Borels
are the stabilizers of the two eigenlines;
in the nonsplit case there are none.
Each Borel used has index \(p+1\), and
the torus normalizer has index \(p(p\pm1)/2\).
Whenever these groups contain \(H_1\)
their indices are squarefree, and each
has at least two distinct prime divisors.
Also \([T:H_1]\) has at least two such
divisors whether or not a Borel occurs.

In simple ambient \(G=T\) there are at
most three proper intervals in this
cover, plus the single top element.
Inductive comparison for each smaller
group, multiplied by a cyclic group of
its missing index, gives at least four
times its lower count. The cyclic
comparison of the full order has at
least four subgroups and covers the top
at the same factor. The largest of the
comparison counts bounds the sum.

In the proper minimal normal case write
\(N=C\times T\) with active factor \(T\),
as above. For each proper intersection
\(D=K\cap N=C\times D_1\), the subgroup
\(K\) preserves the active factor and
normalizes \(D_1\). If \(p\mid |D_1|\),
then \(D_1\) lies in a Borel and its
unique Sylow \(p\)-subgroup determines
that Borel, so \(K\) normalizes it.
If \(D_1\) is \(p\)-free, it is cyclic
or dihedral by the list, since a
\(p\)-free Borel subgroup is cyclic.
Its rotation subgroup is characteristic
in the dihedral case, since it is
cyclic and contains an element of
order greater than five; in the cyclic
case use \(D_1\) itself. The centralizer
of this cyclic subgroup in \(T\) is the
unique torus already specified by \(x\),
so \(K\) normalizes that torus.
These normalizers in \(G\) have indices
divisible by the corresponding indices
in \(T\): a Borel is self-normalizing,
and the torus normalizer has the
displayed index. With the upper branch
of overgroups containing \(N\), this
gives at most four terms each costing
at most a quarter in the normalizer
cover comparison. The prime-field case
left by this argument concerns
stabilizers all of whose elements have
order at most five.

### Prime-field exceptional stabilizers of types A4, S4 and A5

Take \(T=\operatorname{PSL}_2(p)\), \(p\ge7\).
The stabilizers of types \(S_4\) and \(A_5\)
are maximal, so they are excluded both
in the simple ambient interval and in
the proper minimal-normal case. For
\(H_1\simeq A_4\), the only proper
overgroups strictly above \(H_1\) are
of types \(S_4\) and \(A_5\), again by
Dickson's list. A Borel cannot contain
this \(p\)-free noncyclic group, and a
dihedral group cannot contain \(A_4\).
[Subgroup types and conjugacy classes, Lemmas 2.1–2.3](https://eprints.soton.ac.uk/508925/1/2411.02219v1.pdf#page=3)

An \(S_4\) containing \(H_1\) normalizes it,
and \(N_T(H_1)\) can only be \(H_1\) or
that \(S_4\), since \(A_5\) does not normalize
an \(A_4\). Thus there is at most one such
\(S_4\). In each of the at most two
\(T\)-conjugacy classes of \(A_5\)'s, the
number containing \(H_1\) is either zero
or \([N_T(H_1):H_1]\). Indeed, all \(A_4\)'s
in an \(A_5\) are conjugate there, so
\(N_T(H_1)\) is transitive on the relevant
overgroups in each class and its stabilizer
is \(H_1\). There are at most two such
overgroups if \(H_1\) is self-normalizing
and at most four otherwise.

For simple ambient \(G=T\) and squarefree
\([T:H_1]\), the cyclic group of the index
already has enough subgroups. If \(H_1\)
is self-normalizing, the interval has at
most four elements, and a nontrivial
intermediate subgroup implies at least
two index primes. Otherwise there are at
most three elements in the absence of an
\(A_5\). If an \(A_5\) is present, the
interval has at most seven elements.
Since an \(S_4\) is also present, the
\(2\)-part of \(|T|\) is at least eight.
Squarefreeness at \(H_1\) then makes
\([T:H_1]\) divisible by \(2,5,p\),
so the cyclic comparison has at least
eight subgroups.

For a proper minimal normal \(N=C\times T\)
with active factor \(T\), if \(H_1\)
is self-normalizing then all possible
intersections \(K\cap N\) are
self-normalizing in \(N\). Otherwise
write \(S_0=N_T(H_1)\simeq S_4\).
Those intersections with active factor
\(H_1\) or \(S_0\) put \(K\) in
\(N_G(S_0)\), and those with active
factor \(A_5\) put \(K\) in the normalizer
of that \(A_5\). The normalizer indices
in \(G\) are multiples of the active
factor indices. If an \(A_5\) is present,
each such index is \(p(p^2-1)/120\)
in \(T\), with at least three distinct
prime divisors: it is squarefree, divisible
by \(2,p\), and \((p^2-1)/120\ne2\).
Also \([T:S_0]=p(p^2-1)/48\) has at
least two prime divisors, since the only
prime-index possibility is \(p=7\),
when no \(A_5\) is present. The normalizer
cover costs at most \(4/8+1/4+1/4=1\),
including the upper branch. With no \(A_5\),
the sole normalizer and upper branch
each cost at most one half. This removes
these three stabilizer types in the
prime-field case.

### The dihedral stabilizers of orders six, eight and ten in prime fields

Let \(H_1\) be dihedral of order \(2d\) with
\(d=3,4,5\) in \(T=\operatorname{PSL}_2(p)\),
\(p\ge7\), with squarefree index divisible
by \(p\). Its rotation subgroup determines
a unique torus of order \(m=(p\pm1)/2\);
all its dihedral overgroups lie in the same
torus normalizer \(D_{2m}\). No Borel or
\(A_4\) can contain \(H_1\). The normalizer
of \(H_1\) in \(T\) has index at most two
over \(H_1\), by the dihedral normalizer
calculation inside \(D_{2m}\). More
explicitly the index is two exactly when
\(m/d\) is even. The possible additional
overgroups are \(S_4\) for \(d=3,4\)
or \(A_5\) for \(d=3,5\).
[Subgroup types and classes](https://eprints.soton.ac.uk/508925/1/2411.02219v1.pdf#page=3)

For \(d=3,5\), squarefreeness gives
\(|T|_2=4\), so there are no \(S_4\)
overgroups. There are at most two
\(A_5\)'s containing \(H_1\).
If \(m/d\) is odd, this follows because
\(H_1\) is self-normalizing, all subgroups
of its type inside \(A_5\) are conjugate
and self-normalizing there, and there are
at most two \(T\)-classes of \(A_5\).
If \(m/d\) is even, a generator of the
torus of order \(2m\) in \(\operatorname{PGL}_2(p)\)
lies outside \(T\) and switches the two
dihedral \(T\)-classes of type \(H_1\):
its conjugation shifts the reflection
exponent by one in the torus of \(T\).
The two classes cannot be fused inside
\(T\), since a conjugating element would
have to normalize the common rotation
subgroup and hence the torus.
The same outer coset switches the two
\(A_5\)-classes. To see this, the projective
centralizer of an \(A_5\) is trivial:
it centralizes two distinct order-five
subgroups, whose tori intersect trivially
because their unordered eigenline pairs
differ. An outer automorphism of \(A_5\)
interchanges the classes of a five-cycle
and its square, whereas projective linear
conjugation preserves the eigenvalue ratio
up to inversion. Hence the projective
normalizer is \(A_5\) itself and an outer
projective element exchanges its two
\(T\)-classes. Each \(A_5\)-class therefore
contains dihedral subgroups from only one
of the two \(H_1\)-classes. In the class
that meets the chosen \(H_1\), the count
is \([N_T(H_1):H_1]=2\).

For \(d=4\), no \(A_5\) contains \(H_1\)
and there are at most four \(S_4\)
overgroups, by counting at most two per
class using the self-normalizing Sylow
two-subgroups of \(S_4\). If \(m/d\) is
odd this improves to at most two. If
\(m/d\) is even then \(|T|_2=16\) by
squarefreeness, so \([T:S_4]\) is
squarefree and divisible by \(2,p\).
It has a third prime divisor since
\((p^2-1)/48\ne2\).

These counts suffice for \(p\ge13\) in
the simple ambient case and for an
active simple factor of a proper
minimal normal group. In the latter
case, a dihedral intersection causes
\(K\) to normalize the unique torus
by its characteristic rotation group,
and an exceptional intersection
causes it to normalize that exceptional
subgroup in the active factor.
The torus normalizer has at least two
index primes, and so does the upper
branch. If \(d=3,5\), the two \(A_5\)
normalizers each cost at most \(1/4\)
because \(p(p^2-1)/120>p\).
For \(d=4\), the at most two \(S_4\)
normalizers each cost at most \(1/4\)
when \(m/d\) is odd; otherwise the at
most four each cost at most \(1/8\).
Adding the torus and upper costs gives
at most one. For simple ambient \(T\)
use the same smaller-group comparisons
for the covered proper intervals and
the cyclic comparison for the top.
The small fields \(p=7,11\) are left
to a separate finite check.

### Exact comparison in the small PSL2 fields

The [GAP check](problems/mo-242299/check_small_psl2.g)
enumerates every conjugacy class of stabilizers
of squarefree index, then the actual intermediate
subgroups in each interval. For \(q=4,7,9,11,25\)
it verifies the ambient comparison in every
squarefree-index interval. The cyclic group
of order the index suffices except that
the code uses \(S_3\times C_7\) at index
42 for \(q=7\), and
\((C_{11}\rtimes C_5)\times C_6\) at index
330 for \(q=11\). These comparisons have
at least 12 and 56 subgroups, respectively,
by counting product subgroups.
The nontrivial action of \(C_5\) exists
since \(5\mid 10\); its eleven complements
are the conjugates of any one complement by
\(C_{11}\). The field \(q=5\) is covered
by the isomorphism with \(\operatorname{PSL}_2(4)\).

The enumeration also tests the normalizer
cover bound and the unique-fiber criterion
below for active factors in proper minimal
normal subgroups. The normalizer indices in
the simple group give lower bounds for the
corresponding indices in the ambient group
after lifting and taking normalizers.
With the abelian fiber bound below, the
finite check clears all the listed fields
also for active factors in proper minimal
normal subgroups.

### Small normalizer kernels can still give unique fibers

In the product comparison through
\(K\mapsto(D,J)=(K\cap N,KN/N)\), fix
an attainable pair with \(D<N\). In
\(N_G(D)/D\), restrict the projection
onto \(G/N\) to the inverse image of
\(J\). Its kernel is \(A=N_N(D)/D\).
Each subgroup \(K/D\) in the fiber is a
complement to \(A\) and contains \(HD/D\).
The latter projects isomorphically to
\(J_0=HN/N\), since \(H\cap N\le D\).

Take one complement as a reference and
identify the extension with \(A\rtimes J\).
A second complement defines a homomorphism
from \(J\) to \(A\rtimes\operatorname{Aut}(A)\),
using its graph and the reference action
on \(A\). Let this image act on \(A\)
by left multiplication followed by the
automorphism. The stabilizer of the
identity in \(J\) contains \(J_0\),
since the two complements agree there.
Its orbit size therefore divides both
\([J:J_0]\) and
\(|A|\,|\operatorname{Aut}(A)|\).
If these integers are coprime, the
orbit is a singleton. The graph component
in \(A\) is then trivial and the two
complements are equal.

For squarefree \([G:H]\), a sufficient
condition for injectivity for every
pair is that the prime divisors of
\(|A|\,|\operatorname{Aut}(A)|\)
all divide \([N:N\cap H]\) for every
proper intersection \(D\). The
inductive weighted product argument then
applies without change. The normalizer
kernel is unchanged when passing to
the active simple orbit image, since
its action kernel lies in \(H\cap N\).
In the small-field enumeration this clears
seven of the eight cases that remained
after testing only self-normalizing
intersections and the normalizer covers.

### Averaging a relative complement clears the final small-field orbit case

If \(A=N_N(D)/D\) in the preceding fiber
argument is abelian, there are at most
\(|A|\) relative complements even when
the full affine group order is not coprime
to \([J:J_0]\). In fact the affine action
associated to any complement has an
orbit of zero of size dividing \([J:J_0]\).
That index is prime to \(|A|\) because
\(|A|\) divides \([N:N\cap H]\) and
\([G:H]\) is squarefree. The average
of the orbit is defined in \(A\), by
inverting the orbit size modulo the
exponent of \(A\). Affine maps preserve
this average and permute the orbit, so
the average is a fixed point. Thus the
complement is a conjugate of the reference
complement by a translation from \(A\).
There are at most \(|A|\) such conjugates.

For the previously remaining index \(165\)
class in \(\operatorname{PSL}_2(11)\),
the local interval has eight elements,
including its top. Only the bottom
intersection has a nontrivial normalizer
kernel, which is \(C_3\). Each quotient
overgroup \(J\) therefore has at most
\(7+3=10\) preimages, using the same
bound also for the top intersection.
The group \((C_{11}\rtimes C_5)\times C_3\)
has order \(165\) and at least \(28\)
subgroups, by counting direct-product
subgroups. The marks all belong to
the quotient index, so multiplying its
weighted comparison by this group
covers every fiber without changing
the weights. This clears the final
orbit case in the small-field check
for \(q=4,7,9,11,25\).

### Cyclic order-four stabilizers in prime fields

Let \(H_1=C_4\) have squarefree index
\(n_0\) in \(T=\operatorname{PSL}_2(p)\),
\(p\ge7\), with \(p\mid n_0\).
The torus containing \(H_1\) has order
\(m=(p\pm1)/2=4r\) with \(r\) odd:
the \(2\)-part of \(|T|\) is exactly eight
by squarefreeness at \(H_1\).
Set \(t=(p\mp1)/2\), so \(n_0=2prt\).
Use the fiber comparison for an active
factor in a proper minimal normal subgroup,
with \(D_1\) the active intersection and
\(A=N_T(D_1)/D_1\) its normalizer kernel.
A fiber for the top intersection has size
at most one. For each fixed quotient
overgroup, bound the remaining fibers as
follows. [Subgroup and conjugacy lists](https://eprints.soton.ac.uk/508925/1/2411.02219v1.pdf#page=3)

- For cyclic \(D_1\) of order \(4u\)
  with \(u\mid r\), the normalizer
  quotient \(A\) is dihedral of order
  \(2r/u\). First map the candidate
  complements to the quotient by the
  characteristic rotation group \(C_{r/u}\)
  of \(A\). There is at most one
  relative complement in the quotient,
  since the kernel is \(C_2\) and
  the relative index is odd. Over that
  complement the abelian averaging
  argument bounds the fiber by \(r/u\).
  These cyclic intersections contribute
  at most \(\sigma(r)\) in total, where
  \(\sigma\) sums positive divisors.
- For each \(u\mid r\), there are \(r/u\)
  dihedral overgroups of order \(8u\)
  in the unique dihedral torus normalizer.
  They are self-normalizing because
  their rotation index in the torus
  is odd. These also contribute at
  most \(\sigma(r)\).
- In the split case the two eigenlines
  of \(H_1\) can each give Borel
  intersections containing a Sylow
  \(p\)-subgroup. For each \(u\mid r\)
  there is one overgroup of order \(4pu\)
  per such Borel, from its cyclic
  torus quotient. Its normalizer is
  the Borel, with cyclic quotient
  of order \(r/u\). This contributes
  at most another \(2\sigma(r)\).
  The nonsplit case has no such branch.
- There are at most \(2r\) overgroups
  of type \(S_4\), since there are at
  most two classes and the count per
  class is \([N_T(C_4):N_{S_4}(C_4)]=r\)
  when nonzero. These are self-normalizing.
  Neither \(A_4\) nor \(A_5\) contains \(C_4\).

Thus the total fiber size is at most
\(1+2r+4\sigma(r)\) in the split case
and \(1+2r+2\sigma(r)\) otherwise.
For the split case take the comparison
\[
  (C_p\rtimes C_{2r})\times C_t
\]
with faithful action, as \(2r\mid p-1\).
For each nontrivial subgroup of the
complement there are \(p\) distinct
translation conjugates. This supplies
at least \(p(2\tau(r)-1)\) subgroups,
where \(\tau\) counts divisors and
\(r\) is odd. With \(p=8r+1\) and
\(\sigma(r)\le r\tau(r)\), this is
at least the split fiber bound.
In the nonsplit case take
\[
  (C_p\rtimes C_t)\times C_{2r},
\]
again with faithful action, since
\(t=(p-1)/2\ge3\). A nontrivial
complement alone supplies \(p\) conjugates,
so the product gives at least
\(2p\tau(r)\) subgroups. With \(p=8r-1\)
this exceeds the nonsplit bound.

Both groups have order \(n_0\).
They also bound the simple ambient interval,
whose count is at most the fiber bound.
In the proper minimal-normal case multiply
by the inductive weighted quotient comparison;
all marked primes belong to the quotient
index, so the fiber factor supplies the
required count at unchanged weight.

### Klein-four stabilizers in prime fields

Let \(H_1\simeq C_2^2\) in
\(T=\operatorname{PSL}_2(p)\), \(p\ge13\),
have squarefree index \(n_0\).
The \(2\)-part of \(|T|\) is either four
or eight. Write \(m=(p\pm1)/2\) for the
even torus order and \(t=(p\mp1)/2\).
Then \(m=2r\) or \(4r\) with \(r\) odd,
and \(n_0=pmt/2\).
There are no Borel overgroups, since
a \(p\)-free subgroup of a Borel is cyclic.
[Subgroup and conjugacy lists](https://eprints.soton.ac.uk/508925/1/2411.02219v1.pdf#page=3)

For any dihedral overgroup strictly above
\(H_1\), one of its three involutions
lies in the rotation subgroup and identifies
the torus. Given that involution and the
rotation order \(d\), the overgroup is
determined: adjoin any reflection from
\(H_1\) to the unique order-\(d\) subgroup
of the torus. Thus there are at most
\(3\tau(r)\) such overgroups if \(m=2r\),
or \(6\tau(r)\) if \(m=4r\).
Their normalizer quotient has order
at most two. It is trivial when
\(m=2r\) because \(m/d\) is odd, and
otherwise the relative fiber is unique
since \(2\mid n_0\).

The centralizer of \(H_1\) is itself:
inside the dihedral centralizer of
one involution, centralizing a commuting
reflection cuts the group down to the
four elements of \(H_1\).
Thus the normalizer quotient embeds
in \(S_3\). If \(m=2r\) it has odd
order and the bottom fiber costs at
most three by abelian averaging.
In that case there are no \(S_4\)'s,
at most one \(A_4\) (it must normalize
\(H_1\)), and at most two \(A_5\)'s.
The last count uses the at most two
classes of \(A_5\)'s, each with a single
class of Klein-four subgroups having
normalizer \(A_4\) of order 12.
The \(A_4\) fiber is unique because
its normalizer is itself in this case.
The \(A_5\)'s are self-normalizing.

If \(m=4r\), both 2 and 3 divide \(n_0\),
so even the bottom fiber is unique:
the orders of subgroups of \(S_3\)
and their automorphism groups have
only those prime divisors. There
are at most four \(A_4\) overgroups,
by counting at most two from each
of their two conjugacy classes, and
at most four \(A_5\)'s by the same
class count as before. Each \(S_4\)
class supplies at most four overgroups:
the two classes of Klein-four subgroups
in \(S_4\) have normalizers of orders
24 and 8, giving at most one and three
overgroups respectively. This gives
at most eight \(S_4\)'s.
The \(S_4\) and \(A_5\) fibers are
unique by self-normalization, and
the \(A_4\) normalizer quotient has
order at most two.

Including the top, the fiber bounds
are therefore \(7+3\tau(r)\) when
\(m=2r\) and \(20+6\tau(r)\) when
\(m=4r\). In the split case take
\((C_p\rtimes C_{m/2})\times C_t\),
with faithful action, and in the
nonsplit case take
\((C_p\rtimes C_t)\times C_{m/2}\).
Both have order \(n_0\). For any
nontrivial divisor of the faithful
complement order there are \(p\)
translation conjugates of the
corresponding complement subgroup.
In the split case this gives at least
\(2p(\tau(r)-1)\) subgroups for
\(m=2r\), since \(t>1\), or
\(p(2\tau(r)-1)\) for \(m=4r\).
In the nonsplit case it gives at
least \(p\tau(r)\) or \(2p\tau(r)\),
respectively. These counts exceed
the stated fiber bounds for \(p\ge13\):
when \(m=4r\) one has \(r\ge3\) and
\(p\ge23\), and in both cases
\(\tau(r)\ge2\).
The same groups suffice for the
simple ambient intervals. For a
proper active factor, multiply by
the weighted quotient comparison
as in the cyclic order-four case.

### The involution stabilizer completes the PSL2 family

Let \(H_1=\langle x\rangle\) have order two
in \(T=\operatorname{PSL}_2(p)\), \(p\ge13\),
with squarefree index \(n_0\).
The \(2\)-part of \(|T|\) is four, so
the torus of \(x\) has order
\(m=(p\pm1)/2=2r\) with \(r\) odd.
Put \(t=(p\mp1)/2\), the odd torus order.
Then \(n_0=pmt\), and the centralizer
of the involution is the dihedral torus
normalizer of order \(2m\).
Write \(R=\tau(r)\) and \(S=\tau(t)\).
Here \(r,t\ge3\), so \(R,S\ge2\).
[Subgroup types and conjugacy classes](https://eprints.soton.ac.uk/508925/1/2411.02219v1.pdf#page=3)
[Involution centralizers, Appendix A](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf#page=41)

For an active orbit factor, bound the
fibers of the proper intersections as
in the cyclic order-four case. The
cyclic subgroups containing \(x\) are
the subgroups of its own torus of orders
\(2u\), \(u\mid r\). Their normalizer
kernels are dihedral of order \(2r/u\),
so each fiber has size at most \(r/u\),
by reducing to a unique relative
complement modulo the odd rotation
kernel and then averaging. The
dihedral overgroups in which \(x\)
is a rotation have the same possible
rotation orders \(2u\), and for each
there are \(r/u\) such subgroups
in the torus normalizer. They are
self-normalizing for rotation order
greater than two. The rotation-order-two
case gives exactly \(r\) Klein-four
overgroups containing \(x\), all
contained in its centralizer. Their
normalizer kernels have order at most
three and their fibers are unique:
both 2 and 3 divide \(n_0\), so the
affine-order criterion applies.
Together all these cyclic and dihedral
rotation cases cost at most \(2\sigma(r)\).

For reflection occurrences in dihedral
subgroups of rotation order \(d>2\)
dividing \(a=m\) or \(t\), there are
exactly \(m\) overgroups for each \(d\).
Indeed the torus of order \(a\) has
\(|T|/(2a)\) conjugates, there are \(a/d\)
such dihedral groups in each, and each
gives \(d\) reflections. The rotation
subgroup determines the torus, so this
counts each incidence once. Divide by
the size \(|T|/(2m)\) of the unique
involution class. These fibers are
unique since each normalizer kernel
has order at most two and \(2\mid n_0\).
Hence all reflection cases cost at
most \(m(2R+S-3)\).

There are no \(S_4\)'s because \(|T|_2=4\).
The single class of \(A_4\)'s contributes
at most \(r\) overgroups of \(x\), and
each of the at most two classes of
\(A_5\)'s contributes at most \(r\):
double count the three involutions in
each \(A_4\) and fifteen in each \(A_5\),
using self-normalization and the same
size of the involution class.
Those fibers are unique.
Finally, in the split case the two
Borels at the eigenlines give at most
\(2\sigma(r)\) in total, using their
cyclic normalizer kernels as for \(C_4\).
In the nonsplit case this term is absent.

With the top included, the fiber bound is
at most \(1+8rR+2rS-3r\) in the split
case, using \(\sigma(r)\le rR\);
in the nonsplit case it is at most
\(1+6rR+2rS-3r\).
In the split case
\((C_p\rtimes C_m)\times C_t\)
has order \(n_0\) and at least
\(p(2R-1)S\) product subgroups.
Since \(p=4r+1\), this exceeds the bound
for \(R,S\ge2\).
In the nonsplit case
\((C_p\rtimes C_t)\times C_m\)
has order \(n_0\) and at least
\(2Rp(S-1)\) product subgroups,
which exceeds the bound using \(p=4r-1\).
In each case the indicated action is
faithful since the complement order
divides \(p-1\), and each of its
nontrivial subgroups has \(p\)
translation conjugates. The inequalities
can be checked at \(R=S=2\), since the
difference increases in each variable.

These groups suffice both for the
simple ambient intervals and, after
multiplying by the inductive weighted
quotient comparison, for the proper
active-factor cases. Together with the
small-field checks and the previous
families, this excludes
\(\operatorname{PSL}_2(q)\) as the ambient
simple group or as an active simple
minimal-normal orbit image in a
smallest squarefree counterexample.

### Alternating groups with a pointwise small-set stabilizer

Take \(T=A_m\) with \(m\ge8\), and let
\(H_1=A_S\) act as the full alternating
group on a subset \(S\) of size \(m-k\)
and fix its complement pointwise.
If the index is squarefree then
\(k\le3\): any four consecutive factors
in the index would contain a multiple
of four. The case \(k=0\) is trivial.

Every overgroup \(D\) of \(A_S\) is
described by a subset \(X\supseteq S\)
and a subgroup of \(S_{m-|X|}\).
Indeed let \(X\) be the union of the
\(D\)-translates of \(S\). These
translates meet pairwise in at least
two points, since \(m\ge2k+2\).
Alternating groups on two sets meeting
in two points generate the alternating
group on their union: fix two common
points \(a,b\), use the cycles
\((a\, b\, x)\) for every other point,
and conjugate to obtain the cycles
\((b\, x\, y)\), which generate the
full alternating group. Applying
this to the translates gives
\(A_X\le D\). Also \(D\) stabilizes
\(X\) setwise by its construction,
and that stabilizer modulo \(A_X\)
is \(S_{m-|X|}\). Conversely, all
inverse images of subgroups in this
quotient give overgroups with that
same \(X\), since \(A_X\) is
transitive on \(X\).

The numbers of overgroups for \(k=1,2,3\)
are respectively \(2,5,16\).
For \(k=3\), the contributions for
complement sizes \(3,2,1,0\) are
\(6,6,3,1\), by the subgroup counts
in \(S_3,S_2,S_1,S_0\) and the
choices of \(X\). The cyclic group
of order the original index has
enough subgroups in each case.
For \(k=2\), the product \(m(m-1)\)
includes an even composite factor
and an odd factor greater than one,
so it has at least three primes.
For \(k=3\), squarefreeness forces
the even factor to be the middle
one, \(m-1\); otherwise one of the
two even endpoints is divisible by
four. This middle factor is again
composite, and each odd endpoint
supplies a new prime. Thus there are
at least four primes, giving at
least sixteen cyclic subgroups.

For the proper minimal-normal case,
the same interval counts can be used
as fiber bounds. The set \(X\) is
the unique largest orbit of \(D\)
in the natural action, so
\(N_T(D)/D\) is the corresponding
normalizer quotient in \(S_{m-|X|}\).
For complement size two it has
order at most two, and for complement
size at most one it is trivial.
For complement size three those
quotients are trivial, \(C_2\), or
\(S_3\). Their orders and automorphism
orders use only 2 and 3. The index
contains 2 when \(k\ge2\) and both
2 and 3 when \(k=3\), so the
unique-fiber criterion applies.
Multiplying the cyclic comparison
of the factor index by the inductive
quotient comparison preserves all
marked weights and excludes this
alternating-group orbit case.

### Allowing permutations of the small complementary set

The preceding alternating-group comparison
also applies when \(H_1<A_m\), \(m\ge8\),
merely contains \(A_S\) for some \(S\)
with \(|S|\ge m-3\).
Apply the overgroup description first
to \(H_1\) itself, replacing \(S\) by
the union of its \(H_1\)-translates.
Now \(H_1\) is the inverse image of
a subgroup \(Q\le S_k\) in the setwise
stabilizer of \(S\), where \(k=m-|S|\le3\).
The case \(Q=1\) is the pointwise case
already handled. For other \(Q\), an
overgroup with large orbit \(X\supseteq S\)
is possible only when \(X\setminus S\)
is a union of \(Q\)-orbits, and its
quotient on the remaining complement
must contain the induced \(Q\)-action.

For \(k=2\) the only nontrivial choice
is \(Q=S_2\). Its complement is
transitive, so it admits just the
original subgroup and the full group.
For \(k=3\) the counts are:
- \(Q=C_2\): two overgroups with
  \(X=S\), one when absorbing its
  fixed point, one when absorbing its
  two-point orbit, and the full group.
- \(Q=C_3\): two overgroups with
  \(X=S\), and the full group.
- \(Q=S_3\): the original subgroup
  and the full group.

For \(k=3\), the actual index is
\(m(m-1)(m-2)/|Q|\).
In the \(C_2\) case this is squarefree
only if the two outer factors are odd,
since if they are even their product
remains divisible by four after division
by two. The middle even factor must
then be divisible by 2 exactly once
or twice. If it is divisible
by 2 exactly once, its odd part is
greater than one, giving three distinct
odd primes in the index. If its
\(2\)-part is four, the two odd outer
factors supply two distinct odd primes
and the index still has a factor two.
Either way the cyclic comparison has
at least eight subgroups. For \(C_3\),
the only division is by three, so
the outer factors must again be odd.
The even middle factor is at least ten
and has an odd prime divisor. Before
division by three the product hence has
at least four prime divisors, and
after division it has at least three.
For the maximal cases the cyclic
comparison needs only two subgroups.

All the overgroup normalizer kernels
are trivial except for the original
\(Q=C_3\) case, where the kernel is
\(C_2\). This follows by taking the
normalizer quotient of the induced
subgroup in the symmetric group on
the complement of the unique large
orbit. In particular for \(Q=C_2\)
absorbing its fixed point leaves the
full \(S_2\) action on the remaining
pair. When \(Q=C_3\) the index is
even, so the unique-fiber argument
also applies. Thus the same cyclic
comparisons handle these active orbit
factors in a proper minimal normal
subgroup.

### Primitive stabilizers in the natural alternating action

A proper subgroup \(H_1<A_m\) of squarefree
index which is primitive on the natural
\(m\)-point set is maximal in \(A_m\).
For \(m\ge42\) such a subgroup cannot
exist. Indeed the squarefree index
divides the primorial \(\prod_{p\le m}p\),
which is at most \(4^m\).
For this bound, when \(m=2k\) the primes
in \((k,2k]\) divide \(\binom{2k}{k}\);
when \(m=2k+1\) those in
\((k+1,2k+1]\) divide \(\binom{2k+1}{k}\).
Use induction, bounding the even binomial
coefficient by \(2^{2k}\) and the odd
one by \(2^{2k}\) as well, since the
two equal central coefficients occur
in the sum \(2^{2k+1}\).
It follows that \(|H_1|\ge m!/(2\cdot4^m)\).
But Praeger and Saxl's primitive order
bound gives \(|H_1|\le4^m\) for a
proper primitive subgroup not containing
\(A_m\). This contradicts
\(m!>2\cdot16^m\), verified at \(m=42\)
and then increasing in ratio at each step.
[Primitive order bound and attribution](https://www.renyi.hu/~maroti/primitive.pdf#page=1)

For \(5\le m\le41\) the
[GAP check](problems/mo-242299/check_primitive_alternating.g)
enumerates the primitive groups in their
natural degree, retains only proper
subgroups of the alternating group,
and tests the index. The resulting
pairs \((m,[A_m:H_1])\) are
\((5,6),(6,6),(7,15),(8,15)\).
Every proper nontrivial divisor of
the index is below \(m\).
A proper subgroup of \(A_m\) cannot
have index in \([2,m-1]\), since its
coset action would embed the simple
group \(A_m\) in a symmetric group
of order at most \((m-1)!<|A_m|\).
Thus every listed stabilizer is
maximal. The ambient comparison is
immediate and the proper minimal-normal
orbit cases are excluded by the existing
maximal-stabilizer argument.

### Squarefree-index restrictions on natural imprimitive stabilizers

A transitive imprimitive \(H_1<A_m\)
preserves \(b\ge2\) blocks of size \(a\ge2\),
with \(m=ab\). The stabilizer of the
partition in \(A_m\) has index
\[
  I(a,b)=\frac{(ab)!}{(a!)^b b!}.
\]
This is the same index as in \(S_m\)
because the symmetric partition stabilizer
contains an odd permutation.
Squarefreeness of \([A_m:H_1]\) forces
squarefreeness of \(I(a,b)\).

For prime \(p\), write \(s_p(x)\) for
the base-\(p\) digit sum. The factorial
valuation formula gives
\[
 v_p(I(a,b))=
 \frac{b(s_p(a)-1)+s_p(b)-s_p(ab)}{p-1}
 \ \ge\
 \frac{(s_p(a)-1)(b-s_p(b))}{p-1}.
\]
The inequality follows by expanding the
product of the two digit expansions:
carrying can only decrease the digit sum.

At \(p=2\), if \(a\) is not a power of
two, then \(b\le3\), since for \(b\ge4\)
one has \(b-s_2(b)\ge3\).
Also \(s_2(a)=2\), since already
\(b-s_2(b)\ge1\) for \(b\ge2\).
For \(b=2\) the exact valuation is
\(s_2(a)-1\), so any surviving size
is a power of two or a sum of two
distinct powers of two.

If \(a\) is a power of two and \(b\ge3\),
use \(p=3\). One has \(s_3(a)\ge2\)
and \(b-s_3(b)\ge4\) for \(b\ge6\),
so \(b\le5\). For \(b=3,4,5\),
the bound forces \(s_3(a)=2\).
Writing \(a=3^u+3^v\) with \(u\ge v\)
gives \(v=0\) since \(a\) is a power
of two. Reducing \(3^u+1\) modulo
eight gives \(a=2\) or \(4\).
The six resulting partition indices
are \(15,105,945\) for \(a=2\) and
\(5775,2627625,2546168625\) for \(a=4\).
Only \((a,b)=(2,3),(2,4)\) have
squarefree partition index.

It remains to consider \(b=3\) and
\(s_2(a)=2\). The exact binary formula
requires \(s_2(3a)=4\), so the two
nonzero binary digits of \(a\) are
not adjacent. The ternary formula
for \(b=3\) gives \(v_3(I(a,3))=s_3(a)-1\),
so \(s_3(a)\le2\). If \(a\) is odd,
this means \(a=3^u=2^k+1\).
For \(k\ge3\), reduction modulo eight
makes \(u\) even, and factoring
\(3^u-1\) as two powers of two
differing by two gives \(a=9\).
The only smaller possibility is \(a=3\).
Neither works: \(I(3,3)=280\) and
\(I(9,3)\) is divisible by \(5^2\).
If \(a\) is even, it is a sum of
two powers of three. Such a sum
has \(2\)-valuation at most two,
as seen modulo eight. This bounds
the smaller of the two binary
exponents by two in the surviving
three-block case.

### All squarefree intervals in alternating degrees six through eight

The [exact GAP check](problems/mo-242299/check_small_psl2.g)
also enumerates the squarefree-index stabilizers
in \(A_6,A_7,A_8\). In each simple ambient group
the cyclic comparison of order the index
suffices for every interval. For active factors
in proper minimal normal subgroups, each class
either has a sum of fiber caps no larger than
the cyclic subgroup count, or meets the
normalizer-cover inequality. In particular
this clears the imprimitive matching cases
\((a,b)=(2,3),(2,4)\), including proper
subgroups of the partition stabilizers.
Together with the small \(\operatorname{PSL}_2\)
checks for \(A_5\), all alternating degrees
through eight are covered.

### The remaining natural imprimitive alternating stabilizers are maximal

For \(b=2\) or \(3\), the partition
index \(I(a,b)\) is a multiple of
\(\binom{2a}{a}\) divided by \(2\) or \(6\),
respectively. Indeed the numerators
before those divisions are
\(\binom{2a}{a}\) and
\(\binom{3a}{a}\binom{2a}{a}\).
Granville and Ramaré's Theorem 1*
gives a squared prime of size at least
\(\sqrt{a/5}>20\) dividing
\(\binom{2a}{a}\) for \(a\ge2082\).
It survives either division.
[Granville and Ramaré, Theorem 1*](https://dms.umontreal.ca/~andrew/PDF/ramare.pdf#page=2)

Below the cutoff the
[exact valuation check](problems/mo-242299/check_block_indices.py)
leaves only \(a=2,3,4,6,9,10,12,36\)
for \(b=2\) and \(a=2\) for \(b=3\).
Degrees through eight are already
covered, as is the four-block matching.
Each remaining \(a\) has two nonzero
binary digits, so \(I(a,2)\) is even.

Let \(W<A_{2a}\) be the stabilizer
of the two blocks and let \(B\) be
its subgroup fixing both blocks
setwise. Thus
\(B=(S_a\times S_a)\cap A_{2a}\)
and \(W/B=C_2\).
A transitive \(H_1\le W\) surjects
onto \(W/B\). With \(H_0=H_1\cap B\),
one has \([W:H_1]=[B:H_0]\).
This index is odd and squarefree,
since \([A_{2a}:W]=I(a,2)\) is
even. The projections of \(H_0\)
in the two \(S_a\) factors have
the same index \(j\), as a block
exchange from \(H_1\) conjugates
them. Then \(j^2\) divides
\([S_a\times S_a:H_0]=2[B:H_0]\),
which is squarefree. Therefore
\(j=1\) and both projections are
surjective.

The direct-product subgroup
correspondence now gives
\([S_a\times S_a:H_0]=|Q|\) for a
common quotient \(Q\) of the two
symmetric groups. For \(a\ge6\)
their only quotients are \(1,C_2,S_a\),
from the simplicity of \(A_a\)
and its trivial centralizer in \(S_a\).
The index is even and squarefree,
so \(Q=C_2\). Thus \([B:H_0]=1\)
and \(H_1=W\).

Finally \(W\) is maximal. An
overgroup with an element moving
the partition contains \(A_S\) and
\(A_{gS}\) for an old block \(S\)
and a mixed image \(gS\). Choose
the old block with intersection at
least two, so their alternating
groups generate the alternating
group on the union. That union
contains the whole old block and
at least one point of the other
one. Conjugate using the alternating
group on the other block to obtain
a union with at least two such
points, then apply the same
two-point intersection argument to
join the full other block. The
overgroup is \(A_{2a}\).
This settles the natural transitive
imprimitive stabilizers both in
ambient alternating groups and on
proper minimal-normal orbits.

### Two full alternating actions on the natural orbits

Let \(H_1<A_m\) preserve two complementary
sets \(S,T\) of sizes \(a,b\ge3\), and
suppose it contains \(A_S\times A_T\).
If \(a\ne b\), the only proper
overgroups of this base are the base
itself and \(B=(S_a\times S_b)\cap A_m\).
Indeed an element outside \(B\) has a
mixed image of the larger block.
Its alternating group meets one of
the original alternating supports
in at least two points and also
contains a point from the other block.
The two-point generation argument
gives the alternating group on their
union. Conjugate using the alternating
group on the other block if needed,
to put at least two points of that
block in the union, and then join
the whole block by the same argument.
An overgroup containing such an
element is therefore \(A_m\).
The groups inside \(B\) are the
base and \(B\) because the quotient
has order two.

If \(a=b\), the base has index
\(2\binom{2a}{a}\), divisible by
four, so a squarefree-index \(H_1\)
preserving both blocks must be
\(B\). Then its index is
\(\binom{2a}{a}\). For \(a>4\)
this is not squarefree by Granville
and Ramaré's Theorem 1; the smaller
degrees were checked above.
[Central binomial squarefreeness, Theorem 1](https://dms.umontreal.ca/~andrew/PDF/ramare.pdf#page=1)

In the unequal case the interval is
either the two-element maximal interval
or a three-element chain. The cyclic
comparison suffices since a chain
with an intermediate subgroup forces
two index primes. For the base case,
its normalizer in \(A_m\) is \(B\),
as the two natural orbits have
different sizes, so the kernel
quotient has order two. This prime
divides the orbit index. The other
proper overgroup is self-normalizing.
Thus the unique-fiber argument also
settles these stabilizers in a proper
minimal-normal orbit.

### One fixed point and one large natural orbit

Let \(H_1<A_m\), \(m\ge10\), have precisely
one fixed point and be transitive on the
other \(m-1\) letters. If its index is
squarefree, its index inside the point
stabilizer \(A_{m-1}\) is also squarefree.
By the primitive and imprimitive
transitive-stabilizer results, either
\(H_1=A_{m-1}\), or \(m-1=2a\) and
\(H_1\) is the maximal two-block
stabilizer inside \(A_{2a}\), with
\(a\in\{6,9,10,12,36\}\).

In the latter case \(m=2a+1\) is odd.
Any overgroup that moves the fixed
point is transitive on all \(m\) letters,
since it contains the other orbit of
\(H_1\). Its index is still squarefree.
There is no proper naturally transitive
subgroup of squarefree index in odd
degree \(m\ge13\), by the preceding
classification. Thus the entire
interval is the chain
\[
  H_1 < A_{m-1} < A_m.
\]
The two proper terms are self-normalizing
in \(A_m\): a normalizer fixes the
unique fixed point, and the lower
term is maximal in the simple point
stabilizer. Hence both the ambient
cyclic comparison and the orbit
unique-fiber comparison apply. Testing
the squarefree condition on the
product \((2a+1)I(a,2)\) excludes
just \(a=12\) from this list, since
\(2a+1=25\) there; the other four
products are squarefree.

### Three alternating orbit factors with distinct component sizes

Suppose \(H_1<A_m\) preserves three
natural blocks \(S_1,S_2,S_3\) of
sizes \(a_1,a_2,a_3\ge3\), and
contains the product of their
alternating groups. Assume no two
disjoint nonempty collections of
these blocks have equal total size.
This says the \(a_i\) are distinct
and none is the sum of the other two.

For any overgroup \(D\), consider
the supports \(gS_i\) for \(g\in D\)
and join supports which intersect.
Alternating groups on intersecting
supports of size at least three
generate the alternating group on
their union. For a one-point
intersection, conjugate the second
support by an element of the first
alternating group moving the shared
point. The second support and its
translate meet in at least two
points, so the two-point argument
first joins that extra point and
then joins the entire first support.
Thus \(D\) contains the alternating
group on every component union.
The components are unions of old
blocks and are permuted by \(D\).
The size assumption makes them
individually invariant, so they are
exactly its natural orbits.

For each resulting coarsening the
setwise stabilizer of the components,
modulo their alternating product, is
the group of even parity vectors on
the components. The sign coordinates
of merged blocks are added. On the
original three blocks the parity
quotient is \(C_2^2\), and a
squarefree-index \(H_1\) must have
image of dimension at least one.
If its image is a line, there are
two overgroups with no merge. One
pair merge kills that line and gives
two overgroups, and each other merge
leaves a nontrivial image and gives
one. Including the top this gives
seven overgroups. If the image is
all of \(C_2^2\), the count is five:
one for every coarsening.

The index is a multiple of the
multinomial for the three sizes,
which factors as a product of two
binomial coefficients with both
arguments and complements at least
three. Both coefficients are
composite: for \(2\le k\le n-2\),
\(\binom nk>n\) and it is divisible
by \(n/\gcd(n,k)>1\), by the identity
\(k\binom nk=n\binom{n-1}{k-1}\).
The two composite factors must be
squarefree and coprime. Thus the
cyclic comparison has at least
sixteen subgroups, enough in either
parity case.

The normalizer of each proper
overgroup preserves its natural
orbits since their sizes are
distinct. Its quotient by the
overgroup has order at most two,
as the full component stabilizer
has abelian parity quotient and
the overgroup has squarefree index
in \(A_m\). Any such normalizer
kernel of order two uses a prime
in the factor index. The earlier
unique-fiber comparison therefore
also applies in the proper
minimal-normal orbit case.

### The parity-and-coarsening count for more orbit blocks

The same argument applies to \(t\) natural
blocks of sizes at least three, with no two
disjoint nonempty collections of equal total
size, when the stabilizer contains the
product of their alternating groups.
Every overgroup corresponds to a coarsening
and a subgroup of its even parity quotient.
Write \(B_t\) for the \(t\)-th Bell number.
Squarefreeness implies that the original
stabilizer's parity image is either full
or a hyperplane. A full parity image gives
exactly \(B_t\) overgroups, one per
coarsening.

In the hyperplane case write its defining
linear functional as the sum of sign
coordinates on a nonempty proper subset
of the original blocks. On the even
parity space its complementary subset
defines the same functional.
For a coarsening, the image of the
hyperplane is again a hyperplane if
and only if the defining functional
is pulled back from the coarser parity
space. This occurs exactly when each
merged block is on one side of that
cut. Every such coarsening offers two
overgroups and every other one offers
one. The count is therefore
\[
  B_t+B_iB_{t-i},
\]
where \(i\) is the size of one side
of the cut. In particular it is at
most \(B_t+B_{t-1}\). For the latter
bound, combine a partition on each
side by merging the blocks of two
distinguished points, one per side,
and then discard the second point.
Intersect with each side to recover
the original partitions, putting
the discarded point back in the
block marked by the first point.

The index is the multinomial for
the original sizes, multiplied by
two in the hyperplane case. The
multinomial is a product of \(t-1\)
composite binomial coefficients by
the same argument as for three blocks.
They are squarefree and pairwise
coprime. The cyclic group therefore
has at least \(4^{t-1}\) subgroups,
or \(2\cdot 4^{t-1}\) in the hyperplane
case. The Bell numbers, computed
from \(B_{t+1}=\sum_{j=0}^t\binom tj B_j\),
give the desired bounds through
\(t=11\) for full parity and through
\(t=12\) for a hyperplane. For
example \(B_{11}=678570<4^{10}\)
and \(B_{12}+B_{11}=4892167<
2\cdot4^{11}\).
As before the normalizer kernels
have order at most two and any
nontrivial one uses a prime in the
orbit index, so these counts also
give the proper minimal-normal
orbit comparisons.

### Large distinct-sum orbit partitions also satisfy the cyclic bound

There is no upper limit on the block count
in the distinct-sum family above.
For \(t\ge12\), the \(2^t\) subset sums
are all distinct, so the total size
satisfies \(m\ge2^t-1\).
There is a union of blocks of size \(k\)
with \(2^{t-2}\le k\le m/2\).
If the largest block has size at least
\(m/2\), use all the others, whose
\(2^{t-1}\) distinct sums give total
size at least \(2^{t-1}-1\).
Otherwise add blocks until their union
first reaches \(m/4\). It has size at
most \(3m/4\); choose that union or its
complement to get the claimed range.

The binomial coefficient \(\binom mk\)
divides the orbit index, by grouping
the multinomial factors on the two
sides of this union. All its primes
are at most \(m\), and it is squarefree.
Hence the number of primes in the
orbit index is at least
\[
  \log_m \binom mk
   \ \ge\ k\,\frac{\log_2(m/k)}{\log_2 m}
   \ \ge\ \frac{k}{\log_2(2k)}
   \ \ge\ \frac{2^{t-2}}{t-1}.
\]
The first binomial bound follows by
comparing each ratio \((m-i)/(k-i)\)
to \(m/k\); the next inequality uses
\(m\ge2k\). The last follows from
monotonicity of \(k/\log_2(2k)\)
for \(k\ge2\).

For \(t\ge12\), \(2^{t-2}\ge t^3/2\),
by checking \(t=12\) and comparing
the successive ratios. Thus the
prime bound exceeds \(1+t\log_2t\),
using \(\log_2 t\le t/2\).
The cyclic comparison consequently
has more than \(2t^t\) subgroups,
whereas the number of coarsenings
is at most \(t^t\) and each gives
at most two overgroups. This covers
the large block counts for both
parity choices and uses the same
unique-fiber argument for the
proper minimal-normal case.

### Every squarefree normalizer kernel has a finite fiber cap

The abelian averaging bound extends to a
solvable normalizer kernel \(A\). More
generally suppose an extension with
kernel \(A\) and quotient \(J\) has at
least one complement containing a fixed
subgroup lifting \(J_0\le J\), with
\([J:J_0]\) coprime to \(|A|\).
Then the number of such complements
is at most \(|A|\).

Induct on the derived length of \(A\).
For a nonabelian solvable \(A\), let
\(C\) be its last nontrivial derived
subgroup. It is characteristic abelian,
so quotienting the extension by \(C\)
projects the desired complements to
relative complements for \(A/C\),
with the same \(J,J_0\).
Induction bounds the number of images
by \(|A/C|\).
For any fixed image, restrict to its
full preimage in the original extension.
There the kernel is \(C\), and all
the complements in the fiber contain
the original fixed lift of \(J_0\).
Abelian averaging bounds their number
by \(|C|\). Multiplying gives the claim.

In the squarefree interval problem,
\(A=N_N(D)/D\) has squarefree order
dividing the orbit index. In particular
it is solvable: its Sylow subgroup
for the smallest prime \(p\) has
order \(p\), so its normalizer acts
trivially on it because the automorphism
order \(p-1\) is coprime to the group
order. Burnside's normal complement
theorem and induction on the order
give solvability. [Normal complement theorem](https://dml.cz/bitstream/handle/10338.dmlcz/144433/CzechMathJ_65-2015-3_2.pdf#page=2)

Thus each fixed quotient overgroup
\(J\) has at most
\(\sum_{L\le D\le N}[N_N(D):D]\)
preimages. This sum can be reduced
where the unique-fiber criterion
applies, and the same induction
allows layerwise use of the sharper
bound. Any group of order \([N:L]\)
with at least the resulting number
of subgroups can be multiplied by
the inductive quotient comparison,
preserving all marked weights.

### The distinct-size restriction can be removed for three orbit blocks

Let \(H_1<A_m\) have three natural
orbits of sizes \(a,b,c\ge3\), and
contain the alternating product on
those orbits. The squarefree comparison
holds without a distinct-sum assumption.

First, the largest size cannot be
the sum of the other two. If \(c=a+b\),
the multinomial part of the index
contains
\(\binom{2c}{c}\binom ca\).
The central coefficient has
\(2\)-valuation \(s_2(c)\). If that
valuation is one, \(c\) is a power
of two and every interior coefficient
\(\binom ca\) is even, by
\((1+X)^c=1+X^c\) over \(\mathbb F_2\).
Thus the multinomial is divisible
by four in either case.
All three sizes cannot be equal
either: the unordered three-block
partition index would divide
\([A_m:H_1]\), while the exact
three-block check gives only block
size two.

The only new case is then \(a=b\ne c\).
Let \(B\) preserve the three blocks
individually and let \(W\) also allow
interchanging the equal pair.
Here \(W/B=C_2\), and \(B\) modulo
the alternating product is \(C_2^2\).
Since \(H_1\le B\le W\) and its
index is squarefree, \([W:H_1]\)
cannot be divisible by four. This
forces \(H_1=B\).

Apply the intersecting-support
construction above to an overgroup
\(D\). With no merge, the group can
only be \(B\) or \(W\). For any
pair merge, the two resulting
component sizes are distinct,
since one size was never the
sum of the other two. The image
of the full three-block parity
space in the two-component parity
space is full. Thus each pair merge
gives exactly the full setwise
stabilizer of the merged components,
and there is one top group.
The six resulting overgroups fit
the cyclic comparison, since the
multinomial still contributes at
least four different prime divisors.

The normalizer of \(B\) is \(W\),
with kernel of order two. The
pair-merge groups are maximal
stabilizers of unequal sets and
are self-normalizing. Finally
\(W\) is self-normalizing:
its two natural orbits are the
union of the equal blocks and
the third block, of different
sizes. A normalizer must preserve
them. The only possible overgroup
of \(W\) preserving these orbits
is the full pair-merge group.
Its alternating group on the
union does not normalize \(W\),
since its intersection with \(W\)
is a nontrivial proper two-block
stabilizer, which cannot be normal
in that simple alternating group.
The normalizer kernels therefore
satisfy the unique-fiber criterion
also in the proper minimal-normal
orbit comparison.

### Large natural orbits contain their full alternating factors

Let \(H_1<A_m\) have squarefree index.
On each natural orbit of size \(d\), its
projection \(P\le S_d\) has index dividing
\([S_m:H_1]\), because the projection
is taken from the product of the
symmetric groups of all the orbits.
Thus \([S_d:P]\) has no repeated odd
prime and has \(2\)-valuation at most
two. If \(d>72\), then \(P\)
contains \(A_d\).

For the primitive case, the index is
at most \(2\cdot4^d\), and the previous
primitive order bound excludes
\(P\not\ge A_d\) as soon as \(d\ge42\).

For a transitive imprimitive \(P\), one
can impose squarefreeness directly on
the partition index \(I(a,b)\), including
at the prime two. Refine the stabilizer
of the natural orbits in \(S_m\) by
requiring preservation of the chosen
system of blocks on this orbit. The
resulting subgroup \(D\) contains an
odd transposition inside one block.
Therefore
\[
  [S_m:D]=[A_m:D\cap A_m]\mid[A_m:H_1].
\]
The left index is the natural-orbit
multinomial times \(I(a,b)\). The same
argument can impose block systems
on several different orbits at once,
so their partition indices must be
pairwise coprime and coprime to the
natural-orbit multinomial.

The earlier binary and ternary bounds,
the odd-square cutoff from Granville and
Ramaré, and the \(v_2\le1\) row of the
[valuation check](problems/mo-242299/check_block_indices.py)
now give maximum degree \(72=2\cdot36\).
The cutoff is sharp: the two-block
wreath stabilizer with block sizes
\(36,36\), intersected with \(A_{73}\)
and fixing the last point, has index
\(73I(36,2)\). The factor \(I(36,2)\)
is squarefree by the same valuation
check and only has primes at most
\(72\). Its natural orbit of size \(72\)
does not contain \(A_{72}\).

Moreover, \(H_1\) contains the direct
product of the individual alternating
factors on all of its natural orbits
of size greater than \(72\).
To see this, project \(H_1\) to those
large orbits, then intersect its image
with the product of their alternating
groups. The intersection is subdirect:
the image of the commutator group
already projects onto every alternating
factor. A subdirect product of
nonabelian simple groups is a product
of diagonals on blocks of isomorphic
factors, by the two-factor subgroup
correspondence and induction.
A nontrivial diagonal would make the
index in the alternating product
divisible by the order of its simple
factor, in particular by \(3^2\).
But that index divides the index of
the original projection in the
product of symmetric groups, a divisor
of \([S_m:H_1]\). Thus the intersection
is the full alternating product.

Finally take the preimage in \(H_1\)
of that alternating product. In
its two projections, onto large
orbits and onto the product of the
small-orbit groups, no nontrivial
common quotient is possible.
Every simple factor of a nontrivial
quotient on the large side is one
of the \(A_d\)'s with \(d>72\).
On the small side the composition
factors of a subgroup of a symmetric
product have orders bounded by the
largest factorial of a small degree,
by induction on the coordinate
projections and their kernels.
That bound is strictly less than
\(|A_d|\). The direct-product
subgroup correspondence now gives
the claimed alternating factors
inside \(H_1\) itself.

### One dominant alternating orbit reduces the interval to complement actions

Let the squarefree-index subgroup \(H_1<A_m\) have a natural
orbit \(S\) of size \(d>72\), with complement \(C\) of size
\(k<d\). Write \(P\le S_C\) for the projection of \(H_1\).
The large-orbit result gives \(A_S\le H_1\). The stabilizer
of \(S\) in \(A_m\), modulo \(A_S\), is \(S_C\): any
permutation on \(C\) can be balanced by the corresponding
sign on \(S\). Thus \(H_1\) is the inverse image of \(P\), and
\[
  [A_m:H_1]=\binom{m}{k}[S_C:P].
\]

For each union \(R\) of natural \(P\)-orbits in \(C\), let
\(P_R\) be the projection to \(R\). There is an exact
bijection between the overgroups of \(H_1\) whose orbit
containing \(S\) is the complement of \(R\), and the
overgroups of \(P_R\) in \(S_R\). Indeed, that orbit has
size greater than \(72\), and each overgroup \(D\) has
squarefree index as well. Hence \(D\) contains the full
alternating group on the orbit. Modulo that alternating
group, its stabilizer is \(S_R\), and the inclusion of
\(H_1\) becomes the inclusion of \(P_R\). Conversely, the
preimage of any overgroup of \(P_R\) has the prescribed
orbit because it contains that alternating factor.
For \(R=\varnothing\) the term is one, from \(D=A_m\).
Thus the number in the interval is
\[
  \sum_{\substack{R\subseteq C\\R\ {\rm a\ union\ of}\ P\text{-orbits}}}
      |[P_R,S_R]|.
\]
For \(D\) corresponding to \(Q\le S_R\), the normalizer
quotient is \(N_{A_m}(D)/D\cong N_{S_R}(Q)/Q\). A normalizer
preserves the unique largest \(D\)-orbit, since it is
larger than the entire original complement. The quotient
by its alternating factor then takes normalizers to
normalizers of the corresponding subgroup of \(S_R\).

In particular, suppose the squarefree cyclic bound holds
in each smaller interval \([P_R,S_R]\). These indices all
divide \(b=[S_C:P]\), by factoring through the stabilizer
of \(R\) in \(S_C\) and projecting. If \(P\) has \(t\)
natural orbits, the displayed sum is at most \(2^t\tau(b)\).
It follows that the cyclic bound holds for \([H_1,A_m]\)
whenever \(\binom{m}{k}\) has at least \(t\) distinct prime
factors. For a transitive nonempty complement one prime
already suffices, and the sum consists just of \(1+|[P,S_C]|\).

For fixed \(k\ge1\) the prime requirement holds whenever
\(m-k+1>k!\) and \(\binom{m}{k}\) is squarefree.
Distribute the prime factors of \(k!\), with multiplicity,
among the \(k\) numerator terms \(m-k+1,\ldots,m\),
using divisors of each term. This is possible since their
product is divisible by \(k!\). The divisor removed from
any one term is at most \(k!\), so all \(k\) terms left
are greater than one. They multiply to the squarefree
binomial coefficient and hence are pairwise coprime.
This supplies at least \(k\ge t\) distinct primes.

For complements of size at most four, the two exceptional
small symmetric intervals need the weighted correction below.
The factorial inequality holds since the orbit has \(d>72\).

### The cyclic comparison when all natural orbits are large

Assume every natural orbit of \(H_1<A_m\) has size greater
than \(72\), with \([A_m:H_1]\) squarefree. Any overgroup
\(D\) has orbits that coarsen those of \(H_1\) and thus also
has full alternating factors on all its orbits. Consequently
the parity-and-coarsening calculation applies to every
coarsening, including ones whose component sizes coincide.
The overgroup count is \(B_t\) for full parity, and
\(B_t+B_iB_{t-i}\le B_t+B_{t-1}\) for the hyperplane case,
with the notation above. The same assertion holds if the
original orbit sizes are merely at least \(37\), provided
\(H_1\) already contains the full alternating factors:
any merged orbit then has size greater than \(72\), and
any unmerged factor is inherited from \(H_1\).

Write the \(t\) original sizes as \(a_1,\ldots,a_t\) and
let \(M=m!/\prod_i a_i!\). Since \(M\) is squarefree,
the binary valuation identity gives
\[
  \sum_i s_2(a_i)-s_2(m)=v_2(M)\le1 .
\]
This difference counts the total carries, with multiplicity,
when all \(a_i\) are added in base two. Indeed if a column
has raw sum \(r_j\), incoming carry \(c_j\), and output
digit \(b_j\), then \(r_j+c_j=b_j+2c_{j+1}\). Summing
over columns proves the claim. It follows that all but
possibly one bit position occur in at most one \(a_i\),
and that the exceptional position occurs at most three
times. Removing at most two of the blocks therefore
leaves sizes with disjoint binary supports, whose subset
sums are distinct. In particular \(m\ge2^{t-2}-1\).

For \(t\ge12\), there is a union of blocks with size
\(2^{t-4}\le k\le m/2\). If a largest block has size at
least \(m/2\), use its complement, which still contains
at least \(t-3\) blocks with disjoint binary supports and
therefore has size at least \(2^{t-3}-1\). Otherwise add
blocks up to the first sum at least \(m/4\). The sum is
at most \(3m/4\); choose that union or its complement to
get an integer size of at least \(m/4\) and at most
\(m/2\). The binomial coefficient for this union divides
\(M\). As in the distinct-sum estimate,
\[
  \omega(M)\ge\log_m\binom{m}{k}
    \ge\frac{k}{\log_2(2k)}
    \ge\frac{2^{t-4}}{t-3}.
\]
For \(t=12\) this exceeds \(\log_2(B_{12}+B_{11})\).
For \(t=13,14\) the bound exceeds \(1+t\log_2t\), using
\(\log_2 13<19/5\) and \(\log_2 14<4\). For \(t\ge15\),
\(2^{t-4}\ge t^3/2\) by induction, so the same inequality
follows from \(\log_2 t\le t/2\).
Thus the cyclic count is at least the overgroup count
for \(t\ge12\). For \(2\le t\le11\), use the \(t-1\)
composite binomial factors of \(M\) as in the
parity-and-coarsening calculation, and
\(B_t+B_{t-1}\le4^{t-1}\). The case \(t=1\) is immediate.
There is no distinct-subset-sum hypothesis in this family.

The normalizer quotient of each overgroup also has order
at most two. The coarsened multinomial is squarefree and
cannot have two disjoint pairs of equal sizes because that
would give two factors of two. Three equal sizes are
excluded by the three-block valuation check, since imposing
the corresponding unordered block system gives a partition
index \(I(a,3)\) with \(a\ge37\) dividing the squarefree
index. Thus permutations of equal-sized orbits contribute
at most a factor of two. If the overgroup has a parity
defect, its coarsened multinomial is odd and there are no
equal sizes, leaving only the factor of two from parity.

### Mixed large and small orbits reduce to complement intervals and one sign constraint

Suppose \(H_1<A_m\) has squarefree index, with \(t\ge1\)
natural orbits of size greater than \(72\) and \(s\) other
orbits. Let \(C\) be the union of the latter, of size \(k>0\),
and \(P_C\le S_C\) the projection of \(H_1\).
Write
\[
  M_*=\frac{m!}{k!\prod_{i=1}^t a_i!},\qquad
  b=[S_C:P_C].
\]
The stabilizer of the large orbits individually and of \(C\)
setwise has index \(M_*\) in \(A_m\). Modulo the product of
the large alternating factors, it is \(E_0\times S_C\)
with \(E_0=C_2^{t-1}\), using one large sign coordinate
to balance the sign on \(C\). If \(L_0\) is the image of
\(H_1\) in this quotient, put
\(\epsilon=[E_0:E_0\cap L_0]\). Then
\([A_m:H_1]=M_*b\epsilon\) and \(\epsilon=1\) or \(2\).

An overgroup determines a partition of the \(t\) large
orbits and assigns each small orbit either to one part
or to the leftover set \(R\). Every component containing
a large orbit then has size greater than \(72\) and
contributes its entire alternating factor. If there are
\(u\) such components, the stabilizer of these components
and of \(R\), modulo their alternating factors, is
\(E\times S_R\) with \(E=C_2^{u-1}\). For this configuration
the overgroups correspond exactly to subgroups containing
the image \(L\) of \(H_1\) in this quotient. The projection
of \(L\) to \(S_R\) is \(P_R\), the restriction of \(P_C\).
Compression of the original large sign coordinates onto
the merged components maps \(E_0\) onto \(E\). It sends
\(E_0\cap L_0\) into \(E\cap L\), so
\(\epsilon_R=[E:E\cap L]\) divides \(\epsilon\).

If \(\epsilon_R=1\), the subgroups above \(L\) are
in bijection with \([P_R,S_R]\). If \(\epsilon_R=2\),
quotient by \(E\cap L\). The image of \(L\) in
\(C_2\times S_R\) is a graph of a sign homomorphism on
\(P_R\). For each \(Q\in[P_R,S_R]\), there is one overgroup
containing the central \(C_2\), and there is an additional
one precisely when that homomorphism extends to \(Q\).
Such an extension is unique if it exists. In fact
\([S_R:P_R]\) is odd, because \(2[S_R:P_R]\) is the
index above the graph and divides the squarefree global
index. Two distinct extensions would differ by a nonzero
sign map trivial on \(P_R\), which would force
\([Q:P_R]\) even. This gives an exact per-configuration
description and the uniform bound
\(\epsilon\,|[P_R,S_R]|\).

Assume all the smaller intervals \([P_R,S_R]\) have the
squarefree cyclic bound. Their indices divide \(b\), so
the total count is at most \(\epsilon\,\tau(b)B_{t+s}\).
Indeed each configuration gives a partition of the
\(t+s\) original orbits, leaving the unassigned small
orbits as singletons. This is an injection because one
can read each attachment from the part containing a large
orbit. Consequently \(\tau(M_*)\ge B_{t+s}\) suffices for
the desired count.

For \(t\ge2\) and \(s\le4\) this last inequality always
holds. First group the \(t\) large orbits one at a time,
then insert \(C\). Each of the \(t-1\) large-orbit
binomial factors is squarefree and has smaller parameter
at least \(73\), so the logarithmic prime estimate above
gives at least \(11\) distinct prime factors
(\(73/\log_2(146)>10\)). The last binomial supplies at
least one, and the factors are pairwise coprime. The
Bell recurrence verifies \(B_{t+4}\le2^{11(t-1)+1}\)
for \(2\le t\le14\). For \(t\ge15\), apply the binary
carry estimate to the \(t+1\) positive sizes
\(a_1,\ldots,a_t,k\). It gives
\[
  \omega(M_*)\ge \frac{2^{t-3}}{t-2}
    >\frac{(t+4)^2}{2}\ge\log_2 B_{t+4}.
\]
The strict inequality holds at \(t=15\), and the ratio
of successive left sides is at least \(26/14\), whereas
that of the quadratic is at most \((20/19)^2\).

This proves the cyclic comparison with up to four small
orbits of arbitrary total size whenever the indicated smaller
symmetric-group intervals satisfy the cyclic bound. The
weighted correction below treats the two exceptions in degree
at most four.

### Complements through degree ten

The [small symmetric interval check](problems/mo-242299/check_small_symmetric.g)
enumerates one bottom subgroup per conjugacy class in each of
\(S_5,\ldots,S_{10}\). It selects the squarefree-index cases and
counts all intermediate subgroups of each representative, including
both endpoints just once. The numbers of checked classes are
\(10,13,32,13,2,4\), respectively. Every count is at most the subgroup
count of the cyclic group of the same index. In degrees
through four there are two exceptions, handled by the weighted
correction below.

Suppose the small complement \(C\) has size \(k\le10\). Its
\(s\) natural orbit sizes have multinomial dividing
\([S_C:P_C]\), so their binary digit sums give
\[
  s\le \sum_{U\text{ a small orbit}}s_2(|U|)\le s_2(k)+1\le4 .
\]
When there are at least two large orbits, the mixed-orbit Bell
bound therefore applies, and the computation covers all its
smaller intervals. For one large orbit use the dominant-orbit
formula. If \(5\le k\le9\), distribute \(k!\) among the numerator
terms for \(\binom mk\) as before. At most two terms can be
cancelled completely, since each is at least \(74\) and
\(9!<74^3\). The nontrivial residual factors are pairwise coprime
by squarefreeness, so there are at least \(k-2\ge s_2(k)+1\ge s\)
distinct primes. This is the prime requirement in the dominant
comparison. If \(k=10\), at most three terms disappear since
\(10!<74^4\), which still leaves enough primes. Together these
arguments prove the cyclic bound for every number of large orbits
when their combined complement has at most ten points.

### The mixed-orbit prime requirement is automatic

The total small complement has bounded size even when \(m\)
is unbounded. Its orbit multinomial divides \(b\), hence
addition of those orbit sizes has at most one binary carry.
Each size is at most \(72\) and uses only the seven bit
positions from \(1\) through \(64\). All but possibly one
position occur at most once, and the exceptional position
at most three times. Thus the number of small orbits is
\(s\le9\), and their combined size satisfies
\(k\le127+2\cdot64=255\).

Use the mixed-orbit reduction, with \(M_*\) the multinomial
of the large sizes and the single size \(k\). For \(t\ge3\),
the factorization with \(t-1\) large-orbit binomials and
one final binomial gives at least \(11(t-1)+1\) primes.
The Bell recurrence verifies \(B_{t+9}\le 2^{11(t-1)+1}\)
for \(3\le t\le14\). For \(t\ge15\), the carry estimate
on the \(t+1\) sizes gives
\[
  \omega(M_*)\ge \frac{2^{t-3}}{t-2}
     >\frac{(t+9)^2}{2}\ge\log_2 B_{t+9}.
\]
The middle inequality holds at \(t=15\) and persists
because the ratio of successive left sides is at least
\(26/14\), whereas the ratio for the quadratic is at most
\((25/24)^2\).

For \(t=2\), the exact number of configurations is
\(3^s+2^s\): the large orbits are either separate or
merged. The first large-orbit binomial supplies at least
\(11\) primes, so after the final binomial the cyclic
count exceeds the configuration count for \(s\le6\).
For \(s\ge7\), removing at most two small orbits gives
disjoint binary supports, hence \(k\ge2^{s-2}-1\ge31\).
The final binomial has smaller parameter at least \(31\)
and supplies at least six primes, by
\(31/\log_2(62)>5\). Thus the cyclic count is at least
\(2^{17}>3^9+2^9\).

For \(t=1\), the requirement is \(s\) distinct primes in
\(\binom{d+k}{k}\), where \(d>72\) is the large size.
If \(k>d\), the prime estimate gives at least \(11\).
If \(1<k\le d\), use \(s\le s_2(k)+1\) and distribute the
denominator \(k!\) among the numerator terms. The finite
integer inequalities
\[
   \max(74,k+1)^{\,k-s_2(k)}>k! \qquad (2\le k\le255)
\]
show that at most \(k-s_2(k)-1\) terms can disappear
entirely, giving at least \(s_2(k)+1\) pairwise coprime
nontrivial residual factors. These inequalities are
checked by a direct loop through the indicated integers.
For \(k=1\) the binomial supplies the one required prime.
The count reduction uses only the specified orbit of
size greater than \(72\); dominance was needed for the
earlier normalizer assertion, and is not required for
this count.

Hence for every squarefree-index alternating stabilizer
with at least one large orbit, the cyclic bound follows
from the bounds for its residual symmetric intervals
in degree at most \(255\), with no separate prime-count
hypothesis.

### Transitive squarefree-index stabilizers in symmetric groups

Let \(P\le S_d\) be transitive and \([S_d:P]\) squarefree.
Suppose first that \(P\) preserves a nontrivial block system.
Its partition index divides \([S_d:P]\), so the binary and
ternary bounds and the valuation check leave, in degrees
greater than eight, only two blocks of size
\(a\in\{6,9,10,12,36\}\). Their partition index \(I(a,2)\)
is even. Let \(W=S_a\wr S_2\) be the partition stabilizer,
\(B=S_a\times S_a\) its base and \(P_0=P\cap B\).
Transitivity gives \([W:P]=[B:P_0]\), an odd squarefree
integer. The projections of \(P_0\) in the two coordinates
have the same index, since a block exchange in \(P\)
conjugates one projection to the other. The square of
that index divides \([B:P_0]\), so both projections
are onto. The direct-product subgroup correspondence
identifies \([B:P_0]\) with the order of a common quotient
of \(S_a\). The only possible odd-order quotient is trivial
for \(a\ge6\), hence \(P=W\).

The group \(W\cap A_{2a}\) is maximal in \(A_{2a}\) by
the alternating block-stabilizer argument above. If a
proper overgroup of \(W\) in \(S_{2a}\) existed, its
intersection with \(A_{2a}\) would strictly contain
\(W\cap A_{2a}\), since both contain odd permutations.
It would then contain \(A_{2a}\) and an odd permutation
and equal \(S_{2a}\). Thus this interval has just two
elements.

For primitive \(P\) containing \(A_d\), the interval
also has at most two elements. Otherwise the earlier
primitive order bound excludes squarefree index for
\(d\ge42\). The
[primitive-group check](problems/mo-242299/check_primitive_alternating.g)
enumerates degrees \(5\) through \(41\) and finds no
squarefree-index primitive subgroup of index greater
than two above degree eight. The exact small check
leaves one exception among transitive stabilizers:
the normal Klein four subgroup of \(S_4\), of index
six and with six overgroups. All other transitive
symmetric intervals have the cyclic bound.

In particular, a complement interval in the mixed
alternating reduction can now be left unchecked only
if its projected stabilizer is intransitive. A single
small complementary orbit always gives the desired
cyclic comparison, regardless of its size.

### Intransitive symmetric stabilizers with no orbit below nine

Let \(H\le S_m\) have squarefree index, with all \(t\) natural
orbit sizes at least nine. If \(S_{a_i}\) is the symmetric
group on the \(i\)-th orbit, write \(P_i\) for the corresponding
projection. The transitive classification above shows that
\(P_i\) is \(S_{a_i}\), \(A_{a_i}\), or one of the two-block
wreath stabilizers of even index. Since the product of the
projection indices divides \([S_m:H]\), at most one
projection is proper.

First suppose there is no wreath projection. The subgroup
\(H\cap\prod_i A_{a_i}\) is subdirect in the alternating
product: the commutator subgroup of \(H\) already projects
onto every alternating factor. A proper subdirect subgroup
would identify isomorphic simple factors along a diagonal,
whose index in the alternating product is divisible by the
order of a factor and hence by \(3^2\). That index divides
\([S_m:H]\), so \(H\) contains \(\prod_i A_{a_i}\).
Its sign image in \(C_2^t\) is either full or has codimension
one.

If there is a wreath projection \(W\), all other projections
are full symmetric groups and the index of \(H\) in
\(W\times\prod_{i\ne j} S_{a_i}\) is odd. Split off a symmetric
coordinate using the direct-product subgroup correspondence.
The common quotient governing its coupling to the remaining
projection has odd order, and \(S_{a_i}\) has no nontrivial
odd-order quotient. Thus the split is direct. Repeating for
each such coordinate shows that \(H\) is exactly the product
\(W\times\prod_{i\ne j}S_{a_i}\).

Now let \(D\) be an overgroup. Its natural orbits form a
coarsening of the original orbit partition. A merged orbit
cannot have a wreath projection for \(D\). It would have
two equal imprimitivity blocks with even partition index.
The merged orbit contains at least one original orbit on
which \(H\) contains the independently supported alternating
factor. That factor fixes the two imprimitivity blocks
setwise and is transitive on its original orbit, so the
original orbit is wholly inside one of the two blocks.
Since all of \(H\) preserves the original orbit, it cannot
exchange the two blocks. Its projection on the merged
orbit would then have index divisible by twice the even
partition index, contradicting squarefreeness.

In the case with no original wreath projection, each \(D\)
therefore contains the alternating product on the coarsened
orbits, again by the subdirect argument. The sign image of
\(H\) compresses to a full space or a hyperplane according
to the coarsening. So each coarsening gives one overgroup
if the original sign image was full, and at most two
otherwise. In the case with one original wreath projection,
every other coarsened orbit contains an independently
supported odd element of \(H\), so its projection is full
symmetric. If the wreath orbit is merged it becomes full
symmetric as well and the independently supported odd
elements give the full coarsened sign image. If the wreath
orbit is unmerged there are two choices there, its original
maximal wreath group or the full symmetric group. For the
former choice, odd-index splitting again excludes coupling
to the other factors. Thus in this case there are
\(B_t+B_{t-1}\) overgroups, the second term counting the
coarsenings that leave the wreath orbit unmerged.

Let \(M=m!/\prod_i a_i!\) be the original orbit multinomial.
The composite-binomial and binary-carry estimates above
give \(\tau(M)\ge B_t\); they use only the positivity of
the sizes for the carry estimate and sizes at least three
for the composite-binomial estimate. The full-sign case
needs just \(B_t\). A sign defect supplies an additional
factor of two in the index, coprime to \(M\), and the wreath
case supplies its nontrivial partition index coprime to
\(M\). Both give cyclic counts at least \(2B_t\).
This proves the cyclic comparison when no natural orbit is
smaller than nine.

### Mixed symmetric intervals reduce to degree at most 31

For a squarefree-index \(H\le S_m\), call its natural orbits
of size at least nine large, and let \(C\) be the union of
the other orbits. Suppose there are \(t\ge1\) large orbits,
and write \(k=|C|>0\), \(s\) for the number of small orbits,
and \(b=[S_C:P_C]\) for the index of the projection of \(H\).
Since the small multinomial divides \(b\), binary carries
give \(s\le\min(k,6,s_2(k)+1)\) and \(k\le31\): there are
four possible bit positions, each occurring at most once
except for one which may occur three times.

If none of the large projections is a wreath group, the
independently supported large alternating factors are in
\(H\). As before, the projection to the large orbits
contains the alternating product by the subdirect argument.
Pull back that product, then apply the direct-product
subgroup correspondence to its two projections onto the
large and small sides. On the small side every composition
factor has order at most \(8!\), by taking successive
coordinate projections in the product of the original
small symmetric groups. Thus it has no common nontrivial
quotient with the large alternating product. If an original
large projection is a wreath group, its index is even and
all other large projections are full symmetric. The wreath
group is generated by involutions (transpositions within the
blocks and a block exchange), so it has no nontrivial
odd-order quotient. The odd-index splitting argument
splits off the wreath group and each other large symmetric
factor, leaving the independent small projection.

For any overgroup choose the partition of the large orbits
into \(u\) components and assign each small orbit to one of
them or to an unassigned set \(R\). Each component
containing an original large alternating factor must have
alternating or symmetric projection: an imprimitive wreath
projection would force that old orbit to lie in one block,
so the original group could not exchange the two blocks
and its index would be divisible by four. In the exceptional
wreath case, a component containing the old wreath orbit
and any other old orbits cannot have a new wreath projection
either. The independent wreath action fixes the other
points in that component, and the independent action on
the rest fixes the old wreath orbit. Neither can exchange
two imprimitivity blocks, which again would force the factor
four. Thus the original wreath projection can only remain
on its unmerged orbit or be replaced by a full symmetric
projection. The independent alternating factors in the
overgroup follow from the same structural argument now
applied to its own natural orbits.

Write \(M_*\) for the multinomial of the \(t\) large sizes
and the single size \(k\). In the case without an original
wreath projection the ambient index is \(M_*b\epsilon\),
where \(\epsilon\in\{1,2\}\) is the missing factor in the
pure large sign coordinates. For a configuration the
quotient stabilizer is \(C_2^u\times S_R\). Compression
of the original large signs onto the components is onto,
so the missing sign factor still divides \(\epsilon\).
The central graph argument from the alternating case
bounds the contributions by \(\epsilon\,|[P_R,S_R]|\).
If the original wreath projection is present, the ambient
index is \(M_*bI(a,2)\). The independent odd elements on
the old large orbits supply the full sign image on every
new symmetric component. Each configuration gives one
interval \([P_R,S_R]\), or two if the old wreath orbit is
unmerged and can also retain its original projection.
This multiplicity is paid for by \(\tau(I(a,2))\ge2\).

Assume the smaller intervals \([P_R,S_R]\) satisfy the
cyclic comparison. A configuration with \(e<s\) small
orbits absorbed into its large components uses at most
\(2^{-e}\tau(b)\) from the small interval. Indeed,
factoring the small index by adding the \(e\) omitted
orbits to the nonempty set \(R\), one at a time, shows that
\(b/[S_R:P_R]\) is divisible by the product of the \(e\)
nontrivial binomial factors. These are pairwise coprime
by squarefreeness. When \(e=s\), start with one small orbit
instead, giving the bound \(2^{-(s-1)}\tau(b)\).
For a partition into \(u\) large components, summing over
all possible assignments yields the normalized weight
\[
  (1+u/2)^s+(u/2)^s.
\]
The second term supplies the extra factor for \(R\) empty.
Thus it is enough that \(\tau(M_*)\) dominate the sum of
these weights over partitions of the \(t\) large orbits.

Each of the \(t-1\) successive large binomial factors of
\(M_*\) contributes at least three primes, since its smaller
parameter is at least nine and \(9/\log_2(18)>2\).
For the final factor \(\binom{\sum a_i+k}{k}\), let \(c\)
be the greatest integer with \((9t+1)^c\le k!\).
Distributing the denominator shows this factor has at least
\(k-c\) distinct primes. It also has at least three if
\(k\ge9\), by the same logarithmic estimate, and at least
one otherwise. In the case \(t=1,k=31\), the lower bound is
four: the logarithmic estimate gives four for large size
at least \(16\), and the cases \(9\le a_1\le15\) are
verified directly. The finite arithmetic checker verifies
the resulting weight inequality for \(1\le t\le14\) and
\(1\le k\le31\), at the largest possible \(s\) for each
\(k\). For \(t\ge15\), the unweighted count is at most
\(B_{t+6}\), while the carry estimate on the \(t+1\)
sizes gives \(2^{t-3}/(t-2)>(t+6)^2/2\) distinct primes.
This follows at \(t=15\) and by comparing successive
ratios, as above.

Thus, after handling the two small exceptions by the
weighted correction below, it suffices to check degrees
through \(31\) with all natural orbits of size at most
eight. The mixed argument then applies directly to the
remaining symmetric intervals in arbitrary degree.

### The two low-degree exceptions and their weights

The exact symmetric check in degrees \(1\) through \(4\)
gives two exceptions to comparison with a cyclic group:
\([1,S_3]\) and \([V_4,S_4]\) for the normal Klein four
subgroup. Both have index six and six interval elements.
They satisfy the original comparison using \(S_3\) of
order six. The solvable squarefree-index theorem does
not in general give the smaller cyclic subgroup count.

In a small complement \(C\) of squarefree index \(b\),
at most one union \(R\) of its natural orbits can have
one of these exceptional projected intervals. For
\([1,S_3]\) it must consist of three singleton orbits.
Four singleton orbits are impossible by squarefreeness
of the orbit multinomial. For \([V_4,S_4]\) it must be
one original transitive orbit whose projection index
is six. There cannot be two such projection indices
because their product divides \(b\). Nor can both kinds
occur: the three singleton orbits give an even factor
of the orbit multinomial, and the index-six projection
would give a second factor of two.

In the mixed symmetric estimate with \(t\ge2\), multiply
the weighted bound by \(3/2\), since that is the largest
excess ratio of these two intervals. The finite checker
verifies the enlarged bound for \(t\le14\); for \(t\ge15\)
the displayed logarithmic prime bound exceeds
\(\log_2 B_{t+6}+1\), by the same comparison of ratios.
When \(t=1\), only the configuration for the single
exceptional \(R\) needs an extra \(1/2\) of its normal
weight. Such an \(R\) contains at most three small orbits,
so the added normalized weight is at most
\(2^{-1-\max(s-3,0)}\). The finite checker uses precisely
this upper bound for \(t=1\).

The mixed alternating estimate can retain its original
prime budget. For \(s\ge2\), the same omitted-orbit
weighting and the uniform factor \(3/2\) give, per
partition into \(u\) large parts,
\[
  \frac32\bigl((1+u/2)^s+(u/2)^s\bigr)\ \le\ (u+1)^s .
\]
For \(s=2\) this follows by expansion using \(u\ge1\),
and dividing by \((u+1)^s\) shows the ratio decreases
with \(s\). The right side was the unweighted number
of configurations. For \(s=1\) the only possible
exception is the \(S_4\) interval, and \(b=6\). The
unassigned term has six elements and the \(u\) assigned
terms each have one. Since \(6+u\le4(u+1)\), the original
budget still works. Any common parity or wreath factor
in the preceding counts multiplies both bounds in the
same way.

### The remaining symmetric intervals have five orbit partitions

The [integer check](problems/mo-242299/check_block_indices.py)
enumerates all partitions of each degree \(11\) through
\(31\) with parts at most eight, keeping those with
squarefree multinomial. It gives the following list.
In the last column \(D\) is the individual orbit stabilizer,
a product of symmetric groups. Those primes are exactly
the primes of \(|D|\) available in the residual squarefree
index \([D:H]\), because the others already divide the
multinomial.

| Sizes | Multinomial | Available primes |
| --- | ---: | --- |
| \(8,3\) | \(165\) | \(2,7\) |
| \(7,4\) | \(330\) | \(7\) |
| \(6,5\) | \(462\) | \(5\) |
| \(6,4,1\) | \(2310\) | none |
| \(8,6\) | \(3003\) | \(2,5\) |

In each two-orbit row, every overgroup either lies in
\(D\) or is transitive. In degrees \(11,14\), the only
transitive squarefree-index subgroups are \(A_m,S_m\)
by the transitive classification above. The previous
two-prime comparison bounds the interval in \(D\) by
at most ten elements when its index is composite,
since the only possibilities are \(10,14\).
The two transitive possibilities give at most twelve
in total, whereas the cyclic count is at least
\(2^3\cdot 2^2=32\). If the index in \(D\) is one or a
prime, the total is at most four, while the multinomial
alone supplies at least eight cyclic subgroups.

For the other row the bottom is exactly \(S_6\times
S_4\times S_1\). There is one overgroup for each of the
five coarsenings. For a merge of sizes \(6,4\) or \(6,1\),
the transitive projection of degree ten or seven
contains an odd permutation, so the transitive
classification forces the full symmetric projection.
For a merge of \(4,1\) the projection contains a point
stabilizer \(S_4\) in \(S_5\), and transitivity forces
order divisible by \(5\cdot24\), so it is \(S_5\).
In each pair merge the untouched factor is already
present independently, giving exactly the full product.
For the top merge the degree is eleven and the group
contains an odd permutation, so it is \(S_{11}\).
The five overgroups fit the cyclic count.

Together with the weighted reduction, this proves the
cyclic comparison for squarefree-index intervals in all
symmetric groups except the two explicit index-six
exceptions. The original comparison therefore holds
for every squarefree-index symmetric interval. It also
proves the cyclic comparison in an alternating group
whenever the bottom subgroup has at least one natural
orbit of size greater than \(72\), by the mixed
alternating reduction and its corrected weights.

### Alternating-orbit projections above degree eight

Let \(H\le A_m\) have squarefree index. The index of any
natural orbit projection in its symmetric group has
\(2\)-valuation at most two and odd part squarefree,
since it divides \([S_m:H]\). If the orbit projection
is primitive, the
[expanded primitive check](problems/mo-242299/check_primitive_alternating.g)
shows that in degrees \(9\) through \(41\) it contains
the alternating group. The primitive order estimate
extends this to all higher degrees.

An imprimitive projection of degree at least nine must
therefore use a two-block system with block size
\(a\in\{6,9,10,12,36\}\). Its partition index \(I(a,2)\)
is even and divides \([A_m:H]\): impose the system in
the symmetric orbit stabilizer, which still contains an
odd transposition. This also shows that at most one
natural orbit can have such a projection, since the
partition indices from different orbits multiply when
both systems are imposed.

In fact the exceptional orbit projection contains the
full alternating groups on each of its two blocks.
Inside its wreath stabilizer \(W=S_a\wr S_2\), the
projection has squarefree residual index: the local
index divides \([S_m:H]\) and its even factor
\(I(a,2)\) already uses one factor of two. On the two blocks
the base intersection has conjugate projections, as
the transitive projection swaps the blocks. The square
of their common index divides the residual index, so
both base projections are onto \(S_a\). The common
quotient determining the base intersection must have
squarefree order, and the only such quotients of
\(S_a\), for the listed \(a\), are \(1\) and \(C_2\).
Consequently the residual index is indeed at most two
and both supported alternating groups are present in
the orbit projection.

### A large wreath projection cannot be created by merging orbits

Let \(D\ge H\), and suppose a natural orbit \(X\) of
\(D\) of size at least nine has an imprimitive wreath
projection. The preceding classification gives two
blocks of equal size \(a\) with even partition index.
If \(H\) fixes both blocks, impose invariance of \(X\)
and of the two individual blocks in \(S_m\). The
stabilizer contains an odd transposition, so its
index divides \([A_m:H]\), but that index is a
multiple of \(2I(a,2)\) and is divisible by four.
Thus \(H\) must exchange the blocks.

If \(X\) contains two or more natural \(H\)-orbits,
each of them meets both blocks because \(H\) exchanges
the blocks and preserves the original orbits. The
base intersection of the projection of \(H\) to \(X\)
therefore has an intransitive projection on each block.
The two projections have the same index \(j>1\), again
by block exchange, so \(j^2\) divides the index of the
projection of \(H\) inside \(W\). The latter index
has no squared prime divisor: its product with the
even partition index divides \([S_m:H]\), whose odd
part is squarefree and whose \(2\)-valuation is at
most two. This contradiction shows that \(X\) was
already a single natural orbit of \(H\).

### The mixed alternating count also works above degree eight

Call the natural orbits of size at least nine large, and
let \(C\) be the small complement. Start with the symmetric
stabilizer of the large orbits separately and \(C\)
setwise. If \(H\) has an exceptional wreath projection,
impose its two-block system as well, and let \(B\) denote
the subgroup that fixes those two blocks individually.
With no exceptional wreath projection, let \(B\) simply
be the stabilizer with no extra conditions. Write \(H_0=H
\cap B\) and let \(N\) be the product of the alternating
groups of the large orbits, replacing the exceptional
orbit by its two separate block factors if necessary.

Then \(N\le H_0\). In fact on each separate large
coordinate the projection of \(H_0\) contains the
alternating group: for the wreath blocks this is the
base-projection calculation, and elsewhere restricting
to \(H_0\) costs at most an index two and cannot remove
a perfect alternating subgroup. Intersect the projected
group on the large coordinates with \(N\). This is
subdirect, since its commutator projections contain the
alternating factors. The diagonal obstruction is excluded
by \(3^2\), as \([S_m:H_0]\) has squarefree odd part.
To lift back to \(H_0\), its intersection with the
normal subgroup \(N\times S_C\) of \(B\) projects onto
\(N\). A nontrivial common quotient with its projection
on \(C\) would have order divisible by \(3^2\), since it
is a nontrivial quotient of the product of the simple
alternating factors. That order divides the index of
this intersection in \(N\times S_C\), hence divides
\([B:H_0]\) by normality. This is impossible.

If there is no exceptional orbit, the preceding mixed
alternating reduction works with this lower cutoff.
In any overgroup the large components have full
alternating factors, since a wreath projection can
only occur on an original wreath orbit. The quotient
after removing those factors and preserving the large
components is \(C_2^{u-1}\times S_R\), where \(u\)
counts the components and \(R\subseteq C\) is the
unassigned union. There is at most one sign defect,
just as before.

If there is an exceptional orbit, let \(D_0\) denote
the original orbit stabilizer with the wreath system
imposed, before intersecting with \(A_m\). The quotient
of \(D_0\cap A_m\) by \(N\) maps onto \(S_C\): an odd
permutation on \(C\) can be balanced inside a large
orbit or a wreath block. The kernel \(E_0\) is a
2-group consisting of large sign coordinates and,
on the exceptional orbit, the possible block exchange.
The image of \(H\) contains \(E_0\), because the
partition index \(I(a,2)\) is even and the index of
\(H\) in \(D_0\cap A_m\) is therefore odd. It follows
that \([A_m:H]=M_* I(a,2)b\), where \(M_*\) is the
multinomial of the original large sizes and \(|C|\)
and \(b=[S_C:P_C]\).

For each coarsening and assignment of small orbits,
there is one interval \([P_R,S_R]\), or two if the
wreath orbit stays unmerged and may either retain its
partition or gain its full alternating factor.
Indeed, in each choice the supported alternating
factors are present by the independence argument.
The kernel of projection onto \(S_R\) in the resulting
quotient is generated by the pure large signs and,
if the wreath partition is retained, the wreath
block exchange with the required sign balance.
These are images of \(E_0\): choose their representatives
fixing \(C\), put each new sign on an original large
orbit in the corresponding component, and use the
original wreath orbit for its exchange. Thus there
is no additional sign defect. The optional second
interval is paid for by \(\tau(I(a,2))\ge2\).

The weighted symmetric prime-budget argument now
applies without change: it uses the same configurations,
the same omitted-small-orbit factors in \(b\), and only
assumes the original large sizes are at least nine.
The sign or wreath multiplier is paid from the
corresponding factor of \([A_m:H]\). The two residual
index-six exceptions are already included in the
weighted bounds. This proves the cyclic comparison
for alternating intervals with any natural orbit of
size at least nine. If no small orbits are present,
the same count uses just the Bell-number bound on the
large sizes; the sign or wreath multiplier supplies
the possible factor of two.

### The remaining alternating intervals

With all natural orbits of size at most eight, the same
integer check starts at degree nine. Besides the five
symmetric rows from degree eleven onward, it gives just
the sizes \(6,4\) in degree ten, with multinomial \(210\).
There are no such partitions in degree nine. In the new
degree-ten row the index within the orbit stabilizer is
one, since no prime of that stabilizer remains available.
The only transitive squarefree-index subgroup of \(A_{10}\)
is \(A_{10}\), by the primitive and imprimitive
classifications above. The interval therefore has two
elements.

For each of the four two-orbit rows in degrees eleven
and fourteen, repeat the symmetric count using the
individual orbit stabilizer intersected with \(A_m\).
The residual index divides the same product of available
primes, and a transitive overgroup can only be \(A_m\).
Thus the same cyclic bound applies. For the sizes
\(6,4,1\), the subgroup is the full even orbit stabilizer.
The \(6,4\) merge gives \(A_{10}\) fixing the point.
For \(6,1\) the projection in \(S_7\) contains the
point stabilizer \(S_6\), since its sign can be balanced
on the untouched orbit of size four. Transitivity then
forces \(S_7\); the projection kernel already contains
\(A_4\) and must equal it by parity. Likewise for \(4,1\)
the projection is \(S_5\) and the kernel is \(A_6\).
Hence these two merges give the full even stabilizers
of their coarsenings. The top merge gives \(A_{11}\).
There are five overgroups in total, covered by the cyclic
count for the index \(2310\).

Together with the exact small alternating checks and
the mixed-orbit argument, this settles the cyclic
comparison for every squarefree-index interval in
an alternating group. A general squarefree comparison
for other simple families, and the original question
at unrestricted mixed indices, remain open.

### Alternating normalizer fibers when no orbit is small

Let \(L\le A_m\) have squarefree index, and suppose every
natural orbit of \(L\) has size at least nine. For every
\(D\in[L,A_m]\), we claim
\[
  [N_{A_m}(D):D]\le2 .
\]
In the absence of a wreath projection, \(D\) contains the
product of the alternating groups on its own orbits.
Let \(B\) preserve these orbits individually in \(A_m\).
The sign quotient gives \([B:D]\le2\). The normalizer
of \(D\) permutes its natural orbits, with the part fixing
each orbit inside \(B\), so any additional factor comes
from permuting equal-sized orbits. Two disjoint equal
pairs would force the orbit multinomial to have two
factors of two. Three equal sizes \(a\ge9\) are impossible:
the partition stabilizer on those three orbits would
give the nonsquarefree factor \(I(a,3)\), by the
three-block check. Hence at most one pair can be
permuted. If \([B:D]=2\), the multinomial is odd and
there is no equal pair. In either case the normalizer
quotient has order at most two.

If \(D\) has an exceptional wreath projection, the even
partition index forces the natural-orbit multinomial
to be odd, so all its orbit sizes are distinct. The
normalizer must preserve its two-block system on the
exceptional orbit. In fact that system is unique:
each supported \(A_a\) on an old block acts trivially
on the two blocks of any other such system, and its
transitivity forces the old block to be wholly in one
new block. Thus the normalizer lies in the group that
preserves the natural orbits and the wreath system.
Intersected with \(A_m\), that stabilizer modulo the
supported simple alternating factors is a 2-group
because there is no small complement. The independence
argument gives all those alternating factors inside
\(D\), and the even partition index forces the residual
index to be odd. Hence \(D\) is the restricted stabilizer
itself and is self-normalizing.

The same order-two bound holds for \(L\) whose natural
orbits merely have size at least five, provided \(L\)
already contains their alternating factors. Unmerged
orbits keep their factors. A merged orbit has size at
least ten, and cannot have a wreath projection by the
no-new-wreath argument. Thus every overgroup is in the
first case. The cyclic count for these configurations
follows from the same weighted large-orbit comparison
with no small complement, using the binary-carry and
composite-binomial estimates.

In either family a normalizer quotient of order two uses
a prime dividing \([A_m:L]\), and its automorphism group
is trivial. The unique-fiber criterion therefore gives
one lift per quotient overgroup, and the cyclic
comparison supplies the comparison group for the
alternating orbit factor inside a proper minimal normal
subgroup. This step uses the normalizer calculation in
addition to the unweighted ambient count.

### Odd-index alternating orbit factors have unique fibers

Let \(D\le A_m\) have odd squarefree index, with \(m\ge5\).
Its natural orbit multinomial is odd. Hence its orbit sizes
are distinct: an equal pair would contribute an even
central binomial factor. Put \(B=\prod_i S_{a_i}\) for the
individual orbit stabilizer in \(S_m\), and let \(P_i\)
be the projections of \(D\). The normalizer of \(D\)
preserves each orbit. Also \([B:D]\) has 2-valuation one
and squarefree odd part, and the product of the
\([S_{a_i}:P_i]\) divides it.

The [odd-index projection check](problems/mo-242299/check_odd_alternating_normalizers.g)
shows that for degrees through eight a transitive
odd-squarefree-index subgroup of a symmetric group is
self-normalizing and its squarefree-order quotients
are only \(1,C_2,S_3\). In higher degrees such a
projection is the full symmetric group by the
transitive classification, so the same claims hold.

Suppose first every projection index is odd, and write
\(W=\prod_i P_i\). Then \(N_{A_m}(D)\) lies in \(W\).
In a subdirect subgroup of \(W\) of odd squarefree
index there can be no coupling: when one factor is
separated, the common quotient would have odd squarefree
order, hence be trivial, so induction gives a direct
product. For \(D\), the index \([W:D]\) has 2-valuation
one instead. Separating one coordinate at a time,
a trivial common quotient splits off that coordinate.
The first nontrivial one is either \(C_2\) or \(S_3\).
It uses the sole factor two, so the projection onto
the remaining factors has odd squarefree index and
is their full product by the preceding argument.
If the common quotient is \(C_2\), the resulting
subgroup has index two in \(W\) and is exactly
\(W\cap A_m\). If it is \(S_3\), the normalizer of the
fiber product inside \(W\) is the fiber product
itself: the coordinates of a normalizing element
must induce the same inner automorphism on the
common quotient, and \(S_3\) has trivial center.
In both cases \(N_{A_m}(D)=D\). If all couplings
were trivial, \(D=W\) would contain an odd element
from a nonsingleton orbit, which is impossible.

If one projection index is even, it is the only one,
and \([W:D]\) is odd. Split off each odd-index projection
as above; any common quotient involving it would
have odd squarefree order and hence be trivial.
Thus \(D=W\). Every odd-index projection on a
nonsingleton orbit contains odd permutations, so all
orbits other than the one even-index projection
must be singletons. There is at most one singleton.
The normalizer quotient is now that of the transitive
projection inside its alternating group. In degrees
at least nine such an odd-squarefree-index transitive
alternating projection is the full alternating
group. In degrees through eight the same GAP check
finds only one nontrivial normalizer quotient:
\(V_4\triangleleft A_4\), with quotient \(C_3\).
In ambient degree at least five this is \(V_4\) fixing
one point of the natural \(A_5\) action.

It follows that for an alternating simple orbit factor of
odd squarefree index all the overgroup fibers are unique,
unless its bottom stabilizer is that \(V_4\) in \(A_5\).
Indeed an odd-index subgroup of this \(V_4\) equals \(V_4\).
The exceptional interval has only \(V_4,A_4,A_5\):
a proper overgroup other than \(A_4\) would have order
\(20\), impossible in the simple \(A_5\), and the containing
\(A_4\) is the stabilizer of the unique fixed point of \(V_4\).
In the minimal-normal argument write \(N=C\times A_5\)
with active factor \(A_5\). The two proper intersections
\(C\times V_4\) and \(C\times A_4\) have the same normalizer
in the ambient group: the second is the normalizer of the
first inside \(N\), and the first is the derived subgroup
of the second because \(C\) is perfect. The shared
normalizer has index divisible by five. The normalizer-cover
inequality is then bounded by \(1/4+1/2<1\).
Thus the odd-index alternating orbit factors satisfy
the weighted minimal-normal comparison as well.

### Even-index alternating orbit factors also have unique fibers

For any \(D\le A_m\) of squarefree index, the primes of
\([N_{A_m}(D):D]\) are at most \(2,3\). To see this,
put \(B=\prod_i S_{a_i}\) for its individual orbit
stabilizer in \(S_m\), \(P_i\) for its projections, and
\(W=\prod_i P_i\). The normalizer may permute equal-sized
orbits, but the squarefree multinomial allows at most
one repeated size and at most three copies of that size.
Two disjoint pairs, including four equal sizes, would
give two factors of two. This part of the normalizer
quotient therefore introduces no prime outside \(2,3\).

The part of the normalizer fixing all orbits individually
lies in \(\prod_i N_{S_{a_i}}(P_i)\). Its index over
\(D\) divides
\[
  \left(\prod_i [N_{S_{a_i}}(P_i):P_i]\right)[W:D].
\]
Write \(i_i=[S_{a_i}:P_i]\). Since
\([B:D]=(\prod_i i_i)[W:D]\), if Goursat's correspondence
splits off the \(i\)-th projection with a common quotient
of order \(q\), then \(i_iq\) divides \([S_m:D]\).
The same is true at each step of the recursive splitting:
the common quotient orders multiply to \([W:D]\).
The small projection check through degree eight
verifies two facts under the admissible valuations
(odd-squarefree and \(2\)-valuation at most two):
the normalizer index of \(P_i\) has primes only \(2,3\),
and a quotient of order \(q\) with \(i_iq\) admissible
also has primes only \(2,3\). The product condition
is needed. For example, a dihedral projection of
index \(12\) in \(S_5\) has a quotient of order \(10\),
but their product cannot divide \([S_m:D]\).

For projection degrees at least nine, the possibilities
are the symmetric or alternating group or a subgroup
of index at most two in the specified wreath stabilizer.
The wreath projection preserves a unique two-block
system by its supported alternating factors, so its
normalizer quotient has order at most two. The two
supported simple alternating groups must vanish in
any admissible common quotient: a nontrivial image of
either is injective and contributes \(3^2\).
The remaining wreath quotient is a 2-group.
The same reasoning for the single alternating factor
handles the full symmetric and alternating projections.
This proves the claimed support for the normalizer index.

Now let the alternating orbit index \(d=[A_m:L]\) be
even and squarefree. For each intermediate \(D\), the
normalizer quotient has order \(1,2,3\) or \(6\), since
its order divides \(d\) and its primes are at most
\(2,3\). Its automorphism group adds at most the prime
two: this is immediate for the cyclic cases, and
\(\operatorname{Aut}(S_3)\cong S_3\) for the other
order-six group. Hence every prime of the kernel and
its automorphism action divides \(d\), and the
unique-fiber criterion applies. Combined with the
odd-index argument, this clears the alternating simple
orbit factors in the weighted squarefree minimal-normal
comparison.

### A full defining-characteristic Sylow subgroup gives a parabolic count

Let \(T\) be finite simple of Lie type in characteristic
\(p\), with a Sylow \(p\)-subgroup \(U\), its normalizer
\(B\), and \(U\le L\le T\). Use the standard parabolics
containing \(B\). The stronger form of Tits' lemma gives
for every \(U\le D<T\) a parabolic \(P_D\) in which \(D\)
is normal, with \(P_D/D\) abelian. The case \(D=U\)
has \(P_D=B\), and use \(P_T=T\). The proof is the
normal-closure-of-\(U\) argument in Lemma 18 of Cherlin
and Lachlan, citing Seitz's lemma 1.6.
[Tits' lemma and the normal-closure proof](https://www.researchgate.net/publication/243080169_Stable_finitely_homogeneous_structures#pf843)
[Annals reference for Seitz's lemma](https://annals.math.princeton.edu/1973/197-1/p03)

The Frattini argument gives the canonical formula
\(P_D=DB=N_T(D)\). Indeed \(U\) is a Sylow subgroup of
\(D\); for every overgroup normalizing \(D\), that argument
decomposes it as \(D\) times the normalizer of \(U\)
inside it. Since \(D\triangleleft P_D\) and \(B\le P_D\),
both equalities follow. In particular \(P_D\ge P_L\)
when \(D\ge L\).

Write \(P_0=P_L\) and \(a=[P_0:L]\). For fixed \(P=P_D\),
the subgroup generated by all \(P\)-conjugates of \(U\)
is contained in \(D\) and normal in \(P\). Its product
with \(B\) is \(P\) by the Frattini argument, so \(D\)
is determined by \(D\cap B\): it is the product of that
normal closure with \(D\cap B\). The possible intersections
are among the subgroups of \(B\) containing \(L\cap B\).
By \(P_0=LB\) and \(L\triangleleft P_0\), their number
is the subgroup count of \(B/(L\cap B)\cong P_0/L\).

If \(P_0\) has type \(I\) in relative rank \(r\), the
standard parabolics above it form a Boolean interval
of rank \(j=r-|I|\). There are \(2^j\) possible
closures, and a chain of \(j\) proper inclusions
shows \(\Omega([T:P_0])\ge j\), counting prime factors
with multiplicity. Therefore
\[
  |[L,T]|\le 2^j\,|\operatorname{Sub}(P_0/L)|.
\]
For \(b=[T:P_0]\), let \(E_b=\prod_{\ell\mid b}
C_\ell^{v_\ell(b)}\). Its coordinate subgroups already
number \(2^{\Omega(b)}\). Thus \((P_0/L)\times E_b\)
has order \([T:L]\) and at least the required number
of subgroups. This comparison works for arbitrary
index in this full-Sylow case. At squarefree index
the comparison group is cyclic, since its factors
are abelian of coprime squarefree orders.

In the proper minimal-normal setup \(N=C\times T\)
with active factor \(T\), an intersection \(C\times D\)
has normalizer kernel \(P_D/D\) of order dividing \(a\).
If \(L\) contains \(B\), each \(D\) is a parabolic
and the kernels are trivial. More generally, at
squarefree index the fibers are unique whenever every
prime of \(a\prod_{\ell\mid a}(\ell-1)\) divides the
orbit index \([T:L]\); this covers the kernel and
its automorphism action. A separate unconditional
case is \(P_0\) maximal proper parabolic. For any
proper intersection the only closure is \(P_0\),
so every corresponding overgroup normalizes
\(C\times P_0\). This proper normalizer covers the
whole branch, and the overgroups containing \(N\)
form the other branch. The two summands in the
normalizer-cover inequality are each at most
\(1/2\). This includes all Lie rank one cases with
a full defining-characteristic Sylow subgroup.

### A single Sylow normalizer handles the full-Sylow extension

In the weighted squarefree reduction, suppose a proper
nonabelian minimal normal subgroup \(N=T^t\) has simple
induced action on an orbit. Let \(T_1\) be the active
factor, so \(L=H\cap N\) contains all other factors.
If \(t>1\), every proper intersection \(K\cap N<N\)
contains all the other factors and fails to contain
\(T_1\). Since \(K\) normalizes its intersection, it
normalizes \(T_1\), the unique factor not contained
there. Thus \(N_G(T_1)\) covers all the proper
intersections in one branch. It is proper because
\(G\) acts transitively on the factors of \(N\).
The branch containing \(N\) and this normalizer
branch each cost at most \(1/2\) in the normalizer
cover. So only the case \(N=T\) needs further work
when the induced orbit action is simple.

Let \(N=T\triangleleft G\) be such a factor of Lie
type, and suppose \(L=H\cap T\) contains a full
defining-characteristic Sylow subgroup \(U\) of \(T\).
Put \(M=N_G(U)\), \(H_0=H\cap M\), \(B=N_T(U)\),
and \(P_0=LB\) as in the parabolic count. For each
\(K\ge H\) put \(D=K\cap T\) and \(J=K\cap M\).
The Frattini argument inside \(K\), using its normal
subgroup \(D\), gives \(K=DJ\). Also
\[
  D\cap B=J\cap B .
\]
Thus \(D\) is determined by \(J\) and its parabolic
closure \(P_D=DB\), by the parabolic count. Hence
\(K\mapsto(P_D,J)\) injects the interval into the
product of the standard parabolics above \(P_0\)
and the interval \([H_0,M]\).

In fact the two coordinates account exactly for the
relative index. The formulas for \(K=DJ\),
\(H=LH_0\), \(P_D=DB\), and \(P_0=LB\) give
\[
  [K:H]=[P_D:P_0]\,[J:H_0].
\]
Since \(G=TM\) by the Frattini argument on \(T\), this
also gives \([G:H]=[T:P_0][M:H_0]\). A globally marked
character vanishes on \(T\) by perfectness, is still
nontrivial on \(M\), and vanishes on \(H_0\). Its prime
divides \([M:H_0]\) and is prime to \([T:P_0]\) at
squarefree index. Thus the marked weight of \(K\) is
exactly that of \(J\).

The smaller group \(M<G\) supplies the inductive
weighted comparison for \([H_0,M]\), retaining all
global marks. Multiply it by the cyclic group of
order \([T:P_0]\). The latter has at least as many
subgroups as the number of parabolic coordinates:
the number is \(2^j\) for the relative-rank
difference \(j\), and a chain of length \(j\)
gives at least \(j\) distinct prime factors in the
squarefree index. The product subgroups suffice for
the weighted comparison. This clears the proper
minimal-normal full-Sylow case in every rank,
independently of the normalizer kernels \(P_D/D\).
For an unweighted nonsquarefree interval the same
injection still applies, using the elementary abelian
coordinate product for the parabolic index as before,
whenever the smaller interval in \(M\) has an unweighted
comparison available.

An independent GAP audit checked the index identity and
injectivity for all \(18\) pairs above a defining Sylow
subgroup in \(\operatorname{PGL}_2(7)\), and all \(54\)
such pairs in \(\operatorname{PGL}_3(4)\), using the
derived subgroup as \(T\) in each ambient group.

### The index-\(p\) Sylow deficiency in \(\operatorname{PSL}_3(q)\)

Let \(T=\operatorname{PSL}_3(q)\), where \(q=p^f\).
Suppose \(L\le T\) has squarefree index divisible by
\(p\), so its Sylow \(p\)-subgroup \(V\) has index \(p\)
in some Sylow \(U\) of \(T\). The argument below applies
when \(f\ge2\), and also over a prime field \(q=p\ge3\)
if \(V\) projects nontrivially onto both simple-root
coordinates of \(U/[U,U]\).

First, every proper subgroup containing \(V\) lies in a
point or line parabolic. For \(f\ge2\), the nonparabolic
maximal subgroups in the Mitchell–Hartley list have
defining \(p\)-part at most \(\max(p^{3f/2},p^3)\).
For the subfield and unitary groups this is the bound
from a field of size at most \(\sqrt q\); the possible
diagonal extension has order prime to \(p\).
The conic stabilizer contributes at most \(p^f\),
the triangle stabilizers at most \(p\), and the
exceptional groups have \(p\)-part at most \(p^3\).
This is strictly below \(p^{3f-1}=|V|\).
For \(q=p\ge5\), there is no subfield or unitary case,
and the nonparabolic maximal groups have \(p\)-part at
most \(p\), again below \(|V|=p^2\).
For \(q=3\), the same follows from the listed orders:
the Hessian cases do not occur and the order of the
ambient group is not divisible by five. At \(q=4\)
an exact GAP maximal-subgroup check found only the two
parabolic classes with order divisible by \(32=|V|\).
[Mitchell–Hartley list, Theorem 3.2.1](https://research.manchester.ac.uk/files/160455933/FULL_TEXT.PDF#page=30)

Conjugate \(U\) to the upper unitriangular group.
Then \(V\) contains \([U,U]=X_{13}\) and is specified
by an \(\mathbb F_p\)-hyperplane on the two coordinates
\(X_{12},X_{23}\). Each projection of the hyperplane
is nonzero when \(f\ge2\), since a coordinate space
has dimension only \(f<2f-1\). This is the assumption
for the prime-field case. Thus \(V\) fixes just the
standard line and the standard plane: the full
\(X_{13}\) first forces a fixed vector's third
coordinate to vanish, and the nonzero \(X_{12}\)
projection then forces its second to vanish.
The dual argument uses \(X_{23}\) for the plane.
A projective fixed line of a \(p\)-group in defining
characteristic is pointwise fixed by its unipotent
lift. In particular \(U\) is the unique Sylow
\(p\)-subgroup of \(T\) containing \(V\). Any such
Sylow group preserves a complete flag, and that flag
has to be the one just identified.

Let \(P_1,P_2\) be the stabilizers of that line and
plane, \(B=P_1\cap P_2=N_T(U)\), and let \(R_i=O_p(P_i)\).
The group \(V\) can contain at most one \(R_i\) because
the two radicals generate \(U\). Suppose a proper
\(D\ge V\) still has deficient \(p\)-part and lies
in \(P_i\) with \(R_i\not\le V\). Since \(R_i\le U\),
the intersection \(R_i\cap V\) has index \(p\) in
\(R_i\). The projection of \(V\) onto the rank-one
Levi quotient therefore contains a full Sylow
\(p\)-subgroup, of order \(q\). If the projective
Levi image of \(D\) is not in the Borel associated to
that Sylow subgroup, its intersection with
\(\operatorname{PSL}_2(q)\) is the full
\(\operatorname{PSL}_2(q)\) by the full-Sylow lemma.
Indeed a proper such intersection lies in a Borel
and has a unique common fixed point, which the
projective Levi image then preserves. For \(q=3\)
the rank-one claim follows directly in \(A_4\),
whose only proper subgroups containing a Sylow
three subgroup are the Sylow three subgroups.

In the full projective Levi case with \(q\ge4\), the
preimage of this image in \(\operatorname{GL}_2(q)\)
contains \(\operatorname{SL}_2(q)\): multiplying by
scalars contains that perfect group, so taking
commutators already contains it without the scalars.
Its action on \(R_i\cong\mathbb F_q^2\) is natural
or dual on the determinant-one group, hence transitive
on nonzero vectors. Thus the nonzero invariant
subgroup \(D\cap R_i\) must be all of \(R_i\).
For \(q=3\) the same conclusion follows from
transitivity of the projective \(A_4\) on the four
lines: a proper additive subgroup of
\(\mathbb F_3^2\) would be one of those lines.
In either case \(D\) would have a full Sylow
\(p\)-subgroup, a contradiction. So the deficient
\(D\) lies in \(B\) if it lies in a \(P_i\) whose
radical is missing from \(V\).

If \(V\) contains neither radical, every deficient
\(D\) thus lies in \(B\). If it contains exactly one
radical, every deficient \(D\) lies in the corresponding
\(P_i\), whether or not it also lies in \(B\).
Use \(Q=B\) or that \(P_i\), respectively.
The normalizer of \(V\) in any extension preserving
\(T\) normalizes \(Q\): it normalizes the unique
\(U\) containing \(V\), hence \(B\), and in the
one-radical case preserves the unique parabolic
containing \(B\) whose radical is contained in \(V\).

In the squarefree weighted comparison, work in the
simple ambient group or with \(T\) a normal active
simple factor. For \(K\ge H\) whose intersection
\(D=K\cap T\) is deficient, \(V\) is Sylow in \(D\),
so the Frattini argument gives \(K=D N_K(V)\).
Thus \(K\le N_G(Q)\), a proper subgroup containing
\(H\). If \(D\) has a full Sylow subgroup it contains
one containing \(V\), hence contains \(U\). All
such groups are above \(H^+=\langle H,U\rangle\).
The first branch has the smaller-group comparison
in \(N_G(Q)\), doubled by the cyclic group of the
missing index. The second branch has the full-Sylow
comparison already proved, doubled by the cyclic
group of order \([H^+:H]\). Here \(H^+\le TH\),
so the latter factor is unmarked and greater than
one; both multiplications keep the same total
index and retain the global marks. The larger of
the two comparison counts therefore meets the
sum of the two branches. This clears the stated
index-\(p\) deficiency cases of \(\operatorname{PSL}_3(q)\).
The next argument treats the prime-field radicals,
for which \(V\) need not determine a unique flag.

### The prime-field radical in \(\operatorname{PSL}_3(p)\)

Now let \(q=p\) be odd and let \(V\) be an index-\(p\)
subgroup of \(U\) with one zero simple-root projection.
Then \(V\) is the unipotent radical of a point or line
parabolic, say \(P\), taking the dual description if
needed. In the point case it fixes a unique point \(x\),
and its invariant planes are just the planes through
\(x\). The maximal-subgroup \(p\)-part check above
continues to apply.

Every deficient proper \(D\ge V\) lies in \(P\).
If it is contained instead in a plane parabolic
\(P_W\), the plane \(W\) contains \(x\). The radical
of \(P_W\) is different from \(V\), so the projection
of \(V\) onto its rank-one Levi has full Sylow
\(p\)-subgroup. The same Levi argument as above
places \(D\) in the flag stabilizer of \(x<W\),
which lies in \(P\). Thus \(L=H\cap T\) lies in \(P\),
and \(H\le N_G(P)\): Frattini on \(L\) gives
\(H=L N_H(V)\) and \(P=N_T(V)\). The same holds
for every \(K\) with deficient intersection \(D\).

Let \(Y\) be the set of planes through \(x\) fixed
by \(L\). This set has at most two elements. Indeed
its action factors through the projective Levi
\(\operatorname{PGL}_2(p)\), and a subgroup fixing
at least three projective points there is trivial.
A trivial projective image would force
\([P:L]\) divisible by \(|\operatorname{PGL}_2(p)|\),
which is divisible by four for odd \(p\), contrary
to squarefreeness.

If \(Y\) is nonempty then \(L\) lies in a flag
stabilizer and \([T:L]\) is even, since
\([T:B]\) is divisible by \(p+1\). In the
proper minimal-normal case with \(T\triangleleft G\),
the subgroup \(TH\) preserves the two parabolic
types because \(H\) normalizes \(P\). Its index
in \(G\) is odd, so every element of \(G\) preserves
the types. If \(Y\) is empty and a proper \(D\)
is inside \(P\), it has no invariant plane and
has \(x\) as its sole invariant point, so \(P\)
is its unique containing maximal parabolic.
Thus in either case a full-Sylow proper \(D\)
inside \(P\) gives \(K\le N_G(P)\) as well.

Suppose a proper full-Sylow \(D\) is outside \(P\).
It lies in a plane parabolic \(P_W\) with \(W\in Y\).
A Sylow subgroup \(U_W\) of \(D\) containing \(V\)
determines the flag \(x<W\). Write \(B_W=N_T(U_W)\).
Its closure \(DB_W\) is \(P_W\): it lies in \(P_W\)
and is larger than \(B_W\) because \(D\not\le P\).
In particular \(K\) normalizes \(P_W=N_T(D)\), so
\(H\) does too, and \(D\) contains the normal
closure \(C_W\) of \(U_W\) in \(P_W\). Consequently
\(K\) lies above the subgroup \(H_W=HC_W\).
Its index over \(H\) is divisible by \(p(p+1)\).
Indeed \(L\le B_W\), the factor
\([C_W:C_W\cap B_W]=p+1\) comes from the
transitive determinant-one Levi action on the
lines in \(W\), and \(C_W\cap B_W\) contains
\(U_W\), giving the additional factor \(p\)
over \(C_W\cap L\).

There is one lower branch in \(N_G(P)\), of cost
at most \(1/2\) by multiplying the smaller comparison
by its cyclic missing index. For each of the at most
two \(W\in Y\) with \(H\) normalizing \(P_W\) there is
one branch above \(H_W\), of cost at most \(1/4\):
it has the full-Sylow comparison and its missing
index \([H_W:H]\) contains at least two distinct
primes, all unmarked since \(H_W\le TH\).
If such a branch exists it also includes all
overgroups containing \(T\). If none exists, add
just the branch above \(TH\), of cost at most \(1/2\).
The costs total at most one, so the weighted
comparison follows as in the normalizer cover.
This handles the prime-field radicals; together
with the preceding cases and the isomorphism
\(\operatorname{PSL}_3(2)\cong\operatorname{PSL}_2(7)\),
it clears the \(\operatorname{PSL}_3\) family in the
squarefree reduction.

The [exact GAP check](problems/mo-242299/check_psl3_sylow_deficiency.g)
verified both branches for all \(114\) overgroup pairs of
the \(15\) Sylow maximal subgroups at \(q=4\), and the
prime-field radical argument for \(10\) eligible bottom
subgroups at \(p=3\) and \(70\) at \(p=5\).

### The other relative-rank-one families

In a relative-rank-one simple group \(T\) with the
defining split BN-pair, distinct Sylow \(p\)-subgroups
intersect trivially. This is the rank-one Bruhat
decomposition: conjugates outside the Borel reduce to
the opposite unipotent subgroup, which intersects the
original one trivially. Thus every nontrivial
\(p\)-subgroup lies in a unique Sylow \(U\), whose
normalizer is the corresponding Borel \(B\).

Suppose all non-Borel maximal subgroups have \(p\)-part
less than \(|U|/p\). If a squarefree-index stabilizer
\(L\) misses a factor \(p\), its Sylow \(p\)-subgroup
\(V\) has order \(|U|/p\). In the cases below \(V\ne1\),
so every proper overgroup of \(L\) is contained in the
same \(B\): it must be in a Borel, and the Sylow group
containing \(V\) is unique. In a simple ambient group
this gives the interval in \(B\) plus the top element,
which the two-branch comparison covers. For an active
normal simple factor \(T\), every proper intersection
\(D=K\cap T\) lies in \(B\) and has a nontrivial normal
Sylow \(p\)-subgroup \(D\cap U\). Any \(K\) normalizing
\(D\) therefore normalizes the unique \(U\) containing
\(D\cap U\). All proper intersections are covered by
\(N_G(U)\); the overgroups containing \(T\) are the other
branch. As before each branch costs at most one half.

For the Suzuki groups \(T={}^2B_2(q)\), \(q=2^f\) with
\(f\ge3\) odd, \(|U|=q^2\). The non-Borel torus normalizers
have \(2\)-part at most four, and the subfield groups
have \(2\)-part at most \(q^{2/3}\), because a proper
maximal subfield has odd prime index in the field
degree. Both are below \(q^2/2\). [Bray–Holt–Roney-Dougal,
Theorem 7.3.3](https://ndl.ethernet.edu.et/bitstream/123456789/33955/1/125.pdf.pdf#page=382)

For the small Ree groups \(T={}^2G_2(q)\), \(q=3^f\)
with \(f\ge3\) odd, \(|U|=q^3\). The involution
centralizer \(C_2\times\operatorname{PSL}_2(q)\)
has \(3\)-part \(q\), the torus normalizers have
\(3\)-part at most three, and a proper subfield
group has \(3\)-part at most \(q\). These are below
\(q^3/3\). The small derived case
\({}^2G_2(3)'\cong\operatorname{PSL}_2(8)\) is
already covered. [Small Ree maximal-subgroup list,
Theorem 13](https://emis.de/ft/35381#page=9)

For \(T=\operatorname{PSU}_3(q)\), \(q=p^f\ge3\), the
defining Sylow order is \(q^3\). In the
Mitchell–Hartley list the nonsingular point and
conic stabilizers have defining \(p\)-part at most
\(q\). Triangle stabilizers contribute at most \(p\),
and proper subfield groups contribute at most
\(q^{3/2}\); an additional factor of three in their
normalizer is prime to the defining characteristic
whenever it occurs. The exceptional groups of
bounded order contribute at most \(p^3\).
For \(f\ge2\) these bounds are below \(q^3/p\).
For prime \(q=p\ge5\) there is no subfield case and
the bounded-order exceptions have \(p\)-part at most
\(p\), so the cutoff also holds. The exact GAP
maximal-subgroup check in \(\operatorname{PSU}_3(3)\)
and \(\operatorname{PSU}_3(4)\) found only the Borel
class above the threshold, of index \(28\) and \(65\),
respectively. [Montanucci–Zini, maximal subgroup lists](https://backend.orbit.dtu.dk/ws/portalfiles/portal/216803560/JACO_Montanucci_Zini.pdf#page=4)

Together with the full-Sylow argument and the
\(\operatorname{PSL}_2\) analysis, this clears the
standard relative-rank-one simple families in the
squarefree comparison.

### A near-Sylow subgroup determines a unique chamber when the root parameters exceed \(p\)

Let \(T\) have a defining split BN-pair, \(U\) the
defining Sylow subgroup and \(B=N_T(U)\). For a
simple reflection \(s\) write
\(q_s=[B:B\cap B^{n_s}]\), the corresponding Bruhat
parameter. If all \(q_s>p\), an index-\(p\) subgroup
\(V<U\) lies in no other Sylow \(p\)-subgroup.
Indeed, for \(g\notin B\) the Bruhat parameter of
\(BgB\) is the product of the parameters along a
nonempty reduced word. It is
\([U:U\cap U^g]\), by the sharp Bruhat decomposition
with \(B\) split as its unipotent and torus factors.
Thus it is greater than \(p\), ruling out
\(V\le U\cap U^g\). This applies in particular in
untwisted type over nonprime fields, where the
simple parameters are \(q\).
[Sharp Bruhat decomposition](https://api.pageplace.de/preview/DT0400.9781139066426_A23866122/preview-9781139066426_A23866122.pdf#page=26)

It follows that any parabolic containing \(V\) is
standard with respect to \(B\): it contains a
Sylow subgroup of \(T\) extending \(V\) by Sylow's
theorem within that parabolic, hence contains \(U\)
and its corresponding Borel. Also \(N_G(V)\le
N_G(U)\) in any extension preserving \(T\).
In the weighted squarefree reduction put \(M=N_G(U)\).
For a deficient intersection \(D=K\cap T\), the
Frattini argument on its Sylow subgroup \(V\)
gives \(K=D(K\cap M)\). The same statement holds
when \(D\) has a full Sylow subgroup, using the
unique \(U\) extending \(V\). In the deficient case
\(D\cap B=N_D(V)\): it preserves both \(D\)
and \(U\), hence their intersection \(V\), and the
reverse inclusion follows from uniqueness of \(U\).
Thus the single normalizer transfer still applies
to the quotient coordinate in all ranks. The
remaining issue is counting the possibilities for
\(D\) with the fixed intersection \(D\cap B\);
the full-Sylow parabolic-closure argument does not
by itself give that count for deficient intersections.

### Split rank two in characteristic at least five

The squarefree minimal-normal comparison also clears
\(\operatorname{PSp}_4(q)\) and \(G_2(q)\) for \(q=p^f\), \(p\ge5\).
Write \(T\) for the active simple group, \(L=H\cap T\),
and \(V\) for a Sylow \(p\)-subgroup of \(L\) of index \(p\)
in a Sylow subgroup \(U\) of \(T\). The full-Sylow case
was handled above.

Every proper subgroup of \(T\) containing \(V\) lies in a
maximal parabolic. For type \(C_2\), the nonparabolic
maximal subgroups have \(p\)-part at most \(q^2\), including
the subfield groups with \(q_0^4\le q^2\) and the bounded
exceptions. For type \(G_2\), the split and unitary
\(A_2\) groups and their extensions have \(p\)-part at most
\(q^3\), the two-factor \(A_1\) groups have at most \(q^2\),
and subfield groups have \(q_0^6\le q^3\). The remaining
entries have \(p\)-part at most \(q\). In the two types,
\(|V|=q^4/p>q^2\) and \(|V|=q^6/p>q^3\), respectively.
See [Table 6 for type C2](https://www.math.uakron.edu/~hungnguyen/papers/paper8.pdf#page=18)
and [Table 8.41 for type G2](https://ndl.ethernet.edu.et/bitstream/123456789/33955/1/125.pdf.pdf#page=413).

The Chevalley commutator relations give \([U,U]\) as the
product of the nonsimple positive root groups. Each such
root is the sum of a positive root and a simple root, and
the leading coefficient in the corresponding commutator
is nonzero for \(p\ge5\). Descending induction on height
removes the higher terms and gives the entire root group.
The reverse containment follows from height. Thus membership
in \(V\) is the kernel of an additive functional
\(\lambda:\mathbb F_q^2\to\mathbb F_p\) on the two simple
root coordinates.

Let \(P_\beta\) be a maximal parabolic containing \(U\)
with Levi root \(\beta\), other simple root \(\alpha\), and
unipotent radical \(R\). If \(V\) misses part of \(R\),
then any deficient subgroup \(V\le D\le P_\beta\) lies
in \(B=N_T(U)\). Indeed, \(V\cap R\) has index \(p\) in
\(R\) and \(V\) maps onto a full Sylow in the Levi, so
\(D\cap R=V\cap R\). If the projective Levi image of
\(D\) leaves the Borel, its intersection with
\(\operatorname{PSL}_2(q)\) contains a full Sylow and hence
is either Borel-contained or full by the rank-one Tits
lemma. A proper intersection fixes exactly one point, and
its normalizer fixes that point, so the intersection must
be full. The rank-one derived group in the Levi is perfect
and maps onto \(\operatorname{PSL}_2(q)\) with central kernel.
It lies in the Levi image of \(D\), since it is contained
in the product of that image with the center and equals
its own commutator. In particular \(D\) contains a lift
\(r n_\beta\) of the simple reflection representative, with
\(r\in R\). Conjugation by \(r\) preserves the index-\(p\)
subgroup \(V\cap R\). The reflection must then preserve it
too. But the reflection sends \(X_\alpha\) to
\(X_{s_\beta\alpha}\), a nonsimple positive root group
contained in \(V\cap R\), and \(\lambda\) is nonzero on
\(X_\alpha\). This is a contradiction.

If \(f>1\), the Bruhat intersection index for two distinct
Sylows is at least \(q>p\), so \(V\) determines \(U\).
For \(f=1\), a second Sylow can contain \(V\) only at
Bruhat length one, when its intersection with \(U\) kills
exactly one simple coordinate. Conjugation by \(B\)
preserves each coordinate kernel. Thus a functional
nonzero on both coordinates still determines \(U\).
In these unique-Sylow cases a parabolic containing \(V\)
contains \(U\), since its own Sylow subgroups are full.
The reflection argument puts every deficient intersection
in the same subgroup \(Q\), where \(Q\) is the parabolic
whose radical is contained in \(V\), if one exists, and
\(B\) otherwise. Both radicals cannot lie in \(V\) since
they generate \(U\). The rule determining \(Q\) is
invariant under \(N_G(V)\). For each deficient intersection
\(D=K\cap T\), Frattini gives \(K=D N_K(V)\), so the lower
branch lies in \(N_G(Q)\). Every other \(K\) contains
\(\langle H,U\rangle\), by taking a full Sylow of
\(K\cap T\) extending \(V\). The two branches cost at most
\(1/2\) each in the weighted comparison. The index over
\(H\) of the upper branch has the unmarked prime \(p\).

It remains to consider a prime-field coordinate kernel,
when \(V=O_p(P)\) for one maximal parabolic \(P\).
Every full Sylow containing \(V\) normalizes it by index
\(p\) and is accordingly contained in \(P=N_T(V)\).
These Sylows correspond to the \(p+1\) chambers incident
with \(P\) in the rank-two building. The other maximal
parabolic of any such chamber has a different radical:
the index-\(p\) radicals inside that chamber's Sylow kill
different coordinates. Therefore every proper deficient
intersection lies in \(P\), by the reflection argument
applied in that other parabolic if necessary.
Frattini puts its overgroup in \(N_G(P)\), and in
particular \(H\) normalizes \(P\).

The remainder of the prime-field \(\operatorname{PSL}_3\)
cover uses only the rank-one projective Levi action on
this panel. In detail, \(L\) fixes at most two chambers,
since a trivial projective Levi image would make
\([P:L]\) divisible by four. If it fixes any chamber,
\([T:L]\) is even by the factor \(p+1\), so \([G:TH]\)
is odd and all of \(G\) preserves the two parabolic
types. In this case a full-Sylow proper intersection in
\(P\) has a unique containing parabolic of the type of
\(P\), because its containing parabolics contain a common
full Sylow. If \(L\) fixes no chamber, \(P\) is the sole
maximal parabolic containing \(L\): any other one would
contain a full Sylow extending \(V\), hence give a fixed
chamber. In both cases the corresponding overgroups
belong to the lower branch \(N_G(P)\).

A proper full-Sylow intersection outside \(P\) has
parabolic closure the other maximal parabolic \(Q\)
of one of the fixed chambers, and contains
\(C=O^p(Q)\), the normal closure of a full Sylow in \(Q\).
Its overgroup normalizes \(Q\), so \(HC\) is a subgroup
of that overgroup. Frattini gives \(Q=CB'\) for the
chamber Borel \(B'\) and therefore
\([C:C\cap B']=p+1\). Also \(L\le B'\) and
\([C\cap B':C\cap L]\) is divisible by \(p\) because
\(C\cap B'\) contains a full Sylow. The branch above
\(HC\) costs at most \(1/4\) and preserves all marks
since \(HC\le TH\). Two such branches and the lower
branch have total cost at most one. Every overgroup
containing \(T\) is counted in any such upper branch.
If there is none, the branch above \(TH\) costs at
most \(1/2\) and completes the cover.

A capped GAP check in \(\operatorname{Sp}_4(5)\) enumerated
the 936 conjugates of \(U\) and counted containment of
each of the six index-five subgroups of \(U\). The counts
were \(1,1,1,1,6,6\). The two subgroups contained in
six Sylows each had normalizer index 156, as predicted
for the two parabolic radicals. The central quotient has
the same incidences since the center has order two.

### The odd-characteristic \(\operatorname{PSL}_4\) case

Let \(T=\operatorname{PSL}_4(q)\), with \(q=p^f\) odd,
and retain \(L,V,U\) from the deficiency case above.
The nonparabolic maximal subgroups have \(p\)-part at
most \(q^4\), below \(|V|=q^6/p\). The largest listed
class for this bound is the symplectic group, with
\(p\)-part \(q^4\). The subfield and unitary groups
have \(p\)-part at most \(q^3\), the imprimitive,
extension-field and orthogonal groups at most \(q^2\),
and the bounded exceptions at most \(p^2\) when
present. Scalar factors and the listed diagonal
extensions are prime to \(p\). See
[Tables 8.8 and 8.9](https://ndl.ethernet.edu.et/bitstream/123456789/33955/1/125.pdf.pdf#page=397).
The line and hyperplane parabolics each have index
\((q+1)(q^2+1)\), divisible by four. Thus every
proper \(D\) containing \(L\) lies in a plane parabolic,
since \([T:D]\) divides the squarefree \([T:L]\).

In the upper unitriangular matrices, \(U/[U,U]\)
consists of the three superdiagonal coordinates.
The Bruhat intersection argument gives a unique
Sylow containing \(V\) unless \(f=1\) and \(V\)
is the kernel of one simple coordinate. In the
unique-Sylow case, every plane parabolic containing
\(V\) contains \(U\), which fixes precisely one
plane. For a prime-field coordinate kernel at
node \(i\in\{1,2,3\}\), \(V=O_p(P_{\{i\}})\),
where \(P_{\{i\}}\) is the standard parabolic with
Levi node \(i\). Every Sylow containing \(V\) lies in
\(N_T(V)=P_{\{i\}}\), as the index is \(p\).
If \(i=1\) or \(3\), this parabolic lies in the
standard plane parabolic. Every plane parabolic
containing \(V\) contains one of those Sylows and
must therefore be that same plane parabolic.

For \(i=2\), pick a plane parabolic \(P\) containing
\(L\), then a Sylow of \(P\) containing \(V\). We may
use this as \(U\): all Sylows containing \(V\) are
Sylows in \(P_{\{2\}}\) and conjugate there, so
\(V\) is still the middle coordinate kernel in
coordinates adapted to the new \(U\). Work with
matrix lifts to \(\operatorname{SL}_4(p)\), which
keep the same \(p\)-parts and indices. The radical
\(R\) of \(P\) consists of the upper-right two-by-two
block \(X\), additively. Here \(V\cap R\) is the
kernel of \(X_{21}\), and \(V\) surjects onto a full
Sylow of the block-diagonal Levi. Since \(L\) is
deficient, \(L\cap R=V\cap R\). A block-diagonal
pair \((A,B)\) from the image of \(L\) acts on \(R\)
by \(X\mapsto AXB^{-1}\), preserving this kernel.
Preservation of the kernel of the rank-one
functional \(e_2^* X e_1\) implies that
\(e_2^*A\) and \(B^{-1}e_1\) are proportional to
\(e_2^*\) and \(e_1\), respectively. Thus both
blocks are upper triangular and \(L\) is in a
Borel, in particular in a line parabolic. This
contradicts squarefreeness.

In every remaining case there is a unique plane
parabolic \(P\) containing \(V\). It is also the
unique maximal overgroup of each proper
\(D=K\cap T\): the nonparabolic and other parabolic
types were excluded by the order and index
bounds. Hence \(K\le N_G(P)\) whenever \(D<T\).
This gives a lower branch of cost at most \(1/2\),
and all other overgroups are above \(TH\), also of
cost at most \(1/2\). The missing upper index
uses only unmarked primes. The normalizer cover
therefore clears odd-characteristic type \(A_3\) in
the squarefree minimal-normal comparison.

A capped GAP check in \(\operatorname{SL}_4(3)\)
enumerated all 130 planes. Among the 13 index-three
subgroups of the upper unitriangular group, 12 fixed
one plane and the middle coordinate kernel fixed
four, as predicted.

### The even-characteristic \(\operatorname{PSL}_4\) case

Let \(q=2^f\ge4\), and let \(V,L,U\) be in the
deficiency case. The same maximal-subgroup tables
give the bound \(q^4<q^6/2\) for the defining
part of every nonparabolic maximal subgroup.
The bounded class-\(\mathcal S\) exceptions do
not occur at these \(q\). Since \(q>2\), \(V\)
determines \(U\). Every maximal parabolic containing
\(V\) thus contains \(U\) and is standard.
The indices of the three maximal parabolics,
numbered by the dimension of their invariant space, are
\[
 n_1=n_3=(q+1)(q^2+1),\qquad
 n_2=(q^2+1)(q^2+q+1).
\]
Each has at least two distinct prime factors
because its two displayed factors are coprime
when \(q\) is even. But \([T:B]\) is divisible by
\((q+1)^2\), so \(L\) is in at most two of the
three standard maximal parabolics.

If the set of maximal parabolics containing \(L\)
is a singleton or includes the plane parabolic,
then any automorphism induced by \(K\ge H\) on
\(D=K\cap T<T\) fixes each maximal parabolic
containing \(D\): that set is a nonempty subset of
the set for \(L\), and type 2 is always fixed.
Indeed the induced permutation of building types
is a diagram automorphism of \(A_3\), so it can
only exchange types 1 and 3.
[Graph automorphisms on Grassmannians](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-28/issue-1/The-lattice-of-groups-containing-PSLnq-and-acting-on-Grassmannians/10.1215/ijm/1256046150.pdf#page=1)
Thus each deficient
\(D\) gives \(K\le N_G(P_i)\) for one of at most two
parabolics \(P_i\). Use only branches that contain
\(H\). Their costs are at most \(1/4\) apiece since
\([G:N_G(P_i)]\) is divisible by \(n_i\).
Every full-Sylow intersection gives an overgroup
above \(\langle H,U\rangle\), of cost at most
\(1/2\), with the full-Sylow comparison and
all marks retained.

The remaining case is that \(L\) stabilizes the
standard line and hyperplane, with no invariant
plane. For a deficient \(D\ge L\) properly inside
\(T\), call its set of containing maximal
parabolics its set of types. Both singleton sets
\(\{1\}\) and \(\{3\}\) cannot occur among these
\(D\). To see this, write the functional defining
\(V\) on the three simple coordinates as
\(\lambda_1+\lambda_2+\lambda_3\).
If \(D\) has only type 1, then \(\lambda_1=0\).
Otherwise \(D\cap R=V\cap R\) is a hyperplane
in the radical \(R\) of \(P_1\), and the projected
subgroup in the \(\operatorname{GL}_3(q)\) Levi has
a full Sylow. Its projective image cannot fix a
line or plane, since that would give \(D\) an
additional invariant space above the fixed line.
By the full-Sylow Tits lemma it contains
\(\operatorname{PSL}_3(q)\): a proper intersection
with that simple group has a canonical proper
parabolic closure, which the projective image
normalizes. Perfection then gives
\(\operatorname{SL}_3(q)\) in the Levi image, and its
natural or dual action on \(R\) is transitive on
nonzero vectors. This contradicts the invariant
proper nonzero subgroup \(D\cap R\).
Dually a sole type 3 forces \(\lambda_3=0\).

If both singleton sets occurred, only
\(\lambda_2\) would be nonzero. Consider the
supposed type-1-only subgroup again. Now it
contains the radical of \(P_1\) and maps to a
deficient subgroup of the Levi, with the
functional supported on its first simple node.
The projective Levi intersection with
\(\operatorname{PSL}_3(q)\) has the same Sylow
deficiency, since the diagonal quotient and
scalar kernel have odd order. The rank-two
calculation above places this intersection in the
unique parabolic whose radical is contained in
its Sylow subgroup \(V\) projected to the Levi.
In the three-dimensional quotient this is the
line parabolic, corresponding to the global
standard plane. This intersection therefore fixes
a quotient line, and it fixes only one since its
Sylow subgroup does. The projective Levi image
normalizes the intersection and fixes that
quotient line as well. This gives a second type,
a contradiction.

Thus when the set for \(L\) is \(\{1,3\}\), at
most one singleton type needs its own normalizer
branch. Every deficient \(D\) having both types
gives \(K\) in the stabilizer of the unordered pair
of parabolics. Its intersection with \(T\) is
\(P_1\cap P_3\), of index
\((q+1)(q^2+1)(q^2+q+1)\). The pair stabilizer
costs at most \(1/8\) because these factors are
pairwise coprime and each exceeds one. Together
with the possible singleton branch and the
full-Sylow branch the total cost is at most
\(1/8+1/4+1/2\). This completes the cover.
The group \(\operatorname{PSL}_4(2)\cong A_8\)
was covered by the alternating comparison.

### Parabolic containment in type A at every rank for \(q>2\)

For \(n\ge4\), \(q=p^f>2\), every proper subgroup of
\(\operatorname{PSL}_n(q)\) containing an index-\(p\)
subgroup of a defining Sylow lies in a maximal
parabolic. In fact, it suffices to contain the
commutator subgroup of that Sylow. We prove the
claim in \(\operatorname{SL}_n(q)\) by taking the
full inverse image, since the center has order
prime to \(p\). Write \(U\) for the upper
unitriangular group and \(M=[U,U]\). The
elementary matrix commutator relations give that
\(M\) is generated by the full root groups
\(X_{ij}=\{1+aE_{ij}:a\in\mathbb F_q\}\) for
\(j-i\ge2\), and its order is
\(q^{(n-1)(n-2)/2}\).

Suppose an overgroup \(D\) of \(M\) acts irreducibly.
It cannot permute a direct sum of \(t>1\) equal
blocks of dimension \(d=n/t\). For a transvection
permuting such blocks nontrivially, a moved cycle
of length \(p\) contributes at least \((p-1)d\)
to the rank of \(g-1\). Thus only \(p=2,d=1\)
can allow such a permutation, necessarily a
single transposition. In this case the image of
a root group in the block permutation group
has size at most two: distinct commuting
transpositions are disjoint and their product
is not a transposition. The kernel in the
block-diagonal group has odd order, and a full
root group has size \(q>2\). This excludes this
block system. In all other cases each root group
preserves the blocks individually, which would
put \(M\) in the block-diagonal group. Its
\(p\)-part is \(q^{td(d-1)/2}\), strictly below
\(|M|\) since \(d\le n/2\) and \(n\ge4\).

Let \(N\triangleleft D\) be generated by all the
transvections of \(D\). The restriction of the
natural irreducible \(D\)-module to \(N\) is
semisimple: the sum of all the \(D\)-conjugates
of any simple \(N\)-submodule is the whole
module. The isotypic components are permuted
by \(D\), so there is just one component by the
block argument. If its multiplicity is \(m\),
the rank of \(g-1\) for \(g\in N\) is a multiple
of \(m\). Because \(N\) contains transvections,
\(m=1\). Hence \(N\) is irreducible.

The Kantor list now applies. A full \(X_{ij}\)
excludes a proper subfield group: after any
change of basis, if the matrices \(1+aE_{ij}\)
are defined over a subfield, the ratio of
corresponding nonzero entries of their rank-one
differences from the identity recovers every
ratio of nonzero parameters. In a projective
subfield description the scalar on a
transvection is already in the subfield, since
it is the unique eigenvalue of the subfield
representative. Preservation of a nondegenerate
alternating or hermitian form would force the
axis of every transvection to be the orthogonal
hyperplane of its direction. Indeed a fixed
vector is orthogonal to the difference between
a moved vector and its image, a nonzero vector
in that direction. But \(X_{13}\) and \(X_{14}\)
have the same direction and different axes.
This excludes symplectic and unitary groups
and also the even-characteristic orthogonal
groups, via their polar forms. Monomial groups
have a block system and cannot contain \(M\)
by the root-group argument. The only other
entry with \(n\ge4\) and \(q>2\) has \(n=6,q=4\)
and is a triple cover of \(\operatorname{PSU}_4(3)\),
whose 2-part is only \(2^7\), below
\(|M|=2^{20}\). The list therefore forces
\(N=\operatorname{SL}_n(q)\), contrary to properness.
[Kantor's list in Eberhard, Theorem 1.4](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/591049454/Diameter_of_classical_groups_generated_by_transvections.pdf#page=5)
[ATLAS order for the exceptional group](https://brauer.maths.qmul.ac.uk/Atlas/clas/U43/U43.html)

Thus the classification of maximal subgroups is
unnecessary for parabolic containment in all
these type-A cases. The remaining squarefree
comparison in ranks above three is to cover the
parabolics and their flags when more than two
maximal types can contain \(L\).

### The type-A normalizer cover over nonprime fields

The squarefree minimal-normal comparison clears
\(T=\operatorname{PSL}_n(q)\) for \(n\ge4\) and
\(q=p^f\) with \(f>1\). Keep the deficiency setup
\(L=H\cap T\), \(V\) Sylow in \(L\), and \(V\)
of index \(p\) in \(U\). The Sylow \(U\) is unique
by the Bruhat bound. Let \(S\) be the nonempty
support of the functional defining \(V\) on
\(U/[U,U]\cong\mathbb F_q^{n-1}\).

For a proper deficient intersection \(D=K\cap T\),
take the flag of all its invariant subspaces in
the natural module. These are standard subspaces:
any of their stabilizers contains \(V\), hence
contains its unique extending Sylow \(U\).
The flag is nonempty by parabolic containment.
Let \(P\) be its stabilizer, \(R\) its unipotent
radical, and \(A\) the block-diagonal image of
\(D\) in the Levi. Work with full matrix inverse
images for these calculations. Each block
projection of \(A\) is irreducible, since an
invariant subspace in a consecutive quotient
would refine the flag.

If the projection to a block contains a full
unipotent Sylow, it contains the special linear
group on that block. To see this, intersect its
projective image with the projective special
linear group. A proper intersection containing
a full Sylow would have a canonical proper
parabolic closure by the full-Sylow lemma.
The projective image normalizes that closure
and is therefore reducible. If instead the
projective intersection is full, perfection
lifts it to the special linear group. This
applies also to blocks of size two since
\(q\ge4\). Furthermore, whenever the projection
contains the special linear group, the
corresponding embedded special linear factor
lies in \(A\) itself. The subgroup of \(A\)
supported in just that factor is normalized by
the projection, and contains a nontrivial
unipotent: an individual simple root group in
the block meets \(V\) in at least \(q/p>1\)
elements. Simplicity modulo the center and
perfection now give the isolated factor.

First suppose \(R\not\le V\). The image of \(V\)
in the Levi is full, and \(D\cap R=V\cap R\).
Consider a supported node \(s\) on a block
boundary. If either adjacent block has size at
least two, the reflection in its adjacent
simple root sends \(X_{s,s+1}\) into a nonsimple
positive root group in \(R\). The isolated
special linear factor in \(A\) gives a lift of
this reflection representative in \(D\), up to a
radical element. Inner conjugation by an element
of \(R\) preserves the index-\(p\) subgroup
\(V\cap R\). The reflection itself must then
preserve that subgroup, which is impossible
since it sends the entire supported root group
into it. Thus each supported boundary is
between two singleton blocks.

There are also no supported nodes internal to
a block in this case. On \(D'=[D,D]\), the
diagonal entries of singleton blocks are one,
so at each supported boundary the superdiagonal
entry between those singletons is an additive
homomorphism. It vanishes on \(D''\). The Levi
image of \(D''\) is the full product of special
linear factors, since the quotient of the Levi
by that product is abelian and the factors
are perfect. Hence \(V\cap D''\), a Sylow of
\(D''\), maps onto the full unipotent subgroup
of that product. All its supported boundary
coordinates vanish. The functional vanishes
on \(V\cap D''\), so its restriction to the
internal coordinates of the blocks vanishes
on their full unipotent subgroup and is zero.
In particular, for every \(s\in S\), the flag
of \(D\) contains dimensions \(s-1,s,s+1\),
omitting 0 and \(n\).

Now suppose \(R\le V\). If every block projection
is full in its defining Sylow, the isolated
factor argument shows that \(D\) has a full
Sylow, a contradiction. So one block has
deficiency. Projecting the single hyperplane
shows that \(S\) is entirely inside that block.
The block cannot have size at least three. In
size at least four the transvection containment
argument above works for a subgroup of
\(\operatorname{GL}\) as well: its normal subgroup
generated by transvections lies in
\(\operatorname{SL}\), and every other step
uses only the action on the natural module.
For size three use the \(\operatorname{PSL}_3\)
parabolic containment above on the projective
intersection with \(\operatorname{PSL}_3\).
The Sylow is still deficient in the block
projection, so the intersection is proper.
Any maximal parabolic containing it contains
the unique Sylow extending its deficient
Sylow. There is at most one parabolic of each
type containing it, and the projective Levi
projection preserves types and normalizes
the intersection. It therefore fixes one
of the proper subspaces, contradicting
irreducibility. The deficient block must have
size two, so \(S=\{s\}\) and the flag has the
two bounding dimensions \(s-1,s+1\).

In either case \(D\) lies in the standard
parabolic \(Q\) of the flag at all dimensions
\(s-1,s+1\) for \(s\in S\) in \([1,n-1]\).
This flag is nonempty since \(n\ge4\).
The normalizer of \(V\) in \(G\) normalizes
\(U\) and acts on the simple-root coordinates
of \(U/[U,U]\) by diagonal and field maps
and possibly diagram reversal. It preserves
\(S\) as a set, and hence normalizes \(Q\),
since reversal takes the two bounding dimensions
of a node to those of its reversed node.
Frattini gives \(K=D N_K(V)\), placing all
deficient intersections in \(N_G(Q)\). Full-Sylow
intersections are above \(\langle H,U\rangle\).
The two comparison costs are at most \(1/2\)
each, and the upper index over \(H\) is
unmarked. This proves the claimed cover.

### Prime fields with more than one supported node

The preceding type-A cover extends to \(q=p\ge5\)
when the functional defining \(V\) has at least
two supported nodes. The Bruhat intersection
bound gives a unique \(U\) in this case too:
another extending Sylow could meet it in
index \(p\) only at Weyl length one, when their
intersection is the kernel of one simple
coordinate. Use the same invariant flag of
\(D\) and the notation \(P,R,A,S\) above.

If \(R\not\le V\), the proof is unchanged except
for the source of the isolated Levi factors.
The actual Levi image of \(V\) is the full
product of unipotent Sylows, and thus contains
the individual simple root groups in each
factor. The normal intersection argument
isolates the special linear factors. The
reflection and second-derived-subgroup
arguments then make every supported node a
boundary between singleton blocks.

Suppose \(R\le V\). If any block projection
is deficient, all support must lie in that
block, so it has size at least three. In size
at least four the transvection containment
argument excludes irreducibility. In size
three the prime-field \(\operatorname{PSL}_3\)
parabolic containment applies, with unique
extending Sylow because the support has two
nodes. Intersecting with the projective special
linear group gives the same contradiction to
irreducibility as over a nonprime field.
Thus all projections contain full Sylows and
therefore their special linear groups.

Every factor of size at least three is then
isolated in \(A\): a full nonsimple root group
supported in that block lies in \(V\), and its
presence in the normal intersection with the
embedded special linear factor suffices.
If a supported internal node lay in such a
block, the image of \(V\), which is a Sylow of
\(A\) because \(R\le V\), would intersect the
normal isolated factor in its full unipotent
Sylow. This contradicts the nonzero functional
on that node. Thus every supported node lies
inside a block of size two. There is no need
to isolate the size-two factors. The flags
again contain dimensions \(s-1,s+1\) for
all supported \(s\), and the same two branches
complete the comparison.

For a prime-field functional supported only at
\(s\), the same block analysis still supplies the
two bounding dimensions for each deficient
intersection: choose an extending Sylow inside
its invariant flag stabilizer and use the panel
of the rank-one parabolic with Levi node \(s\).
The panel Sylows share the two bounding
dimensions and their common radical \(V\).
In the case \(R\le V\) the block containing
\(s\) is either deficient or has full projection.
If it has size at least three, the former case
is excluded by parabolic containment and the
latter by isolation of its special linear
factor. In size three the proper deficient intersection
of the block projection with the projective special
linear group lies in the radical parabolic by the
prime-field calculation above. The radical fixes
a unique invariant subspace of its own type, so
the projective Levi image normalizing that
intersection preserves this unique subspace.
This again forces reducibility of the projection. Thus the
lower normalizer branch exists for a prime-field
coordinate kernel as well. The remaining
difficulty is covering full-Sylow overgroups
across the different chambers of the panel.

There is one immediate upper cover when \(L\)
fixes no dimension-\(s\) space on the panel.
Indeed every dimension-\(s\) space invariant under
\(V\) belongs to that panel: its stabilizer
contains a Sylow extending \(V\), and every such
Sylow is in the rank-one parabolic \(P_{\{s\}}\).
A proper full-Sylow intersection \(D\) contains
one such \(U'\). Its parabolic closure relative
to \(U'\) must have \(s\) in its Levi, since
otherwise \(D\), hence \(L\), fixes the
dimension-\(s\) space of that chamber.
Consequently \(D\) contains the normal closure
of \(U'\) in \(P_{\{s\}}\). This normal closure
is independent of the chamber because the
panel Sylows are conjugate under \(P_{\{s\}}\).
It also lies in any intersection equal to
\(T\). All full-Sylow overgroups are thus in
one branch above the subgroup generated by
\(H\) and this common normal closure. The
index over \(H\) is divisible by the unmarked
prime \(p\), so the lower and upper costs
are at most \(1/2\) each.

Finally assume \(L\) fixes at least one panel
space, and let \(Y\) be the set it fixes.
The projective action of \(Q\) on its
two-dimensional section contains
\(\operatorname{PSL}_2(p)\). A trivial projective
image of \(L\) would give a factor of four in
\([Q:L]\). Thus \(|Y|\le2\). Since \(L\) lies
in a chamber-space stabilizer inside \(Q\),
the index \([T:L]\) is divisible by \(p+1\).
When \(s\) is not central in the diagram,
\(TH\) preserves types because \(H=L N_H(V)\)
and the normalizer of \(V\) fixes the panel type.
Then \([G:TH]\) is odd by squarefreeness, so all of
\(G\) preserves types. When \(s\) is central,
the two bounding dimensions are preserved as
a set even under reversal. In both cases a
full-Sylow \(D\) inside \(Q\) contributes to the
lower normalizer branch: it has a unique
invariant subspace in each bounding dimension,
and \(K\) normalizes \(D\).

For full-Sylow \(D\) whose closure has \(s\) in
its Levi, take the branch above \(H\) and the
common normal closure of a panel Sylow in
\(P_{\{s\}}\), as before. In this case its index
over \(H\) is divisible by \(p(p+1)\). The normal
closure acts transitively on the panel, so
intersection with the stabilizer of any
member of \(Y\) costs \(p+1\), and that
stabilizer contains the Sylow of the chamber,
giving the factor \(p\) over its intersection
with \(L\).

For any other full-Sylow \(D\) outside \(Q\),
its closure fixes a dimension-\(s\) space
\(y\in Y\). Choose the unique panel Sylow \(U_y\)
of that chamber. The closure must have at
least one bounding node \(i=s-1\) or \(s+1\)
in its Levi, since otherwise it is inside
\(Q\). It then contains the rank-one parabolic
of node \(i\) relative to \(U_y\), so \(D\)
contains the normal closure of \(U_y\) in that
rank-one parabolic. For each pair \((y,i)\)
use the branch generated by \(H\) and
that normal closure. Its index over \(H\)
is again divisible by \(p(p+1)\), this time
using the dimension-\(i\) stabilizer of
the chamber, which contains \(L\) because
\(i\) is a bounding dimension. The same
panel-transitivity and Sylow argument
gives the two factors. The branches lie
inside \(TH\), so their indices over \(H\)
are unmarked, and all have a full Sylow.
The common upper branch includes all
overgroups containing \(T\).

For \(p\ge5\), a squarefree \(p+1\) has at
least two distinct prime factors: it is
even and greater than two. Thus each
upper branch costs at most \(1/8\).
For an interior node there are at most
four pair branches plus the common
upper branch. The lower branch costs
at most \(1/4\), because its index is
divisible by the flag index with two
bounding dimensions, itself squarefree
and a product along a chain of length
two. For an end node there are only
two pair branches plus the common
upper branch, and the lower costs at
most \(1/2\). Both totals are at most
\(7/8\). This completes the prime-field
type-A comparison for \(p\ge5\) in all
ranks under consideration.

### The type-A comparison over the field of three elements

The prime-field flag proof extends to \(p=3\).
An irreducible two-dimensional Levi projection
with a full Sylow contains \(\operatorname{SL}_2(3)\):
its projective intersection with \(A_4\) must
be full, since the only proper subgroups of
\(A_4\) containing a Sylow three subgroup fix
its unique projective fixed point. A subgroup
surjecting from \(\operatorname{SL}_2(3)\) to
\(A_4\) is the whole special linear group. A
complement to its center would contain an
involution different from \(-I\), whereas
\(-I\) is the only involution in
\(\operatorname{SL}_2(3)\). Also a normal
subgroup of \(\operatorname{SL}_2(3)\) containing
a nonidentity unipotent is the whole group:
the images of its conjugate order-three
elements generate \(A_4\), and the same
central argument applies. This permits the
isolation of a size-two factor whenever the
Levi image of \(V\) is full.

In fact the case \(R\not\le V\) cannot occur
over this field. The reflection argument
still forces a supported boundary to
separate two singleton blocks. Merging
those blocks gives a larger parabolic, and
its index over the original parabolic is
\(p+1=4\), contrary to squarefreeness.
The argument therefore needs no second
derived subgroup of a size-two Levi.

When \(R\le V\), the arguments for both mixed
and single-node support use isolated factors
only for blocks of size at least three. They
work unchanged at \(p=3\), using the
\(\operatorname{PSL}_3(3)\) containment already
checked above. Thus any deficient intersection
is in the same flag normalizer. Mixed support
has a unique extending Sylow and the usual
full-Sylow upper branch. In the single-node
case \(L\) cannot fix a panel space, since
its stabilizer in \(Q\) has index \(p+1=4\).
The common upper branch for an empty fixed
panel set therefore applies. This completes
type A over \(\mathbb F_3\).

### Parabolic containment over the field of two elements

For \(n\ge5\) the transvection containment result
for \(\operatorname{PSL}_n(q)\) extends to \(q=2\).
The proof excluding an imprimitive action
with blocks of dimension at least two is
unchanged. For blocks of dimension one the
whole block stabilizer is a permutation group
of order \(n!\), with 2-part at most
\(2^{n-1}\), below
\(|[U,U]|=2^{(n-1)(n-2)/2}\).
The same restriction argument makes the
normal subgroup generated by transvections
irreducible. The forms and proper subfields
are excluded as above. In Kantor's list the
additional symmetric groups have order at
most \((n+2)!\). For \(n=5\), its 2-part
is \(2^4<2^6=|[U,U]|\). For \(n\ge6\), the
2-part is at most \(2^{n+1}\), still below
\(|[U,U]|\). The remaining entries are
excluded by the same arguments or have
field size different from two. Thus every
proper overgroup containing \([U,U]\)
is parabolic-contained over \(\mathbb F_2\)
as well. The smaller simple cases were
handled by \(\operatorname{PSL}_3(2)\cong
\operatorname{PSL}_2(7)\) and
\(\operatorname{PSL}_4(2)\cong A_8\).
The binary higher-rank interval comparison
still requires a normalizer cover.

### Binary type A with more than one supported node

The binary higher-rank comparison works for mixed
support as well. If a binary Levi projection in
size two is irreducible and contains a full
unipotent Sylow, it is \(\operatorname{GL}_2(2)=S_3\):
it contains an involution and cannot be the
order-two point stabilizer. The conjugates
of any such involution generate \(S_3\).
Thus when \(R\not\le V\), the full Levi image
of \(V\) permits isolation of every special
linear factor and the reflection argument forces
each supported boundary to separate singleton
blocks.

The second derived subgroup argument on
supported boundary entries still works, with
one modification. The Levi image of \(D''\)
contains every isolated factor of size at
least three, since each is perfect. Its
projection to every size-two block is
trivial since \(S_3''=1\). Hence the Sylow
\(V\cap D''\) has zero supported boundary
coordinates and zero internal coordinates
in size-two blocks. It projects onto a
full unipotent Sylow in the product of
the larger factors. The functional
vanishes on \(V\cap D''\), so all
internal support is in size-two blocks.
Thus every supported node again belongs
either to a size-two block or to the
boundary between two singleton blocks,
and contributes the two bounding
dimensions to the flag.

For \(R\le V\), the same projection argument
as over odd prime fields works. A deficient
size-three block projection is proper and
contains a Sylow subgroup of order four.
The maximal subgroup list of
\(\operatorname{PSL}_3(2)\) has only the
two parabolics and the odd-order
Frobenius group as possibilities, so
the projection would be reducible.
Larger deficient blocks are excluded
by binary parabolic containment, and
full projections in blocks of size
at least three can be isolated using
a nonsimple root. Thus all support
is inside size-two blocks.
[ATLAS maximal subgroup list](https://brauer.maths.qmul.ac.uk/Atlas/lin/L32/)

With mixed support, the extending Sylow
is unique by Bruhat length, giving the
same lower flag-normalizer branch and
upper branch above \(\langle H,U\rangle\).
For a binary single-node functional,
the same reasoning also proves the lower
branch using the common two bounding
dimensions of the panel. The upper
cover still needs a bound when \(L\) fixes
panel spaces. Unlike the odd-prime case,
a trivial projective image in the
two-dimensional section is compatible
with the squarefree factor \(6\).

### The binary single-node upper comparison

Let \(T=\operatorname{PSL}_n(2)\), \(n\ge5\),
and let \(V\) be the kernel of the coordinate
at node \(s\). The deficient branch is already
covered by the normalizer of the flag at
the bounding dimensions \(s-1,s+1\), omitting
0 and \(n\). For the full-Sylow part we can
count the possible intersections directly.

The panel Sylows extending \(V\) have the
same flag outside dimension \(s\), and the
three choices at dimension \(s\) are the
three lines of the two-dimensional section.
Any \(V\)-invariant proper nonzero subspace is
in one of those flags: its stabilizer has
full defining Sylows, so it contains a
Sylow extending \(V\). Let \(F\) be the set
of invariant dimensions of \(L\) outside
dimension \(s\), let \(m=|F|\), and let \(y\)
be the number of dimension-\(s\) spaces
fixed by \(L\). The last number is 0, 1
or 3, since a subgroup of \(S_3\) fixing
two points fixes the third. The flag at
\(F\) contains the bounding dimensions
and has stabilizer \(P_F\ge L\).

In the binary group \(B=U\), so a full-Sylow
intersection \(D<T\) is itself a parabolic
by the full-Sylow lemma, with \(N_T(D)=D\).
The same equality holds for \(D=T\).
Thus \(D\) is determined by its invariant
flag, and there are at most
\((1+y)2^m\) choices including \(T\):
a subset of \(F\), with either no space
or one of the \(y\) spaces at dimension
\(s\). For each choice of \(D\), an overgroup
\(K\ge H\) is uniquely specified by its image
in \(G/T\). Indeed \(K\le N_G(D)\), and
\(N_G(D)/D\) injects into \(G/T\).
Taking the inverse image of the specified
quotient subgroup therefore recovers \(K\).

Put \(t=[T:L]\). There are at least \(m+1\)
distinct primes in \([T:P_F]\).
At least one bounding dimension is between
2 and \(n-2\) since \(n\ge5\).
Start the flag chain with that dimension,
say \(k\). The Gaussian binomial index of
its stabilizer contains both
\(\Phi_n(2)\) and \(\Phi_{n-1}(2)\): neither
occurs in the denominator of the formula
since \(k,n-k\le n-2\). Both values exceed
one, and they are coprime here because the
index is squarefree. Each of the remaining
\(m-1\) dimensions contributes an additional
prime along the strict flag chain, distinct
by the same squarefreeness.
The factor \([P_F:L]\) contributes the new
prime 2 by Sylow deficiency. When \(y=3\),
it also contributes the new prime 3,
since \(P_F\) acts as \(S_3\) on the section
and \(L\) fixes the three lines.
Consequently
\[
 (1+y)2^m\le\tfrac12\,2^{\omega(t)}
\]
in all three cases.

The smaller quotient interval
\([HT/T,G/T]\) supplies a weighted
comparison. For a fixed quotient subgroup
the marked weight of each overgroup above
it is the quotient weight, since the
additional index \([D:L]\) divides \(t\)
and all marked primes occur in the
coprime quotient index. Multiply the
quotient comparison by \(C_t\).
Its weighted count is \(2^{\omega(t)}\)
times the quotient comparison, so the
full-Sylow portion costs at most \(1/2\).
The deficient normalizer branch also costs
at most \(1/2\). This completes the binary
coordinate-kernel case and the
squarefree type-A reduction.

### Parabolic containment for odd-characteristic symplectic groups

Let \(T=\operatorname{PSp}_{2n}(q)\), \(n\ge2\),
with \(q\) odd. Every proper overgroup of an
index-\(p\) subgroup \(V\) of a defining Sylow
\(U\) is parabolic-contained. Work in the
symplectic matrix group, whose center
has order prime to \(p\).

In standard coordinates the long roots
\(2e_i\) for \(i<n\) and the roots
\(e_i+e_j\) with \(i<j<n\) are nonsimple.
Their full root groups lie in \([U,U]\):
the type-\(C_n\) Chevalley commutator
formula gives each successive root
group in descending height using
coefficients \(1\) or \(2\), nonzero in
odd characteristic. On the first
\(n-1\) isotropic basis vectors these
root groups generate the symmetric
upper-right shears on their span
\(E\). Thus \(V\) contains the full
symplectic transvection group in every
direction in \(E\).

Suppose an overgroup \(D\) of \(V\)
acts irreducibly, and let \(N\) be
its normal subgroup generated by
transvections. Restriction to \(N\)
is semisimple by the sum-of-conjugates
argument above. The isotypic components
are permuted transitively by \(D\).
A rank-one difference from the identity
acts nontrivially on only one component,
and there its rank is a multiple of
the multiplicity. Thus all component
multiplicities are one. Each component
is nondegenerate for the symplectic
form: a transvection acting in it fixes
every other component, so its direction
is orthogonal to the others. Conjugates
under \(N\) of that direction span the
component by irreducibility. Every
component has such a transvection by
transitivity under \(D\).

All nonzero vectors of \(E\) occur as
directions, so \(E\) lies in a single
component by taking sums of vectors.
If \(n\ge3\), a nondegenerate component
containing \(E\) has dimension at least
\(2(n-1)>n\), which rules out multiple
components of equal size in dimension
\(2n\). For \(n=2\) the only decomposed
case has two symplectic planes, whose
set stabilizer has \(p\)-part \(q^2<q^4/p\).
Thus \(N\) is irreducible in all cases.

Kantor's list forces \(N=\operatorname{Sp}_{2n}(q)\).
A full transvection group in one direction
excludes proper subfield groups by the
parameter-ratio argument. It excludes
unitary groups because the coefficients
of transvections preserving a fixed
hermitian form in a fixed direction and
axis satisfy a nontrivial trace-zero
condition over the quadratic subfield,
so at most \(\sqrt q\) are possible.
The special linear group cannot preserve
the alternating form in dimension at
least four: it has transvections with
the same direction and different axes.
The other entries of the list require
even characteristic or dimension two.
This proves an irreducible overgroup
is the whole group.
[Kantor's list in Eberhard, Theorem 1.4](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/591049454/Diameter_of_classical_groups_generated_by_transvections.pdf#page=5)

A reducible overgroup preserves a proper
nonzero subspace. If this subspace were
nondegenerate, the overgroup would lie
in a product of two symplectic groups
on dimensions \(2a,2(n-a)\), with
\(p\)-part \(q^{a^2+(n-a)^2}<q^{n^2}/p\).
Thus its radical is nonzero and is a
proper invariant totally isotropic
subspace. This gives containment in a
maximal parabolic.

### The odd nonprime-field symplectic comparison

The type-A flag method now clears the
squarefree symplectic case when \(q=p^f\)
is odd and \(f>1\). Use the unique
Sylow extending \(V\) and the flag of
all invariant totally isotropic spaces
of a proper deficient intersection
\(D=K\cap T\). The standard Levi of
its stabilizer has general linear
blocks and a possible final symplectic
factor. The projected general linear
blocks are irreducible, and the final
factor has no proper invariant totally
isotropic space, by maximality of the
flag. A projection with full Sylow must
contain its special linear or symplectic
derived group by the full-Sylow lemma.
For a general linear projection apply
the lemma to the intersection in the
projective special linear group as in
type A. The individual derived factors
can be isolated in the Levi image:
each meets the projected \(V\) in a
nonidentity simple-root element since
\(q/p>1\), and the factor is perfect
and simple modulo center.

Let \(J\) be the Levi nodes of this
flag and let \(S\) be the support of
the functional defining \(V\).
If \(V\) misses part of the unipotent
radical, its Levi projection is full.
A supported omitted simple root cannot
have a neighbor in \(J\), since the
neighbor reflection sends its root
group into a nonsimple positive root
group in the radical, contradicting
invariance of the radical hyperplane.

In this case no supported node belongs
to \(J\) either. For a supported omitted
root \(s\), its simple coordinate on the
radical is additive and invariant under
the derived Levi. To verify invariance,
use the positive and negative Levi
root generators and the Chevalley
commutator formula. A term changing
the coordinate at \(s\) would have
to come from a positive radical
root of the form \(s+j\beta\), with
\(\beta\) a positive Levi root and
\(j>0\). Such a root cannot exist:
the support of a root is connected,
whereas \(s\) has no neighbor in
\(J\). Positive-root commutators
cannot lower height to a simple root.
The torus quotient of the Levi is
abelian, so the Levi image of \(D'\)
is in the derived Levi. The supported
omitted coordinates therefore give
additive homomorphisms on \(D'\)
via the radical coordinates in its
Levi decomposition. They vanish on
\(D''\). The Levi image of \(D''\)
contains the entire derived Levi,
which is perfect, so a Sylow
\(V\cap D''\) projects onto all its
unipotent coordinates. As in type A,
the defining functional on those
internal coordinates must vanish.
Every supported node is therefore
omitted together with all its neighbors.

If the radical lies in \(V\), either all
block projections are full, which
would make \(D\) full, or one block
contains the entire support and is
deficient. The latter block must
have rank one. Larger general
linear blocks are excluded by the
type-A containment above, including
the projective rank-two argument,
and larger symplectic blocks by the
odd-characteristic containment just
proved. Thus in this case the
supported node is a rank-one Levi
component and all its neighbors
are again omitted.

For each supported node take its
neighbors in the type-C diagram.
Together these specify a nonempty
standard isotropic flag stabilized
by every deficient \(D\). The
normalizer of \(V\) normalizes its
unique Sylow and preserves the
support and its neighbor set,
hence normalizes the flag stabilizer.
The same Frattini argument and
full-Sylow upper branch prove the
two-branch weighted comparison.

### The symplectic cover over odd prime fields

The neighbor-flag argument also works for
\(q=p\) odd. For mixed support the extending
Sylow is unique by Bruhat length, as in type A.
For support at just \(s\), the kernel is the
radical of the standard rank-one parabolic
\(P_{\{s\}}\), whose radical normalizer is
itself. The Sylows extending \(V\) are the
Sylows in this parabolic and correspond to
its \(p+1\) chambers. Relative to any of them
the functional still has support \(\{s\}\).
Given a deficient intersection, take an
extending Sylow in the stabilizer of its
invariant isotropic flag. All the panel
Sylows agree outside dimension \(s\), so
any forced neighbor dimensions are the
same for these choices.
[Normalizer of a parabolic radical, Lemma 2.10](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1057-1.pdf#page=6)

If the flag radical is missing from \(V\),
the projected \(V\) is full and already
contains each isolated Levi Sylow. The
isolation and reflection arguments
therefore apply despite the loss of entire
root groups in \(V\) before projection.
For \(p\ge5\) the second derived subgroup
argument is unchanged. For \(p=3\) the
size-two Levi factors with full projection
contain \(\operatorname{SL}_2(3)\) and
can be isolated by the ternary type-A
argument, so the reflection obstruction
still works. In this case the presence
of a supported omitted node with no
neighbor in the Levi gives an index
\(p+1=4\) by adjoining it as a new
isolated Levi node, contrary to
squarefreeness. The radical-missing
case is thus impossible at \(p=3\).

If the flag radical is contained in \(V\),
a deficient projection must contain all
support. A component of rank at least
two cannot be deficient and preserve
the maximality of the flag, by the
type-A or symplectic containment result.
For the three-dimensional linear
component, use the same projective
argument as in prime-field type A,
including the unique invariant space
of the radical's type in the pure
coordinate case. Any full projection
in rank at least two can be isolated
using a nonsimple root, which lies
in \(V\) with full parameters. A
supported internal node in such a
component would contradict the
full Sylow of this isolated factor.
Thus all support lies in rank-one
components, even if their projections
are coupled. All neighbors of supported
nodes are again outside the Levi.

With mixed support this proves the
two-branch comparison as before.
For single-node support, use the flag
stabilizer \(Q\) of all neighbors of
\(s\) for the lower branch. It
contains the common rank-one panel.
The full-Sylow calculation from
prime-field type A applies to this
panel with no diagram-reversal
case, since odd-characteristic
symplectic automorphisms preserve
types. If \(L\) fixes no panel
chamber space, every full-Sylow
intersection contains the normal
closure of a panel Sylow in
\(P_{\{s\}}\), giving the common
upper branch. This always occurs at
\(p=3\), since the index of a panel
space stabilizer in \(Q\) is divisible
by four. The standard stabilizer of a panel
space in \(Q\) is obtained by deleting
the isolated node \(s\) from its Levi,
so this index is \(p+1\).

If \(p\ge5\) and the set of fixed
panel spaces is nonempty, it has at
most two members. The group \(Q\)
preserves this panel, because its
Levi at \(s\) is an isolated factor
and its radical lies in the radical
of \(P_{\{s\}}\). Its rank-one
projective action contains
\(\operatorname{PSL}_2(p)\), so a
trivial image of \(L\) would give a
factor of four in the index.
For each fixed space and each
neighbor of \(s\) use the branch
generated by \(H\) and the normal
closure of that chamber Sylow in
the neighbor's rank-one parabolic.
Also use the common upper branch
above the normal closure in
\(P_{\{s\}}\). The proof of the
indices divisible by \(p(p+1)\)
is the same transitivity and
Sylow calculation as in type A.
Every full-Sylow intersection
outside \(Q\) drops a neighbor
dimension or has \(s\) in its
Levi, so one of these branches
covers it. Those inside \(Q\)
have a unique invariant space of
each neighbor dimension, so their
overgroups normalize \(Q\).
There are at most five upper
branches of cost \(1/8\) for an
interior node, with lower cost
\(1/4\), or at most three for an
end node, with lower cost
\(1/2\). In either case the cost
is below one. This completes the
squarefree symplectic comparison
in odd characteristic.

### Symplectic parabolic containment over even fields of size at least four

Let \(q\ge4\) be even and \(n\ge3\).
Write \(E\) for the standard maximal
isotropic space, of dimension \(n\).
The Siegel radical inside \(U\) is the
additive group of symmetric matrices.
The restriction to it of the functional
whose kernel is \(V\) can be written
\(X\mapsto\operatorname{Tr}_{q/2}(\ell(X))\)
for a linear functional \(\ell\) over
\(\mathbb F_q\), by nondegeneracy of
the trace pairing. In each direction
\(v\ne0\) of \(E\), a transvection
with parameter \(a\) is the shear
with matrix \(avv^{\mathsf T}\).
At least \(q/2\) parameters belong
to \(V\), so every direction occurs.
Moreover the homogeneous quadratic
polynomial \(\ell(vv^{\mathsf T})\)
has a nonzero zero in \(E\) by
Chevalley–Warning, since \(n>2\).
The corresponding direction has
a full transvection group in \(V\).

If an overgroup \(D\) were irreducible,
the isotypic-component argument for
odd \(q\) applies unchanged to its
normal transvection subgroup \(N\).
The common component containing
all directions of \(E\) is
nondegenerate and has dimension
at least \(2n\). Thus \(N\) is
irreducible. A full transvection
group excludes subfield and unitary
groups as before. It also excludes
orthogonal groups, since a
transvection preserving a quadratic
form over an even field in a fixed
direction has at most one nonzero
parameter: substituting its shear
into the quadratic form gives
\(a^2 Q(v)+a=0\) when the axis is
the polar hyperplane of \(v\).
A monomial group cannot contain
a full transvection group of order
\(q>2\), by the commuting transposition
argument in type A. The linear
group is excluded by preservation
of the alternating form. Thus the
only proper possibility in
Kantor's list is the exceptional
triple cover of \(\operatorname{PSU}_4(3)\)
in dimension six over \(\mathbb F_4\).

In that exceptional case the
centralizer of \(N\) in the ambient
symplectic group is trivial. A
commuting map preserves the
direction of a transvection, so
has an eigenvalue over the ground
field, and its eigenspace is
\(N\)-invariant. Irreducibility
makes the map scalar, and a
symplectic scalar in characteristic
two is the identity. Thus \(D\)
embeds in \(\operatorname{Aut}(N)\).
The automorphisms of the central
triple cover acting trivially on
its simple quotient inject into
the automorphisms of its center:
an automorphism trivial on both
would give a homomorphism from
the simple quotient into the
center. Hence the 2-part of
\(\operatorname{Aut}(N)\) is at
most \(2^{7+3+1}\), by the order
and outer automorphism group of
\(\operatorname{PSU}_4(3)\). This
is below \(|V|=4^9/2\), excluding
the exceptional case.
[ATLAS order and outer automorphism group](https://brauer.maths.qmul.ac.uk/Atlas/clas/U43/U43.html)

The reducible case now gives a
proper invariant isotropic space,
with the same symplectic product
bound as before. For rank two,
the maximal subgroup table gives
the same conclusion directly:
every nonparabolic has 2-part
at most \(2q^2<q^4/2\) for
\(q\ge4\), including the subfield,
orthogonal and Suzuki entries.
[Maximal subgroups of \(\operatorname{PSp}_4(q)\), Table 6](https://www.math.uakron.edu/~hungnguyen/papers/paper8.pdf#page=18)

This proves parabolic containment
in even fields of size at least
four. The interval comparison
still needs control of the
index-two functional on the
unipotent group in bad
characteristic.

### The index-two symplectic functional in even characteristic

Use the Sylow presentation
\(U=\operatorname{Sym}_n(\mathbb F_q)\rtimes
\operatorname{UT}_n(q)\), with action
\(X\mapsto AXA^{\mathsf T}\).
The symmetric-matrix summand in the
abelianization is its coinvariant
space. For \(i<j\), conjugation by
\(I+aE_{ij}\) on \(bE_{jj}\) gives
a difference
\[
 b\bigl(a(E_{ij}+E_{ji})+a^2E_{ii}\bigr).
\]
When \(q\ge4\), two distinct nonzero
values of \(a\) show that the full
off-diagonal symmetric coordinate and
the full \(i\)-th diagonal coordinate
vanish in the coinvariants. Only the
last diagonal remains, since every
upper unitriangular congruence
preserves it. The abelianization
of the unitriangular factor gives
the usual superdiagonal coordinates.
Thus in these even fields the
abelianization again consists of
exactly the simple-root groups.

The proof of the odd nonprime-field
symplectic cover now applies without
change to the root and Levi steps.
Parabolic containment was proved
above. All rank-one derived Levi
factors are perfect because \(q\ge4\).
The reflection sends a supported
omitted simple root with an adjacent
Levi node to a nonsimple root, now
known to vanish in the functional.
The isolated omitted root coordinates
are invariant under the derived
Levi by connectedness of root support,
independently of the characteristic.
The \(R\le V\) step uses the type-A
or symplectic containment results
for deficient blocks of rank at
least two. The latter is available
over this same field. The Sylow
extending \(V\) is unique as \(q>2\).
The normalizer of \(V\) preserves
the support and its diagram neighbor
set, including the possible
exceptional diagram exchange of
the two simple roots in type
\(C_2\). Hence the two comparison
branches prove the squarefree
symplectic reduction for every
even \(q\ge4\).
[The exceptional symplectic diagram exchange](https://seis.bristol.ac.uk/~tb13602/docs/fpr2.pdf#page=26)

For \(q=2\) the symmetric coinvariants
are different. With \(a=1\) the same
relations identify each off-diagonal
class \(S_{ij}=E_{ij}+E_{ji}\) with
\(E_{ii}\) for \(i<j\). A congruence
by \(I+E_{ij}\) on \(S_{jk}\), with
three distinct indices, kills
\(S_{ik}\) whenever \(i<j\).
For \(i<n-1\) choose \(j>i\)
different from \(k\); all pairs
except \((n-1,n)\) are thereby
killed. The surviving coordinates
are \(X_{nn}\) and
\(X_{n-1,n-1}+X_{n-1,n}\).
Indeed both are invariant under
elementary upper unitriangular
congruences, including the sole
congruence that changes the last
two rows against one another.
The second gives an additional
coordinate beyond the simple ones.

### Binary symplectic parabolic containment

For \(T=\operatorname{Sp}_{2n}(2)\),
\(n\ge3\), an index-two subgroup
\(V\) of \(U\) still contains a
transvection. For example its
functional vanishes on the
symmetric shear at \(E_{11}\)
by the coinvariant calculation.
For an irreducible overgroup
\(D\), the normal transvection
subgroup \(N\) again acts
semisimply with nondegenerate
isotypic components of
multiplicity one, using the
transvection and its conjugates
as before. If there are
\(t\ge2\) components of dimension
\(2a\), then \(n=ta\) and
\(D\) lies in the corresponding
symplectic wreath product.
Its 2-part is at most
\(2^{ta^2+t-1}<2^{n^2-1}=|V|\)
because \(n\ge3\). So \(N\) is
irreducible.

The Kantor list leaves the full
symplectic group, the orthogonal
groups, and the symmetric groups
on \(2n+1\) or \(2n+2\) letters.
The special linear group is
excluded by the incompatible
transvection axes as above.
The centralizer of \(N\) in the
symplectic group is trivial
by the transvection-direction
eigenvalue argument. If \(N\)
is one of the symmetric groups,
\(D\) embeds into its automorphism
group, which is inner since
there are at least seven letters.
The 2-part is at most
\(2^{2n+1}<|V|\).
If \(N\) is orthogonal, the
polar form of its quadratic
form is the ambient alternating
form: two nondegenerate invariant
forms differ by an invertible
operator commuting with \(N\),
which is scalar by the same
eigenvalue argument. Over
\(\mathbb F_2\) two quadratic
forms with that polar form
differ by a linear functional.
An \(N\)-invariant linear
functional is zero by
irreducibility. Hence \(D\)
preserves the unique quadratic
form and has 2-part at most
\(2^{n(n-1)+1}<|V|\).
The remaining irreducible case
is the full group. A reducible
\(D\) has an invariant isotropic
space by the same nondegenerate
product bound, proving containment.

Thus the only unresolved
symplectic comparison in this
reduction is the binary
normalizer cover, where the
extra coordinate can occur
in the defining functional.

A capped GAP check computed the
Sylow abelianization orders as
8, 16 and 32 in \(\operatorname{Sp}_4(2)\),
\(\operatorname{Sp}_6(2)\) and
\(\operatorname{Sp}_8(2)\), respectively,
and 16 and 64 in
\(\operatorname{Sp}_4(4)\) and
\(\operatorname{Sp}_6(4)\).
These agree with the two
coinvariant formulas.

### The extra binary symplectic coordinate

In the binary rank-\(n\) symplectic group,
\(n\ge3\), suppose the coefficient of the
extra coordinate
\(X_{n-1,n-1}+X_{n-1,n}\) is nonzero.
Then the squarefree comparison holds.
The functional is not a single simple-root
coordinate kernel, so Bruhat length one
excludes a second extending Sylow. We show
every deficient intersection \(D\) preserves
the standard isotropic subspace of
dimension \(n-2\). In the maximal invariant
flag of \(D\), let \(J\) be the Levi nodes
and \(R\) the radical. Suppose for a
contradiction that \(n-2\in J\).

If either tail node \(n-1,n\) is omitted,
the radical contains the long root group
\(X_{2e_{n-1}}\). Its nonidentity element
has nonzero functional by the extra
coordinate, hence \(R\not\le V\).
The Levi image of \(V\) is full,
and the general linear factor at
\(n-2\) can be isolated in the Levi
image of \(D\) by the full Sylow
argument, including the \(S_3\) case
in size two. Its reflection switches
\(e_{n-2}\) and \(e_{n-1}\), sending
the long root group above to
\(X_{2e_{n-2}}\), whose functional
is zero. Both roots belong to
\(R\). The radical part of any lift
of the reflection preserves the
index-two subgroup \(V\cap R=D\cap R\),
so the reflection itself would
preserve this subgroup. That is
impossible.

Otherwise the Levi contains all
three tail nodes, so its symplectic
factor has rank at least three.
Both roots detected by the extra
coordinate now belong to that
factor. First suppose \(R\le V\).
If the projection to the symplectic
factor were deficient, binary
parabolic containment there would
supply an invariant isotropic
space refining the flag. Thus the
projection is full by the
full-Sylow lemma and maximality
of the flag. The factor itself
is isolated in the Levi image:
the root group \(X_{2e_{n-2}}\)
lies in \(V\) and is supported
only in this factor, which is
simple. The image of \(V\) is
a Sylow of the Levi image and
must then intersect this normal
factor in a full Sylow. This
contradicts the detected long
root \(2e_{n-1}\).

If instead \(R\not\le V\), the
projection of \(V\) is full in
the Levi, and isolates the
symplectic factor and all
special linear factors as before.
The only detected radical
coordinates are supported
omitted simple nodes, since
the two extra roots are both
internal. Each such omitted
node has no neighbor in
\(J\): otherwise the reflection
test sends it to a nonsimple
root still carrying its
omitted-node coefficient,
which is necessarily killed
by the functional. Thus the
detected radical coordinates
are additive and invariant
under the derived Levi, and
vanish on \(D''\) as in the
odd nonprime-field argument.
The Levi image of \(D''\)
contains the full symplectic
factor and all perfect linear
factors. In particular its
Sylow, the image of
\(V\cap D''\), contains a full
unipotent Sylow in the
isolated symplectic factor.
Choose a preimage there of
the element at \(2e_{n-1}\)
with identity in the other
Levi factors. Its supported
radical coordinates vanish.
Its functional is therefore
nonzero, a contradiction.

So \(n-2\notin J\) in every
case. The normalizer of
\(V\) normalizes its unique
extending Sylow and the
standard maximal parabolic at
dimension \(n-2\), since
symplectic automorphisms in
these ranks preserve types.
Frattini puts all deficient
overgroups in this flag
normalizer. All full-Sylow
overgroups contain
\(\langle H,U\rangle\).
The two usual branches
complete the comparison
for every functional using
the extra coordinate.

### The remaining binary symplectic functionals

Assume the extra-coordinate coefficient
is zero. All nonsimple roots are then
killed by the functional, so the usual
reflection argument applies even at the
last edge of the diagram. The only new
Levi issue is the rank-two symplectic
factor \(\operatorname{Sp}_4(2)\cong S_6\).
The [exact GAP check](problems/mo-242299/check_binary_c2_levi.g)
enumerates all proper overgroups of its
three index-two Sylow subgroups that
kill the extra coordinate. All preserve
a proper isotropic space. In particular
a full-Sylow projection with no invariant
isotropic space must be the full \(S_6\),
and a deficient one with the extra
coordinate zero is impossible.
The check also verifies that the long
root \(2e_{n-1}\), which detects the
extra coordinate, is odd in this \(S_6\).

If \(R\not\le V\), the projection of
\(V\) is full and the rank-two
symplectic factor, when present,
is isolated by the full Sylow it
contains: the normal closure in
\(S_6\) of that Sylow is all of
\(S_6\). The isolated factors in
other ranks are treated as above.
The second-derived-subgroup argument
makes the functional vanish on
full unipotent Sylows in all the
perfect isolated factors. When
there is an \(S_6\) factor it makes
the functional vanish on a Sylow
of its second derived subgroup,
which is \(A_6\). The only possible
remaining functional on that
factor's full unipotent Sylow is
a multiple of sign. Since the
functional kills the long root
detecting the extra coordinate,
that multiple is zero. As in
binary type A, size-two linear
factors project trivially from
the second derived subgroup,
so support there is allowed.

If \(R\le V\), a deficient block
must contain all support and
can only have rank one, by the
containment results and the
rank-two check. In a block with
full projection of rank at least
two, isolate the derived factor
using a nonsimple root. For the
\(S_6\) block use the nontrivial
commutator subgroup of its Sylow,
which is contained in the
projected \(V\), is in \(A_6\), and
generates \(A_6\) normally.
The image of \(V\) must intersect
that isolated normal \(A_6\) in
a full Sylow. Again the
functional there can only be
a multiple of sign and that
multiple is zero. Hence the
support is confined to rank-one
Levi components.

In every case all diagram
neighbors of supported nodes
are omitted. For mixed support
the extending Sylow is unique
and the usual two branches
apply. For a single supported
node \(s\), the deficient flag
normalizer is the lower branch,
and the upper count from
binary type A works in type C
as well. The extending Sylows
are the three chambers of
the rank-one panel, and agree
in every other dimension.
With \(F\) the invariant
dimensions of \(L\) outside
\(s\), there are at most
\((1+y)2^{|F|}\) proper or
improper full-Sylow
intersections for each
quotient subgroup, where
\(y\in\{0,1,3\}\) is the
number of panel spaces fixed
by \(L\). The flag index at
any first dimension \(k\in F\)
already contributes two
distinct primes: its formula
is the Gaussian binomial
\({n\brack k}_2\) times
\(\prod_{j=n-k+1}^n(2^j+1)\).
For \(k\ge2\) the product
has two factors greater than
one; for \(k=1\) the index
is \((2^n-1)(2^n+1)\).
Squarefreeness makes these
factors coprime. The other
flag dimensions contribute
a prime each, and
\([P_F:L]\) contributes the
prime 2 and also 3 when
\(y=3\). This is exactly the
bound needed for the
half-cost quotient comparison
in binary type A. It completes
the binary symplectic cover
and hence the squarefree
symplectic comparison in
all characteristics.

### Parabolic containment for unitary groups with \(q\ge3\)

Let \(T=\operatorname{PSU}_n(q)\), \(n\ge4\),
\(q=p^f\ge3\), with natural module over
\(\mathbb F_{q^2}\). Every proper overgroup
of an index-\(p\) subgroup \(V\) of a
defining Sylow \(U\) is parabolic-contained.
Use full inverse images in the special
unitary group, whose center has order
prime to \(p\).

The commutator subgroup of \(U\)
contains a full unitary transvection
group of order \(q\). In the maximal
isotropic block of dimension at
least two, use an antihermitian
shear matrix \(X\) with just the
entries \(X_{21}=b\),
\(X_{12}=-\bar b\). Congruence by
the elementary upper unitriangular
matrix \(I+E_{12}\) changes this
shear by the diagonal entry
\(b-\bar b\) at position 1.
Both operands belong to \(U\),
and the trace-zero parameters
\(b-\bar b\) give the full
transvection group in that
direction, also in characteristic
two.

Suppose an overgroup \(D\) of
\(V\) acts irreducibly, and let
\(N\triangleleft D\) be generated
by all its transvections.
As in the symplectic proof,
restriction to \(N\) is
semisimple, each isotypic
component has multiplicity
one because of rank one
and transitivity, and the
components are pairwise
orthogonal and nondegenerate.
Indeed a transvection direction
is orthogonal to its fixed
hyperplane, and its
\(N\)-orbit spans its
component. If there are
\(t\ge2\) components of
dimension \(d\), then \(n=td\)
and the wreath-product bound
on the defining part is
\[
 q^{td(d-1)/2}(t!)_p
 \le q^{td(d-1)/2+t-1}
 < q^{n(n-1)/2}/p.
\]
The strict inequality follows
from \(t(t-1)d^2/2>t\) for
\(td\ge4\), \(t\ge2\).
This contradicts the Sylow
size of \(V\), so \(N\) is
irreducible. Its centralizer
in the general linear group
consists of scalars: an
operator commuting with a
transvection has an eigenvalue
on its direction, and the
eigenspace is \(N\)-invariant.

Apply Kantor's list over the
smallest subfield over which
\(N\) is conjugate to a
matrix group. That field
contains \(\mathbb F_q\),
since ratios of coefficients
of the full transvection
group are all of
\(\mathbb F_q^*\); hence the
field is either \(\mathbb F_q\)
or \(\mathbb F_{q^2}\).
The linear entry is impossible
over either field: a special
linear group on this natural
module has transvections with
the same direction and
different axes, whereas an
invariant hermitian form
forces the axis to be the
orthogonal hyperplane of
the direction. The unitary
entry over \(\mathbb F_q\)
when \(q\) is square has
transvection parameter
groups of size only
\(\sqrt q\) in each direction
and axis, so is impossible.
The symplectic entry over
\(\mathbb F_{q^2}\) contains
transvection groups of
size \(q^2\), incompatible
with the trace-zero
restriction of the
hermitian form. The
orthogonal entries cannot
contain a transvection group
of order \(q>2\) in a fixed
direction and axis, since
a fixed even-characteristic
quadratic form permits at
most one nonidentity
parameter. Monomial entries
are excluded by the commuting
transposition argument.
The only exceptional
entry possibly remaining
has dimension six and
smallest field four. Its
2-part, even including the
normalizer, is at most
\(2^{7+3+1}\) by the same
centralizer and automorphism
bound used for symplectic
containment. This is below
\(4^{15}/2\) in the sole
relevant case \(q=4\).

It remains to exclude
\(N=\operatorname{Sp}_n(q)\)
in a subfield model. In
that model the \(\mathbb F_q\)-span
of \(N\) is the entire matrix
algebra over \(\mathbb F_q\):
the module over this subfield
is irreducible, its
endomorphism ring is
\(\mathbb F_q\) by the
centralizer argument, and
the finite-dimensional
density theorem gives the
span. Since \(D\) normalizes
this algebra, Skolem–Noether
places \(D\) in the product
of the scalars over
\(\mathbb F_{q^2}\) and
\(\operatorname{GL}_n(q)\).
In the latter group the
normalizer of \(N\) preserves
its alternating form up to
a scalar, since the invariant
form is unique up to scaling
by the same centralizer
argument. Thus the defining
part of the normalizer
is at most \(q^{n^2/4}\),
strictly below
\(q^{n(n-1)/2}/p\) for even
\(n\ge4\). It follows that
\(N\) must be the full
unitary group in its
original field model.

Finally a reducible
overgroup preserving a
nondegenerate proper subspace
of dimension \(a\) would have
defining part at most
\(q^{n(n-1)/2-a(n-a)}\),
too small. The radical of
an invariant proper subspace
is therefore nonzero,
giving an invariant totally
isotropic subspace and
parabolic containment.
[Kantor's list in Eberhard, Theorem 1.4](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/591049454/Diameter_of_classical_groups_generated_by_transvections.pdf#page=5)

The unitary squarefree comparison
still requires the functional
and flag analysis for the twisted
relative root system. The binary
unitary containment is also
outside the argument above.

### Sylow coordinates in unitary groups

Put \(m=\lfloor n/2\rfloor\) and use the standard
maximal isotropic block of dimension \(m\)
in \(\operatorname{SU}_n(q)\).
In even dimension the defining Sylow
is the antihermitian shear group
extended by \(\operatorname{UT}_m(q^2)\).
In the shear coinvariants every
diagonal except the last vanishes:
the elementary congruence with
off-diagonal shear entries
\(b,-\bar b\) gives all trace-zero
parameters at any earlier diagonal,
as in the transvection argument.
A congruence of a nonzero trace-zero
diagonal at \(j\) by \(I+aE_{ij}\),
\(i<j\), then yields every
off-diagonal shear at \((i,j)\),
up to the already killed
diagonal term. The last
diagonal survives because
upper unitriangular congruence
preserves it. Thus the
coordinates in \(U/[U,U]\)
are the \(m-1\) superdiagonal
entries over \(\mathbb F_{q^2}\)
and the last diagonal
over the trace-zero field
line of size \(q\).

In odd dimension the
maximal-isotropic radical
has antihermitian center
and vector quotient
\(\mathbb F_{q^2}^m\).
In a Witt basis the
commutator of two vector
lifts with parameters
\(z,w\) has central matrix
\(zw^*-wz^*\), up to a
common sign, where \(*\)
denotes conjugate transpose.
These generate the center:
two coordinate directions
give the arbitrary
off-diagonal entries and
one direction gives the
trace-zero diagonal entries.
The vector coinvariants
under the upper unitriangular
group are the last entry.
In this case all \(m\)
simple coordinates in
the Sylow abelianization
have size \(q^2\).
The double of the terminal
short root is central in
its root group and is
among the killed
coordinates.

The Bruhat intersection
bound now gives a unique
Sylow extending an
index-\(p\) subgroup \(V\)
unless \(n\) is even,
\(q=p\), and the
functional is supported
only at the terminal
simple node. Indeed
the nonterminal length-one
index is \(q^2\), and
at the terminal node it
is \(q\) in even dimension
and \(q^3\) in odd
dimension. The exceptional
kernel is the radical of
the terminal rank-one
parabolic, so the extending
Sylows are its \(p+1\)
panel chambers, agreeing
at all other dimensions.

### Parabolic containment over the binary unitary field

For \(\operatorname{PSU}_n(2)\), \(n\ge5\),
the same transvection and nondegenerate
block argument makes the normal
transvection subgroup of an irreducible
overgroup irreducible. The smallest
field is now either \(\mathbb F_2\)
or \(\mathbb F_4\). The linear entries,
the native-field symplectic entry,
and the subfield symplectic entry
are excluded as before. A native
orthogonal entry, in even dimension
\(n\ge6\), can also be excluded by
bounding its normalizer. Its polar
form is unique up to scaling by
the scalar-centralizer argument,
and an invariant quadratic form
with that polar form is unique:
the difference of two would be a
square of an invariant linear
functional, which is zero. Thus
the normalizer preserves the
quadratic form up to scalar.
The multiplier group has odd
order, so the 2-part is at most
\(2^{n(n-2)/2+1}<2^{n(n-1)/2-1}=|V|\).

For a monomial entry the diagonal
\(3^{n-1}\) is the largest normal
3-subgroup, since \(S_n\) has no
normal 3-subgroup at \(n\ge5\).
It is therefore normalized by
the overgroup, which permutes
its one-dimensional weight
spaces. The corresponding
monomial normalizer has 2-part
at most \(2^{n-1}\).
The symmetric entries over
\(\mathbb F_2\) have even
dimension \(n\ge6\), and the
centralizer and automorphism
bound gives 2-part at most
\(2^{n+1}\). Both are below
\(|V|\). The exceptional entry
in dimension six over
\(\mathbb F_4\) has the
same automorphism bound
\(2^{11}<2^{14}=|V|\) as
above. The remaining entry
is the full unitary group.
The reducible case still
gives an invariant isotropic
space by the nondegenerate
product bound. This proves
binary parabolic containment
in the claimed dimensions.
The squarefree comparison
for \(\operatorname{PSU}_4(2)
\cong\operatorname{PSp}_4(3)\)
is already included in the
symplectic calculation.

A capped GAP check gave Sylow
abelianization orders 8, 16, 32
and 64 in dimensions 4 through
7 over field parameter 2, and
27 and 81 in dimensions 4
and 5 over field parameter 3.
All agree with the matrix formula
\(|U/[U,U]|=q^{n-1}\).


### The squarefree unitary point-stabilizer cover

Let \(T=\operatorname{PSU}_n(q)\), \(n\ge4\), with the
binary rank-two case covered by
\(\operatorname{PSU}_4(2)\cong\operatorname{PSp}_4(3)\).
The containment results above apply to all other
parameters. For \(m=\lfloor n/2\rfloor\), the index of
the stabilizer of an isotropic \(k\)-space is
\[
 {m\brack k}_{q^2}
 \prod_{j=0}^{k-1}\bigl(q^{2m-2j-1+2(n-2m)}+1\bigr).
\]
One way to obtain this formula is to count flags
inside an isotropic \(k\)-space by choosing a point and
passing to its perpendicular quotient; the even
products give the Gaussian binomial. Equivalently
it follows from the orders of the unitary group
and the isotropic flag stabilizer. Every factor
of the product is divisible by \(q+1\). Therefore
the index is divisible by \((q+1)^2\) if \(k\ge2\).
[Counting totally isotropic unitary subspaces](https://www.aimspress.com/article/id/69ddb1afba35de0d193b1ba2)

It follows that every proper intersection
\(D=K\cap T\) containing \(L=H\cap T\) lies in a
point stabilizer: the nonparabolic maximal
subgroups are excluded by containment, and
the higher-dimensional parabolics have
nonsquarefree index. Further, the point
stabilizer containing \(V\) is unique.
Any such stabilizer contains a full
Sylow extending \(V\). If that Sylow is
unique there is only one possible point,
as the Sylow fixes only one isotropic
point. In the exceptional terminal-node
panel of even unitary degree over a
prime field, all extending Sylows agree
outside the terminal dimension \(m\ge2\).
In particular they agree at the point.
Thus in all cases every proper \(D\) is
contained in the same point parabolic
\(P\), which is its unique maximal
overgroup. This also handles proper
full-Sylow intersections directly.

Every such \(K\) normalizes \(P\), and
the other overgroups are above \(TH\).
Both branches have cost at most
\(1/2\), with the upper missing index
unmarked. This completes the unitary
squarefree comparison in all fields,
without requiring a separate binary
Levi or panel count.

### Squarefree exclusions in exceptional relative rank two

The following observation reduces a rank-two
calculation to parabolic containment. If
\(V\) determines its extending Sylow \(U\)
and all proper overgroups of \(V\) are
parabolic-contained, every maximal
parabolic containing \(L\) is one of
the two standard ones associated with
\(U\). Their intersection is the Borel.
If the Borel index is nonsquarefree,
at most one maximal parabolic contains
\(L\). It is then the unique maximal
overgroup of every proper
\(D=K\cap T\): each such \(D\) contains
\(L\) and is parabolic-contained.
Its normalizer gives the lower branch,
and the overgroups above \(TH\) give
the other branch, both of cost at
most \(1/2\).

For \(G_2(q)\), this completes the
bad-characteristic cases. In even
\(q\ge4\), the nonparabolic maximal
subgroups have 2-part at most
\(2q^3\), including the subfield
bound \(q_0^6\le q^3\) and the
exceptional \(J_2\) at \(q=4\).
This is below \(q^6/2\). In
characteristic three the
nonparabolic maximal subgroups
have 3-part at most \(q^3\):
the linear, unitary and subfield
groups give this bound, the
Ree subgroup has defining part
\(q^3\) when present, and the
remaining entries are smaller.
This is below \(q^6/3\).
The Borel index has the repeated
factor \(q+1\), because each
maximal parabolic has index
\((q+1)(q^2+q+1)(q^2-q+1)\)
and its Borel index is \(q+1\).
When \(q>p\), uniqueness of the
extending Sylow gives the preceding
cover. When \(q=p=3\), both
maximal parabolic indices are
divisible by four, excluding even
the deficient bottom subgroup.
The small simple case
\(G_2(2)'\cong\operatorname{PSU}_3(3)\)
was covered before. Together with
the good-characteristic argument
this completes the family.
[Cooperstein's even-characteristic table](https://ndl.ethernet.edu.et/bitstream/123456789/33955/1/125.pdf.pdf#page=409)
[Kleidman's characteristic-three table](https://ndl.ethernet.edu.et/bitstream/123456789/33955/1/125.pdf.pdf#page=414)

The same cover clears the large
Ree groups \({}^2F_4(q)\), \(q\ge8\).
The nonparabolic maximal subgroups
have defining part at most
\(2q^4\), from the symplectic
group and the Suzuki wreath
product; the proper subfield
groups have \(q_0^{12}\le q^4\)
since the field extension degree
is odd and at least three. This
is below \(q^{12}/2\).
The two simple Bruhat parameters
are \(q\) and \(q^2\), giving
a unique extending Sylow.
The Borel index
\((q^6+1)(q^3+1)(q^2+1)(q+1)\)
has a repeated factor \(q+1\).
For the Tits group
\({}^2F_4(2)'\) itself, neither
of the two maximal subgroups
with full defining 2-part has
squarefree index (their indices
are 1755 and 2925), and every
other maximal subgroup has
index divisible by four.
Thus no proper subgroup has
squarefree index there.
[Malle's list for the large Ree groups](https://www.math.md/files/qrs/v32-n1/v32-n1-%28pp31-39%29.pdf#page=3)
[ATLAS list for the Tits group](https://brauer.maths.qmul.ac.uk/Atlas/v3/exc/TF42/)

For \({}^3D_4(q)\) the nonparabolic
maximal subgroups have defining
part at most \(q^6\), including
the \(G_2\) group and subfields
with \(q_0^{12}\le q^6\).
This is below \(q^{12}/p\).
The Borel index
\((q^8+q^4+1)(q^3+1)(q+1)\)
has a repeated \(q+1\), and the
simple Bruhat parameters
are \(q\) and \(q^3\).
Thus the same cover works
when \(q>p\), and over a
prime field whenever \(V\)
still determines its Sylow.

In the remaining prime-field
case, an index-\(p\) intersection
of two Sylows can only have
Bruhat length one at the
node with parameter \(q=p\).
Therefore \(V\) is the
unipotent radical of the
rank-one parabolic \(P\) at
that node, and the Sylows
extending it all lie in
\(P=N_T(V)\). Any other
maximal parabolic \(Q\)
containing \(V\) shares
with \(P\) a chamber whose
Sylow extends \(V\). The
radical of \(Q\) is not
contained in \(V\), and the
projection of \(V\) into
its Levi is full. For a
deficient overgroup inside
\(Q\), its radical intersection
therefore equals the original
hyperplane of \(V\). If the
Levi image leaves its Borel,
it contains the rank-one
derived group over
\(\mathbb F_{q^3}\), so a
lift of its simple reflection
must stabilize that
hyperplane. But the
reflection takes the
omitted simple root group
into a nonsimple positive
group in the same radical.
The former is omitted from
\(V\), and the latter lies
in \(V=O_p(P)\). This is
the same radical-hyperplane
contradiction as in the
rank-two reflection argument,
with no assumption on
the Sylow commutator
subgroup. Thus such an
overgroup inside \(Q\)
lies in the chamber Borel,
whose index is nonsquarefree.
In particular \(L\le P\),
and no other maximal
parabolic can contain
\(L\), since its intersection
with \(P\) would be that
Borel. All proper
intersections therefore
lead to the lower branch
\(N_G(P)\), completing
the triality case.
[Kleidman's triality table](https://ndl.ethernet.edu.et/bitstream/123456789/33955/1/125.pdf.pdf#page=420)

### Squarefree primitive degree and odd orthogonal groups

The classification of primitive groups of
squarefree degree gives a general
containment substitute in this reduction.
For a simple group of Lie rank at least
three, every maximal subgroup of squarefree
index is parabolic: the coset action is
faithful, primitive, and of squarefree
degree, so the Li–Seress classification
applies. Consequently every proper
subgroup of squarefree index, including
each intersection \(D=K\cap T<T\), lies
in a maximal parabolic. We only require
this for groups of relative rank at
least three, so both standard conventions
for Lie rank suffice.
[Li–Seress, The Primitive Permutation Groups of Squarefree Degree](https://doi.org/10.1112/S0024609303002145)

For odd \(q\), this observation completes
the orthogonal comparison. The polar-space
formula for the index of the stabilizer
of a totally singular \(k\)-space is
the Gaussian binomial in the Witt rank
times a product of \(k\) factors of the
form \(q^j+1\). Each is even. For split
even dimension at maximum Witt rank
there are two generator families, so
the index for one family uses \(k-1\)
such factors (the omitted factor is
\(q^0+1=2\)). In rank at least three
each maximal parabolic other than
the point stabilizer thus has index
divisible by four. In type \(D\) we
use this statement for the two
generator types and the ordinary
isotropic-space types; the
codimension-one subspaces of
generators do not give an additional
maximal parabolic.
[Polar-space subspace counts](https://link.springer.com/article/10.1007/s10623-024-01491-x)

There is at most one singular point
fixed by \(L\). If it fixed distinct
orthogonal singular points, their
span would be an invariant totally
singular plane and would force the
excluded factor four. Otherwise
their span would be a nondegenerate
hyperbolic plane. Its stabilizer
has defining part at most that of
the orthogonal complement, since
the two-dimensional orthogonal
factor has order prime to \(p\).
In dimension \(2n+1\) this is
\(q^{(n-1)^2}<q^{n^2}/p\), and in
dimension \(2n\) it is
\(q^{(n-1)(n-2)}<q^{n(n-1)}/p\).
Neither can contain the near-Sylow
\(V\) of \(L\). Thus every proper
\(D\) has as its unique maximal
overgroup the same point parabolic.
The lower normalizer and upper
\(TH\) branches each cost at most
\(1/2\). The low-rank orthogonal
isomorphisms reduce to the linear,
unitary and symplectic families
already covered.

### Simply laced split types over nonprime fields

The neighbor-flag argument also
handles split types \(D_n,E_6,E_7,E_8\)
when \(q=p^f\) with \(f>1\).
The squarefree primitive-degree
classification supplies parabolic
containment. The Chevalley root
commutators have leading coefficients
\(\pm1\) in the simply laced root
system, so descending height gives
that the abelianization of \(U\)
is the direct sum of its simple
root coordinates in all
characteristics. Also \(q>p\)
gives a unique \(U\) extending
\(V\).

For a proper deficient \(D\) choose
the minimal standard parabolic
containing it, whose Levi nodes
are \(J\) and radical is \(R\).
Every containing parabolic is
standard since it contains the
unique extending Sylow. Project
to each simple projective factor
of the Levi. The projection
cannot lie in a proper parabolic
because its inverse image would
give a smaller standard
parabolic containing \(D\).
The projection here allows the
diagonal action of the Levi.
Its intersection with the
simple factor has squarefree
index, by the index identity
for a normal subgroup applied
to the Levi projection. It also
contains a defining Sylow
or a subgroup of index \(p\)
in one, since it contains
the image of \(V\).

A proper intersection of rank
at least two is parabolic-contained
by Li–Seress in rank at least
three, and by the type-\(A_2\)
near-Sylow calculation in
rank two. If the intersection
contains a full Sylow one
can use the full-Sylow lemma
in any rank. In each applicable
proper case its containing
parabolics all contain the
same extending Sylow; the
diagonal projective image
normalizes the intersection
and preserves types, so it
preserves each such parabolic.
This contradicts minimality
of \(J\). A full projective
factor lifts to the derived
factor by perfection. It
can be isolated in the
Levi image of \(D\) because
the image of \(V\) meets a
root group in that single
factor nontrivially:
\(q/p>1\). The normal
intersection with the
embedded factor thus
surjects modulo its center,
and perfection gives the
full factor.

If \(R\not\le V\), all projected
Sylows are full. The reflection
argument excludes support on an
omitted root adjacent to \(J\).
The remaining supported omitted
coordinates are invariant under
the derived Levi by connectedness
of root support as above.
They define additive homomorphisms
on \(D'\) and are zero on
\(D''\), whose Sylow projects
onto the full defining Sylow
of each perfect Levi factor.
Thus no supported node is
inside \(J\). If \(R\le V\),
some projection is deficient
or \(D\) would have a full
Sylow. The deficiency puts
all support in one rank-one
component, since rank at
least two was excluded above.
Therefore in either case every
neighbor of every supported
node is outside \(J\). The
standard parabolic for those
omitted neighbor dimensions
is a proper common overgroup
for every deficient \(D\).
It is normalized by \(N_G(V)\),
which preserves the unique
Sylow and acts on the simple
coordinates by field,
diagonal and diagram maps.
The lower normalizer branch
and the upper branch above
\(\langle H,U\rangle\) again
complete the comparison.

### Split exceptional groups via parabolic index factors

For split type \(F_4,E_6,E_7,E_8\), use
Li–Seress to restrict proper squarefree-index
overgroups to maximal parabolics.
For a Levi Weyl type \(J\), the index
is the quotient of the Weyl Poincaré
polynomials, evaluated at \(q\).
A Weyl invariant degree \(d\) contributes
\((q^d-1)/(q-1)\), so the multiplicity
of \(\Phi_i(q)\), for \(i>1\), is the
difference between the numbers of
degrees divisible by \(i\).
A repeated value rules out squarefree
index independently of the field.
[Weyl degrees and Poincaré polynomials](https://eprints.lse.ac.uk/79803/1/Wynn_Building%20exact%20confidence_2017.pdf#page=11)

Deleting one diagram node at a time
gives the following table. Each
displayed subscript witnesses a
repeated cyclotomic factor.

| Type | Levi types ruled out by a repeated factor | Remaining Levi types |
| --- | --- | --- |
| \(F_4\) | \(A_2A_1\) (2) | \(B_3,C_3\) |
| \(E_6\) | \(D_5\) (3), \(A_4A_1\) (3), \(A_2^2A_1\) (4) | \(A_5\) |
| \(E_7\) | \(A_1A_5,E_6,A_1D_5,A_2A_4,A_6,A_2A_3A_1\) (all 2) | \(D_6\) |
| \(E_8\) | \(E_7\) (4), all others (2) | None |

For \(F_4\) and \(E_6\) the types
remaining in the table are also
excluded at odd \(q\), since their
indices contain both \(\Phi_2(q)\)
and \(\Phi_4(q)\), which are even.
For \(E_7\), only the single node
with Levi \(D_6\) remains at any
field size. For \(E_6\) at even
\(q\) the sole possible node is the
one with Levi \(A_5\). In even
\(F_4\), only the two end nodes
can remain.

There cannot be two maximal
parabolics of the same allowed
type containing \(L\) in any
of these cases. If the
extending Sylow is unique,
standard parabolics already
give uniqueness. Otherwise
Bruhat length one forces
\(q=p\) and \(V\) to be the
radical of the rank-one
parabolic \(P_{\{i\}}\) of
some node \(i\). All extending
Sylows are panel chambers
and agree on all maximal
types except \(i\). Two
different type-\(i\) maximal
parabolics containing \(V\)
can be put in the form
\(P_i\) and \(P_i^{n_i}\) by
the rank-one group's action
on ordered pairs of panel
chambers, where \(n_i\)
represents the simple
reflection. Their
intersection is contained
in the standard maximal
parabolic at every neighbor
\(j\) of \(i\). Indeed, work
with split algebraic
parabolics sharing the
standard torus before
taking rational points
and the central quotient.
Their intersection is
generated by the common
torus and common root
groups. A negative root
\(-\beta\) allowed in
\(P_i\) has \(\beta\)
supported away from \(i\).
If \(\beta\) uses \(j\),
reflecting it at \(i\)
introduces a positive
coefficient of \(i\),
so \(-\beta\) is absent
from the common roots.
This proves the asserted
containment at \(j\).
In each allowed case
above, the neighbors of
the allowed node have
nonsquarefree indices.
Thus \(L\) cannot belong
to two such parabolics.
[Intersection of parabolics sharing a torus](https://nzdr.ru/data/media/biblio/kolxoz/M/MA/MAr/Digne%20F.%2C%20Michel%20J.%20Representations%20of%20finite%20groups%20of%20Lie%20type%20%28CUP%29%28163s%29_MAr_.pdf#page=31)

For \(E_6,E_7\), there is
therefore at most one
maximal parabolic above
\(L\), and the usual lower
normalizer and upper
\(TH\) branches suffice.
For \(F_4\), there are at
most two, one of each
end type. An overgroup
with proper intersection
\(D\) stabilizes its
nonempty set of maximal
overgroups in \(T\), so
there are at most three
lower branches: the
two individual normalizers
and the set stabilizer.
The latter's intersection
with \(T\) preserves types
and is contained in an
individual parabolic.
Each end parabolic index
has the factors
\(\Phi_2,\Phi_3,\Phi_4,\Phi_6,\Phi_8,\Phi_{12}\)
evaluated at \(q\); if
squarefree it has at
least six distinct primes.
Thus the three lower
costs are each at most
\(1/64\), and the
upper branch above
\(TH\) costs at most
\(1/2\). This completes
all four split exceptional
families in the squarefree
reduction.

### Binary split orthogonal groups

For \(D_n(2)\), \(n\ge4\), the simply
laced Levi argument extends to the
binary field. The torus has trivial
rational points, and the Levi factors
have no diagonal extension. A
projection to a rank-at-least-two
factor containing a full Sylow
or a near-Sylow must be full:
in rank two use the
\(\operatorname{PSL}_3(2)\)
maximal subgroup list, and in
higher ranks use Li–Seress on
the squarefree projection
index. Otherwise a proper
parabolic of that factor
would refine the minimal
containing parabolic of \(D\).
A rank-one projection with
a full Sylow is likewise
full by minimality.

When \(R\not\le V\), the full
projected Sylow isolates each
derived factor, including
the rank-one groups \(S_3\),
where the Sylow conjugates
generate the group. The
reflection test forces any
supported omitted node to
have no Levi neighbors.
The second-derived-subgroup
argument excludes support
inside the perfect factors,
since the projection of
\(D''\) onto each \(S_3\)
factor is trivial. Inside
a rank-one factor the
support is allowed, but
all its neighbors are
already omitted. When
\(R\le V\), a deficient
projection must have rank
one by the preceding
parabolic containment.
If the projections are
all full, any factor of
rank at least two is
isolated using a
nonsimple root group in
\(V\) and therefore has
zero support. In all
cases the common
neighbor parabolic
exists. With mixed
support the unique
Sylow gives the same
two branches as before.

For a single-node
coordinate kernel take
its three panel Sylows.
They share all neighbor
vertices, so the common
neighbor parabolic
again gives the lower
branch. The upper
quotient count from
binary type A applies
because \(B=U\): full
intersections are
parabolics and each
quotient subgroup
allows at most
\((1+y)2^{|F|}\) choices,
where \(F\) is the
set of common fixed
types of \(L\) outside
the varying panel
type and \(y=0,1,3\)
is the number of
fixed panel chambers.
The first dimension
or type in the flag
at \(F\) has an index
with at least two
nontrivial factors:
for an ordinary
isotropic-space
stabilizer use the
polar-space count,
with \((2^n-1)(2^{n-1}+1)\)
for a point, and
for a generator
type use
\(\prod_{j=1}^{n-1}(2^j+1)\).
These yield at least
two primes because
the index is
squarefree. Each
further flag step
adds another prime,
and \([P_F:L]\) contributes
2 and, when all
three panel chambers
are fixed, also 3.
Here the panel node
is isolated in the
Levi of \(P_F\),
because all its
neighbor types
belong to \(F\),
so \(P_F\) acts
fully on the panel.
This yields the
same half-cost
upper bound as in
binary type A.
The binary case
completes split
orthogonal type D
over all fields.

### Twisted exceptional type E6

The four maximal parabolic types
of \({}^2E_6(q)\) come from deleting
one orbit of the reversal of
the two length-two arms of the
absolute \(E_6\) diagram.
The semisimple Levi types are
\({}^2D_4(q)\),
\(A_1(q^2)A_2(q)\),
\(A_2(q^2)A_1(q)\), and
\({}^2A_5(q)\).
In the first two cases the
center torus factor has order
\(q^2-1\), because its two
characters are exchanged.
In the last two it has
order \(q-1\). These
torus factors multiply
the simply connected
derived Levi orders
in the order formula:
one may work in the
simply connected group,
then cancel the full
center in the index.
[Twisted E6 diagram and parabolic conventions](https://academic.oup.com/imrn/article/2021/16/12054/5587718)

The prime-to-defining-part
numerator for the index is
\[
 (q^2-1)(q^5+1)(q^6-1)(q^8-1)(q^9+1)(q^{12}-1).
\]
It contains six factors
of \(\Phi_2(q)\). The
first three Levi denominators
remove respectively four,
three and three of them,
so those indices are
nonsquarefree. For
\({}^2A_5(q)\) the
index simplifies to
\[
 \frac{(q^8-1)(q^9+1)(q^{12}-1)}
      {(q^3+1)(q^4-1)(q-1)} .
\]
It contains both
\(\Phi_2(q)\) and
\(\Phi_4(q)\), excluding
odd \(q\). In even
\(q\) this is the
sole allowed type.

By Li–Seress every
proper squarefree-index
overgroup is parabolic-contained.
With a unique Sylow
extending \(V\) there
is only one allowed
maximal parabolic
containing \(L\).
Otherwise the Bruhat
length-one argument
puts \(V\) in a
rank-one panel at
a simple orbit with
parameter \(p\).
Only if that panel
varies the allowed
type is there a
possibility of two
such parabolics.
That type is the
fixed end node whose
deletion leaves
\({}^2A_5(q)\); its
neighbor is also
fixed by the absolute
diagram automorphism.
Thus the common-root
intersection argument
for split exceptional
types applies to
these two fixed
nodes in the absolute
root system, and
then to fixed points.
Two allowed parabolics
in this panel would
give containment
in the forbidden
neighbor parabolic.
Hence the allowed
type determines a
unique maximal
overgroup of \(L\).
The two normalizer
and \(TH\) branches
complete the
squarefree comparison
for twisted \(E_6\).

### Even nonsplit orthogonal groups

For \({}^2D_n(q)\), \(n\ge4\), \(q\) even,
the relative rank is \(m=n-1\).
Use a Witt decomposition with
maximal singular space \(W\),
anisotropic plane \(A\), and the
dual singular space. The
stabilizer of \(W\) has radical
with additive quotient \(A^m\)
and central alternating
shears on \(W\). In the
block upper triangular
matrix model, the off-diagonal
blocks between \(W,A,W^*\)
are paired by the polar
form on \(A\). For two
quotient vectors \(z,w\)
the commutator's shear
in position \((i,j)\) is
\(\langle z_i,w_j\rangle+
  \langle w_i,z_j\rangle\).
Choosing vectors at different
indices gives every elementary
alternating shear by
nondegeneracy of the plane.
Thus the entire shear group
is the radical's commutator
subgroup. Extending by
\(\operatorname{UT}_m(q)\)
leaves the last vector
coordinate of \(A^m\)
in the coinvariants.
Together with the
superdiagonal coordinates
this gives exactly the
simple root coordinates,
of size \(q\) at the
nonterminal nodes and
\(q^2\) at the terminal
node. All other root
coordinates vanish in
the functional.

Li–Seress gives parabolic
containment for squarefree
indices. The Levi of a
maximal invariant singular
flag is a product of
general linear blocks
and a possible nonsplit
orthogonal tail. In
characteristic two
there is no extra
Dickson-invariant
factor on the tail
for the simple ambient
group: a general linear
block and its inverse
transpose have even
total rank of the
difference from the
identity. A block
projection of full
Sylow type is full
in its derived group
by minimality of the
flag and the full-Sylow
lemma. A deficient
projection of rank
at least two is
likewise impossible,
by rank-at-least-three
parabolic containment
or the rank-two
linear and unitary
cases. At the small
tail \({}^2D_3(2)
\cong\operatorname{PSU}_4(2)\)
all maximal indices
27, 36, 40 and 45
are nonsquarefree,
so a proper
squarefree-index
projection into it
cannot occur. The
terminal rank-one
factor \(\Omega_4^-(q)
\cong\operatorname{SL}_2(q^2)\)
is perfect even
at \(q=2\).
[ATLAS maximal subgroup indices for the small tail](https://gaetan.chenevier.perso.math.cnrs.fr/ALG1/ATLAS.pdf#page=60)

Therefore the same
reflection and
second-derived-subgroup
arguments force
all neighboring types
of the support into
the invariant flag.
The general linear
rank-one factors
at \(q=2\) are handled
as in binary split
type D. In particular
if \(R\not\le V\),
the projected Sylow
is full and isolates
each factor; supported
omitted nodes cannot
have Levi neighbors,
and \(D''\) eliminates
support in perfect
components. If \(R\le V\),
a deficient projection
can only be rank one.
Any full projection
of rank at least two
is isolated by a
nonsimple root
belonging to \(V\),
so support there
is impossible.
This gives the
common lower
normalizer branch.
The usual upper
branch applies
whenever the
extending Sylow
is unique. When
a larger-rank
proper projected
intersection is
used for containment
and diagonal
automorphisms occur
in a linear factor,
the Sylow argument
makes any containing
parabolic unique
by type, except
for pure kernels
over the prime
field. In this
even comparison
that exception
means \(q=2\),
where the linear
blocks have no
diagonal quotient.

The only remaining
case is thus binary
single-node support
at a nonterminal
node \(s\), since the
terminal Bruhat
parameter is four.
Its three panel
Sylows agree on its
neighbor dimensions.
The flag \(F\) of all
invariant dimensions
of \(L\) outside \(s\)
contains these
neighbors, one of
which is at least
two because \(m\ge3\)
and \(s<m\). The
stabilizer of an
isotropic \(k\)-space
for \(k\ge2\) has
index divisible by
3: its polar-space
formula contains
\(k\) consecutive
factors \(2^j+1\),
at least one with
odd \(j\).
Thus \([T:P_F]\)
is divisible by 3.
If \(L\) fixed a
panel space,
\([P_F:L]\) would
also be divisible
by 3, since \(s\)
is isolated in the
Levi of \(P_F\) and
its factor acts
transitively on
the three spaces.
This contradicts
squarefreeness.
The fixed panel
set is empty.
Consequently every
full-Sylow intersection
contains the common
normal closure of a
panel Sylow in
its rank-one
parabolic, by
the empty-panel
argument above.
The upper subgroup
generated by
\(H\) and that
normal closure
has even index
over \(H\), giving
the upper half-cost
branch. This
completes even
nonsplit type D.

A capped GAP check gave
\(|U/[U,U]|=16,32,256\) in
\(\Omega_8^-(2)\), \(\Omega_{10}^-(2)\)
and \(\Omega_8^-(4)\), respectively,
matching the simple-coordinate
formula \(q^n\). GAP's five
maximal subgroup classes in
\(\operatorname{SU}_4(2)\) had
indices 27, 36, 40, 40 and 45,
matching the small-tail
exclusion.

### Sporadic squarefree-index screen

The [CTblLib calculation](problems/mo-242299/check_sporadic_squarefree_maxima.g)
compares the orders of all 26 sporadic
simple groups with their catalogued maximal
subgroups. The only groups with any
squarefree maximal index are the five
Mathieu groups and \(J_1\). Thus the other
20 sporadic simple groups cannot occur with
a proper squarefree-index bottom subgroup.
The calculation uses CTblLib 1.3.11,
whose release notes confirm that the
Monster maximal subgroup tables are
complete. [CTblLib release notes](https://docs.gap-system.org/pkg/ctbllib/doc/chap1.html)

The surviving maximal indices, recording
a repeated number for distinct classes, are:

| Simple group | Squarefree maximal indices |
| --- | --- |
| \(M_{11}\) | 11, 55, 66, 165 |
| \(M_{12}\) | 66, 66 |
| \(M_{22}\) | 22, 77, 231, 330 |
| \(M_{23}\) | 23, 253, 253, 506, 1771 |
| \(M_{24}\) | 759, 1771, 3795 |
| \(J_1\) | 266, 1045, 1463, 2926 |

These indices bound where to look for
squarefree subgroups. The remaining
calculation must still handle proper
refinements inside those maximal
subgroups and their extension fibers.

### The sporadic intervals and the squarefree conclusion

The [exact interval verifier](problems/mo-242299/check_sporadic_squarefree_intervals.g)
starts with each surviving sporadic group
and descends through maximal-subgroup
classes, discarding a branch as soon
as the index in the original group
is nonsquarefree. It identifies
repeated classes by conjugacy in
the original permutation group.
This is exhaustive since every
proper subgroup lies in a chain
of maximal inclusions, and the
index at each earlier step divides
the final index. The resulting
class counts for \(M_{11},M_{12},
M_{22},M_{23},M_{24},J_1\) are
10, 2, 15, 39, 20 and 13.

For a fixed bottom subgroup \(L\)
in the simple group \(T\), the
verifier enumerates all actual
proper intersections \(D\) in
\([L,T]\), including \(L\).
For each one it computes the
normalizer quotient
\(A=N_T(D)/D\).
The affine-order criterion gives
a fiber of size at most one
whenever the primes dividing
\(|A||\operatorname{Aut}(A)|\)
all divide \([T:L]\).
Otherwise one may use the
upper bound \(|A|\) even for a
nonabelian kernel. Indeed \(|A|\)
divides the squarefree
\([T:L]\), so \(A\) is solvable.
Take its last nontrivial
derived subgroup, an abelian
characteristic subgroup \(B\).
The relative complements
project to relative complements
modulo \(B\). For a prescribed
one in that quotient, the lifts
are relative complements for
the abelian kernel \(B\) and
the same quotient pair
\(J_0\le J\). Their number is
at most \(|B|\) by the
averaging argument, since
\([J:J_0]\) is coprime to
\(|A|\). Induction on the
kernel order gives at
most \(|A/B|\) projected
complements and hence at
most \(|A|\) total.
[Squarefree-order groups are solvable](https://www.uaemath.com/uploaded/123682/1309527404.pdf#page=48)

The sum of these bounds,
plus one for the full
intersection \(T\), is a
uniform bound per quotient
overgroup. The cyclic
group of order \([T:L]\)
has at least this many
subgroups in every case
except index 21945 in
\(J_1\). There the bound
is 40, and
\((C_7\rtimes C_3)\times C_{5\cdot11\cdot19}\)
has 80 subgroups already
among the product
subgroups: there are
ten subgroups in the
nontrivial group of
order 21 and eight in
the cyclic factor.
All primes used in
these factors are
unmarked, so multiplying
the smaller quotient
comparison by the
chosen group preserves
the marked weights.
This clears the
remaining sporadic
cases for simple
ambient groups and
active minimal-normal
factors alike.

Together with the
minimal-normal reduction
and the alternating,
Lie-type and solvable
comparisons, this gives
the squarefree-index
weighted comparison on
paper. In particular
the constant weight
gives the original
interval inequality
at every squarefree
index. The proof uses
classification and finite
subgroup computations.
The arbitrary-index
question and a
checker-accepted Lean
formalization are
still open.

## Repeated primes in a normal elementary-abelian orbit product

Let \(N\triangleleft G\) be elementary abelian
of prime type \(p\). Assume \(HN\triangleleft G\),
\(H\cap N=1\), and that \(N\) is completely
reducible under conjugation by \(H\).
Then there is a group of order \([G:H]\)
whose subgroups dominate the interval
order by order. No coprimality between
\(|N|\) and \([G:HN]\) is needed.

Write \(Q=G/HN\), \(X=G/N\), and
\(Y=HN/N\triangleleft X\).
The normality assumption makes the
image of \(H\) in the action on
\(N\) normal, since \(N\) centralizes
itself. Write the module as
\(N=N_0\oplus N_1\), where
\(N_0=N^H\) is the trivial
isotypic component and
\(N_1=[H,N]\) is the sum of
the nontrivial components.
Both are \(G\)-invariant and
the action on \(N_0\) descends
to \(Q\). Use the comparison
group
\[
                 (N_0\rtimes Q)\times N_1 .
\]

For an overgroup \(K\ge H\),
let \(D=K\cap N\) and
\(J=KN/N\). Then \(Y\le J\le X\),
and \(D=D_0\oplus D_1\)
according to the same isotypic
decomposition because it is
\(H\)-invariant. Also \(D_0\)
is invariant under \(J/Y\):
the action of the preimage
of \(J\) is generated on \(N\)
by the action of \(K\), since
\(N\) acts trivially.

For a nonempty fiber of
\((D,J)\), choose one
\(K_0/D\) as a complement in
the preimage of \(J\) modulo
\(D\). The other complements
containing \(HD/D\) are
relative cocycles
\(f:J\to N/D\) vanishing on
\(Y\). Since \(Y\triangleleft J\),
every such cocycle has
image fixed by \(Y\):
\(f(yj)=y f(j)\), whereas
\(yj=jy'\) for \(y'\in Y\)
gives \(f(yj)=f(j)\).
It also factors through
\(J/Y\). Complete reducibility
identifies the fixed subspace
of \(N/D\) with \(N_0/D_0\),
so the fiber has size
\[
              |Z^1(J/Y,N_0/D_0)|.
\]
For each corresponding graph
in \((N_0/D_0)\rtimes(J/Y)\),
its inverse image in
\(N_0\rtimes(J/Y)\), times
\(D_1\) in the second factor,
is a subgroup of the
comparison group. The
subgroups from distinct
graphs, quotient groups
or decomposed intersections
are distinct. Each has order
\(|D|[J:Y]=[K:H]\).
This proves the claimed
order-by-order comparison.

The complete-reducibility
hypothesis holds automatically
if \(N\) is an elementary
abelian minimal normal
subgroup. Indeed a simple
\(H\)-submodule has
\(G\)-conjugates that are
again simple under \(H\),
because its action image
is normal. Their sum
is semisimple and equals
\(N\) by irreducibility
under \(G\). In that case
\(N_0\) is either 0 or
\(N\), giving respectively
a direct product or the
semidirect comparison.
If \(H\cap N\) is
\(G\)-normal, it can first
be factored out without
changing the interval or
the index.

### Relative cocycles in a cyclic layer with a repeated prime

Let a finite group \(J\)
act on \(C_p\) by
\(\chi:J\to\mathbb F_p^\times\),
and let \(Y\le J\) be the
relative stabilizer.
Choose a Sylow \(P\) of
\(J\) containing a Sylow
of \(Y\), and put
\(j=v_p([J:Y])\).
For relative cocycles
vanishing on \(Y\),
restriction to \(P\)
is a homomorphism
vanishing on \(P\cap Y\),
since \(P\) acts trivially.
There are at most
\(p^j\) such restrictions.

The kernel of restriction
consists exactly of
the principal cocycles
\(x\mapsto(1-\chi(x))a\)
vanishing on \(Y\).
Indeed such a kernel
cocycle vanishes on
\(Z=\langle P,Y\rangle\).
Its values are constant
on the cosets \(xZ\),
and the number of these
cosets is prime to \(p\).
Averaging these values
gives \(a\) and the displayed
principal-cocycle formula.
Thus the kernel has
order \(p\) precisely when
\(\chi(Y)=1\) and
\(\chi(J)\ne1\); otherwise
its order is one.
In particular the relative
complement fiber is
at most \(p^{j+1}\)
in the first case
and \(p^j\) in the second.
The extra factor is
independent of how many
times \(p\) divides the
quotient index.

### Split replacement for an abelian layer

There is a reduction for arbitrary index
even without normality of \(HN\). For any
abelian normal subgroup \(N\triangleleft G\),
put \(L=H\cap N\), \(X=G/N\), and
\(Y=HN/N\). The conjugation action on
\(N\) descends to \(X\), and \(L\)
is \(Y\)-invariant. In the split group
\(G'=N\rtimes X\) use the stabilizer
\(H'=L\rtimes Y\).
Then \([H',G']\) dominates \([H,G]\)
order by order at the same index.

For a prescribed intersection \(D\ge L\)
in \(N\) and quotient \(J\ge Y\)
in \(X\), an attainable pair forces
\(D\) to be \(J\)-invariant. After
dividing the preimage of \(J\)
by \(D\), the desired subgroups
are complements to \(N/D\)
containing the image of \(H\).
If the fiber is nonempty,
a reference complement makes
their number precisely the
number of crossed homomorphisms
\(J\to N/D\) zero on \(Y\).
In the split group the standard
complement gives this fiber
for every \(J\)-invariant \(D\),
and the same crossed homomorphism
description applies. Both fibers
have relative order
\([D:L][J:Y]\). Thus split
replacement removes the
extension class as a possible
obstruction for a single
abelian layer. The remaining
difficulty is to replace the
quotient interval by a group
of order its index while
retaining enough relative
cocycle fibers.

### Removing semisimplicity from the normal orbit-product case

The split replacement can be
iterated inside its abelian
kernel. In \(N\rtimes X\) let
\(M\) be an \(X\)-invariant
subgroup of \(N\). Replacing
the extension across \(M\)
by the split one yields
\[
 M\rtimes((N/M)\rtimes X)
       \cong (M\oplus N/M)\rtimes X ,
\]
since \(N/M\) acts trivially
on \(M\). The new stabilizer
is
\[
 ((L\cap M)\oplus(L+M)/M)\rtimes Y .
\]
Thus a composition series
of \(N\) as a finite abelian
group with \(X\)-action can
be split successively
into its simple factors,
each time preserving the
index and dominating the
interval order by order.
The simple factors are
elementary abelian, possibly
for different primes.

If \(HN\triangleleft G\)
and \(H\cap N\triangleleft G\),
first divide out \(H\cap N\).
Then the stabilizer in
the split replacement is
\(Y\), and it remains \(Y\)
at every layer split.
Here \(Y\triangleleft X\),
so each of the simple
\(X\)-modules is completely
reducible upon restriction
to \(Y\), by the same
sum-of-conjugates argument
as above. Taking primary
components and their
trivial and nontrivial
\(Y\)-isotypic parts now
gives exactly the earlier
normal orbit-product
comparison, with no change
to the proof of the
relative cocycle fibers.
Hence the order-by-order
inequality holds whenever
there is an **abelian**
normal subgroup \(N\)
with both \(HN\) and
\(H\cap N\) normal in
\(G\). Neither elementary
abelianness nor a
semisimplicity assumption
on the original layer
is required.

Capped GAP enumeration checked
the comparison order by order in
six normal orbit-product examples
at indices 9, 18, 27, 40 and 54.
They include a nonsemisimple
action on a two-dimensional
elementary layer, a cyclic
order-nine layer, and a
nonsplit central extension.
A split-layer example with a
nonnormal intersection used
\(S_3\times C_3\times C_9\)
over the diagonal order-three
subgroup in the first two
factors. Replacing the cyclic
order-nine factor by its split
order-three layers increased
the interval size from 13 to
34 and dominated at every
relative order.

### A prime-order action on an abelian layer

Let \(N\triangleleft G\) be abelian of order prime to \(p\), and suppose
\([G:HN]=p^k\). Take a Sylow \(P\) of \(G/N\) containing a Sylow of
\(HN/N\). If the action image of \(P\) on \(N\) has order one or \(p\),
the subgroup comparison holds order by order. The stabilizer \(HN\) need
not be normal and \(H\cap N\) need not be invariant under all of \(G\).

First split the abelian layer. In the split group, \(N\rtimes P\) is a
transitive supplement to the stabilizer because \(P(HN/N)=G/N\).
Restriction to a transitive supplement injects the interval and preserves
relative orders. The split-composition replacement then reduces to
\(V\rtimes P\) over \(L\rtimes R\), where \(R=P\cap(HN/N)\) and \(V\) is a
direct product of elementary abelian \(r\)-groups for primes \(r\ne p\).
Replacing a composition factor cannot enlarge the action image of \(P\).
Write \(|V/L|=\prod_r r^{a_r}\), using the primary dimensions. If the
action is trivial, the relative fibers are singletons and the Gaussian
bounds for the primary subspace counts and \([R,P]\) give the elementary
direct-product comparison.

Suppose the image is
\(C_p\), with action
character \(\chi:P\to C_p\).
For \(R\le J\le P\),
a fiber over an invariant
subgroup \(D\ge L\) of
\(V\) consists of relative
complements. All cocycles
are principal by averaging
over the \(p\)-group \(J\)
on the coprime module
\(V/D\). The fiber size
is
\[
        [C_{V/D}(R):C_{V/D}(J)].
\]
If \(\chi(R)\ne1\) this
is always one, since
\(R\) and \(J\) have the
same action image.
Discarding the invariance
restrictions then gives
the same elementary
direct-product comparison.

If \(\chi(R)=1\), put \(L'=\sum_{x\in P}xL\), and let \(W=V/L'\). Form a
module \(V^*\) by adjoining a trivial complement \(U^*\) to \(W\), with
primary dimensions chosen to give \(|V^*|=|V/L|\). Give \(E=C_p^k\) its
action via a surjection onto \(C_p\), and use the comparison group
\(V^*\rtimes E\).

For an overgroup \(J\le\ker\chi\) the action is trivial and all relative
fibers are singletons. Their ranks are bounded by the Gaussian counts of
subspaces inside \(V^*\). For a \(J\) with \(\chi(J)=C_p\), each invariant
\(D\ge L\) contains \(L'\). Assign it the subgroup \((D/L')\oplus U^*\) of
\(V^*\), of order \([D:L]\). Its quotient module is exactly \(V/D\),
including the action of the image \(C_p\). Over any subgroup of \(E\)
mapping onto \(C_p\), the corresponding fiber in the comparison group
therefore has the same size.

At each relative \(p\)-order \(p^j\), the undetected overgroups in
\([R,P]\) are bounded by \({k-1\brack j}_p\) from the interval inside
\(\ker\chi\). The detected overgroups are bounded by \({k\brack
j}_p-{k-1\brack j}_p\) by the cyclic-character Gaussian bound above. Both
bounds are attained by the respective classes of subgroups of \(E\) with
its chosen character. Combining them with the primary-order fiber bounds
proves the claim.

Two capped GAP checks used an elementary layer of order 16 and a
complement of order 27 with cyclic action of order three. The first had a
nonnormal quotient stabilizer and a noninvariant line in the layer. All 37
overgroups at index 72 were bounded order by order. In the second the
relative stabilizer acted nontrivially on the layer, and the
direct-product comparison bounded all six overgroups at index 36.

### A squarefree quotient with a prime-order action

The same construction gives a total-count result when \(N\) is abelian
normal, \(m=[G:HN]\) is squarefree and coprime to \(|N|\), and the action
of \(G/N\) on \(N\) has prime order or is trivial. The index \([G:H]\) may
still contain repeated primes from \(N\).

Split and grade the abelian layer as above, and write the resulting
interval as \([L\rtimes Y,V\rtimes X]\). Let \(\chi:X\to C_p\) give the
action when it is nontrivial. In a fiber over \(Y\le J\le X\) and \(D\ge
L\) invariant under \(J\), relative cocycles are principal even if \(|J|\)
is not coprime to \(|V|\). Average over the cosets of \(Y\) instead: a
relative cocycle is constant on right cosets, and \([J:Y]\) is invertible
on \(V/D\) by coprimality. Its fiber size is \([C_{V/D}(Y):C_{V/D}(J)]\).
If \(\chi(Y)\ne1\) this is always one. The squarefree quotient comparison,
times a central elementary primary group of order \([V:L]\), then
suffices. The trivial action is handled identically.

If \(\chi(Y)=1\), form \(L'\), \(W\), and \(V^*\) exactly as in the
prime-power quotient argument. Denote by \(T_0\) the total number of
subgroups of \(V^*\). Let \(T_1\) be the sum, over \(C_p\)-invariant
\(D^*\le V^*\), of \([V^*/D^*:C_{V^*/D^*}(C_p)]\). The preceding
construction bounds the total relative fiber over any quotient overgroup
by \(T_0\) if its action is trivial and by \(T_1\) otherwise.

If \(T_1\le T_0\), apply the unweighted squarefree quotient comparison,
and multiply by the central factor \(V^*\). Otherwise mark the prime \(p\)
by the character trivial on \(Y\), and use weight \(T_0\) when the
subgroup misses this prime and weight \(T_1\) when it detects the prime.
This weight is inclusion-monotone. The squarefree comparison retains a
nontrivial \(C_p\)-character, and every subgroup of the comparison group
detects it exactly when its order is divisible by \(p\). Use that
character for the action on \(V^*\). The resulting semidirect product has
precisely \(T_0\) or \(T_1\) subgroups over each quotient subgroup, since
its order is coprime to \(|V^*|\). This proves the total comparison.

Capped GAP counts checked both weight choices. For the sign action of
\(S_5\) on \(C_3^2\) over a point-fixing \(A_4\), the comparison matched
56 overgroups at index 90. For an irreducible \(C_5\) action on \(C_2^4\),
with the quotient interval from \(C_5\times S_3\) over an involution in
\(S_3\), the central product comparison bounded 168 by 268 at index 240.

### Scalar actions with more than one marked prime

In the same coprime squarefree quotient case, the assumption that the
action image has prime order can be removed when the action is scalar on
each elementary primary factor. This includes an abelian normal layer
acted on by power automorphisms: after splitting and grading it, the
action is scalar modulo each prime. Then every subspace of each primary
component is invariant, so the intersection with the layer can be factored
out. Write \(V_r\) for the resulting primary vector spaces.

For each \(r\) such that \(Y\) acts trivially on \(V_r\), the scalar
character \(\chi_r:X\to \mathbb F_r^\times\) has cyclic image of
squarefree order dividing \([X:Y]\). Let \(B_r\) be its set of prime
divisors. Each is marked in the quotient. For a quotient overgroup with
marked prime set \(S\), the fiber contribution at \(D_r\le V_r\) is
\([V_r:D_r]\) if \(S\cap B_r\) is nonempty and one otherwise, by the
relative averaging formula. If \(Y\) acts nontrivially on \(V_r\), the
relative complement factor is always one, and one can use a central
primary factor in the comparison.

Sum over each \(D_r\) and multiply the resulting functions over \(r\).
This gives an inclusion-monotone weight on the marked sets. Apply the
squarefree weighted comparison to the quotient. For each \(r\) use the
retained prime characters at \(B_r\), embedded as the mutually coprime
prime parts of the cyclic scalar group. These actions reproduce whether a
subgroup detects \(B_r\), and all subspaces remain invariant. The
semidirect product of \(\prod_r V_r\) with the quotient comparison
therefore realizes the required fiber weight. No single prime-order action
hypothesis is needed in this scalar case.

An exact GAP example with the scalar image \(C_6\) on \(C_7^2\), using the
quotient interval from \(S_5\times C_3\) over a point-fixing \(A_4\),
matched all 656 overgroups at index 1470. Both 2 and 3 are used as marks
in the comparison.

### Prime-power quotient with a cyclic scalar image

For the prime-power quotient \([G:HN]=p^k\), assume again that \(N\) is
abelian of order prime to \(p\). Suppose the Sylow \(P\) of \(G/N\) used
in the restriction has a cyclic action image and acts by power
automorphisms on \(N\). The order-by-order comparison holds even if the
image has order larger than \(p\).

Split, restrict to \(P\), and grade the abelian layer as above. On the
resulting primary vector spaces the action of \(P\) is scalar, so the
bottom intersection can be factored out. For each primary space on which
the relative stabilizer \(R\) acts nontrivially, the complement factor is
always one. Make these spaces central in the comparison. The remaining
action is by a cyclic character \(\chi\) of \(p\)-power order trivial on
\(R\). If that character is trivial, use the elementary direct product.

Otherwise bound all detected overgroups of relative order \(p^j\) by the
cyclic-character Gaussian bound \({k\brack j}_p-{k-1\brack j}_p\). The
undetected count is at most \({k-1\brack j}_p\) since the kernel interval
has index at most \(p^{k-1}\). In the comparison let \(C_p^k\) act through
one nontrivial \(C_p\) character, acting by order-\(p\) scalars on every
primary space whose remaining action is nontrivial. Such scalars exist
since the original characters had nontrivial \(p\)-power order. Use the
same central spaces as above. Among detected overgroups this may activate
more primary actions than in the original interval, which only increases
the complement factors. Among undetected overgroups all these actions are
trivial. The two Gaussian counts and the corresponding primary bounds give
the comparison in each relative order.

### Scalar layers sharing marked primes with a squarefree quotient

Let \(N\triangleleft G\) be abelian and suppose that
\(m=[G:HN]\) is squarefree. After split replacement and
grading, suppose the action on each elementary primary
component is scalar. This holds in particular for an
action by power automorphisms on the original abelian
layer. Suppose also that each prime dividing both
\(|N|\) and \(m\) is marked in the quotient interval:
there is a nontrivial map \(G/N\to C_r\) vanishing on
\(HN/N\) for each such prime \(r\). Then the total
comparison holds, without the coprimality assumption
of the preceding scalar argument.

Indeed, every subspace of a scalar component is
invariant, so the bottom intersection in the
graded layer can be divided out. Write the new
interval as \([Y,V\rtimes X]\), with the stabilizer
\(Y\le X\) and primary components \(V_r\).
Fix \(J\ge Y\) and a component quotient \(A=V_r/D_r\)
where the intersection with the layer is \(D_r\).
Let \(\chi\) be the scalar character on \(V_r\).
When \(r\nmid[J:Y]\), relative cocycles are
principal by averaging over the cosets of \(Y\).
When \(r\mid[J:Y]\), take
\(J_1=J\cap\ker\psi_r\) for a marked character
\(\psi_r:X\to C_r\). Then \(Y\le J_1\),
\([J:J_1]=r\) and \([J_1:Y]\) is prime to \(r\).
For uniform notation put \(J_1=J\) in the first
case.

If \(\chi(J)\ne1\), then \(\chi(J_1)=\chi(J)\),
since the scalar group has order prime to \(r\).
Restrict a relative cocycle to \(J_1\) and subtract
the principal cocycle supplied by averaging there.
Its parameter is fixed by \(Y\), so the remaining
cocycle still vanishes on \(Y\). It now vanishes
on \(J_1\), and normality of \(J_1\) forces its
values to be fixed by \(J_1\). This fixed space is
zero. Thus all relative cocycles are principal,
and there are \(|A|\) when \(\chi(Y)=1\), and one
when \(\chi(Y)\ne1\). If \(\chi(J)=1\), the
relative cocycles are homomorphisms and vanish
on \(J_1\) by the same averaging. Their number is
\(|A|\) when \(r\mid[J:Y]\) and one otherwise.

Consequently, for a component on which \(Y\)
acts trivially, the complement factor is \(|A|\)
exactly when either \(r\mid[J:Y]\) or \(J\) detects
one of the primes of the scalar image.
All these detection primes are marked by
hypothesis or by the scalar character. If \(Y\)
acts nontrivially the component contributes
one complement, and a central component
suffices for the comparison. Sum the
fiber counts over all subspaces \(D_r\)
and multiply over the primary components.
The resulting function of the marked set is
inclusion-monotone.

Use the weighted squarefree comparison in
the quotient and equip its comparison group
with the scalar actions defined by its
retained characters as before. In a quotient
subgroup the extra factor from the prime
\(r\) is now detected by the retained
\(r\)-character. The same normal-kernel
averaging calculation applies in this
comparison group, including the case in
which the subgroup order is divisible by
\(r\). Thus the split product realizes at
least the required weight for each
quotient subgroup. Its order is the full
index \([G:H]\).

Two capped GAP checks used the sign action of \(S_5\)
on \(C_3^2\) with an additional cyclic factor of
order three in the acting group. For the stabilizer
\(A_4\) in \(S_5\), the marked comparison matched
144 overgroups at index 270. For the stabilizer
\(S_4\), which acts nontrivially on the layer, the
central comparison bounded 24 by 56 at index 135.

### The norm kernel for a shared marked prime

The repeated-prime calculation gives an exact fiber
formula even with a nonscalar action in characteristic
\(r\). Let \(A\) be an elementary abelian
\(r\)-module for \(J\), let \(Y\le J\), and suppose
that the \(r\)-part of \([J:Y]\) is at most \(r\).
If \(r\mid[J:Y]\), assume a normal subgroup
\(J_1\ge Y\) of index \(r\) in \(J\) is given.
If \(r\nmid[J:Y]\), put \(J_1=J\).

Restriction of a relative cocycle to \(J_1\)
is principal by averaging over \(J_1/Y\)
as a coset set. All such principal cocycles
are restrictions of principal cocycles on
\(J\), with parameter in \(A^Y\), so the image
of restriction has size \(|A^Y|/|A^{J_1}|\).
Its kernel is the inflated cocycle group
from \(J/J_1\) on \(A^{J_1}\). If the quotient
has order \(r\) and a generator acts by
\(\tau\), that cocycle group has size
\[
  \left|\ker(1+\tau+\cdots+\tau^{r-1})\right|
     =\left|\ker((\tau-1)^{r-1})\right|.
\]
A cocycle is determined by its value on
the generator, with this norm equation
as the only relation. When \(J_1=J\) the
kernel has size one. This proves in
particular the uniform bound \(|A^Y|\),
even for a nontrivial unipotent action
of the quotient.

As a consequence the previous squarefree
quotient result also applies to an
elementary primary layer on which the
action image is an \(r\)-group, provided
\(r\) is marked when shared. For
\(r\nmid[J:Y]\), the images of \(Y\)
and \(J\) in the \(r\)-group are equal;
the relative principal cocycle is
then zero. For \(r\mid[J:Y]\) the
norm bound is at most \(|A|\), which
the central comparison layer achieves
because the quotient comparison
retains the \(r\)-character. Allowing
all intersections as subspaces
only increases the comparison
count. For example, GAP gave
two full-quotient complements
in the sign-transvection action
of \(S_5\) on \(C_2^2\) over its
point-fixing \(A_4\), agreeing
with the norm kernel. The 20 overgroups at index 40 are bounded by the 32
subgroups of the central comparison of that order.

### Scalar replacement of abelian action images

One can also allow nonscalar actions
in the squarefree quotient case.
After split replacement and grading,
suppose the action image on each
primary component \(V_r\) is abelian.
The normal \(r\)-part of such
an action image is trivial on
simple modules in characteristic
\(r\): its fixed space is nonzero
for an \(r\)-group and is invariant
under the whole action image.
Thus the graded action is coprime.

Decompose each \(V_r\) into its
\(Y\)-fixed part and its nontrivial
\(Y\)-isotypic part. Both are
\(X\)-invariant because the action
image is abelian. Every attainable
intersection \(D_r\), and also the
bottom intersection \(L_r\),
decomposes accordingly. The
nontrivial part has no relative
cocycle contribution, by the
bound \(|A^Y|\) on its quotient
by the corresponding piece of
\(D_r\). Compare it with a
central vector space of the
same dimension as that part
modulo its bottom intersection.

The action on the fixed part
has abelian image of order
dividing the squarefree
\([X:Y]\), so this image
is cyclic. Assume that its
order divides \(r-1\).
It can then be realized by a
faithful scalar character on a
comparison vector space of
dimension
\(\dim(V_r^Y)-\dim(L_r\cap V_r^Y)\).
If the original action of
\(J\) on the fixed component
is nontrivial, bound its
relative cocycles by \(|A|\);
the scalar replacement
achieves this bound.
If the action is trivial,
the exact fiber is one or
\(|A|\) according as
\(r\) is absent or present
in \([J:Y]\). Again the
scalar comparison has the
same count. Discarding
invariance restrictions
on the intersections
can only increase the
subspace counts in the
comparison. This reduces
the calculation to the
marked scalar weights
already proved, including
the shared marked primes.
GAP checked the nonscalar
sign action that inverts
only one direction of
\(C_3^2\); with the same
two quotient stabilizers
it bounded 104 by 144
at index 270, and 24
by 56 at index 135.

### Irreducible prime-order actions on a coprime layer

Suppose the split elementary abelian layer \(V=\mathbb F_r^d\)
has an irreducible action with image of prime order \(p\ne r\).
Write \(X,Y\) for the quotient group and bottom stabilizer,
and \(L\le V\) for the bottom intersection.
Assume \([X:Y]\) is squarefree and coprime to \(r\).
If \(Y\) acts nontrivially, it already has the full image.
For every \(J\ge Y\), averaging relative to \(Y\) gives
one complement per attainable intersection, since \(V/D\)
has zero fixed space unless it is zero. A central layer
of dimension \(d-\dim L\) therefore suffices.

Suppose \(Y\) acts trivially, so \(p\) is marked by the
action character. If \(0<L<V\), a \(J\) detecting the
character can have only the full layer as its intersection.
For other \(J\), the possible intersections are all
subspaces containing \(L\) and each fiber has size one
by coprime averaging. Hence the same central comparison
also works in this case. When \(L=V\), only the quotient
interval contributes.

For \(L=0\), the total fiber over a \(J\) missing the
character is the number \(s_r(d)\) of all subspaces of
\(V\). Over a \(J\) detecting it, the only intersections
are \(0,V\), with respectively \(r^d,1\) relative
complements by averaging. This gives an inclusion-monotone
weight whenever \(s_r(d)\le 1+r^d\). Use the weighted
squarefree comparison retaining the \(p\)-character and
let its comparison group act on a copy of \(V\) via that
character. Over each subgroup it realizes the corresponding
weight exactly. This is a total-count comparison, since
detection can remove intermediate layer dimensions.

The inequality holds for \(d=2\), where \(s_r(2)=r+3\),
and for \(d=3\) and \(r\ge3\), where \(s_r(3)=2r^2+2r+4\).
At \(d=3,r=2\), the inactive fiber has 16 and the active
fiber has 9. A central layer realizes the larger fiber uniformly.
The same central comparison handles any dimension for which the
inactive fiber is larger.
GAP checked the irreducible \(C_3\) action on \(C_2^2\)
with quotient \(S_5\times C_3\) and bottom projecting to the
point stabilizer \(S_4\). The comparison matched 20 at index
60 with \(L=0\), and the central comparison bounded 6 by 8
at index 30 with a line for \(L\).

### Arbitrary prime-order actions on a coprime layer

The total-count comparison extends to any elementary abelian
layer \(V\) with action image \(C_p\) and squarefree quotient
index coprime to \(r=\operatorname{char}V\). Continue to write
\(L\) for the bottom intersection. If \(Y\) surjects onto the
action image, every \(J\ge Y\) has the same action as \(Y\).
For any attainable intersection \(D\), the relative cocycles
are principal by averaging on the cosets of \(Y\) in \(J\).
Their parameter must be fixed by \(Y\), hence by \(J\), so
each relative cocycle is zero. The central layer of dimension
\(\dim V-\dim L\) dominates.

Otherwise \(Y\) acts trivially. A quotient subgroup \(J\)
has either trivial or full action, so there are just two
total fiber counts \(a\) and \(b\). The inactive count \(a\)
is the number of subspaces of \(V/L\). For the active count,
let \(M\) be the span of the \(C_p\)-orbit of \(L\). The
\(J\)-invariant intersections \(D\ge L\) are exactly the
\(C_p\)-invariant subspaces containing \(M\). For each, the
number of relative principal cocycles is
\(\lvert V/D\rvert/\lvert(V/D)^{C_p}\rvert\), independent of
the choice of active \(J\). If \(a\ge b\), compare with a
central vector space of dimension \(\dim V-\dim L\).

If \(a<b\), the weight taking the values \(a,b\) is
inclusion-monotone in the marked prime \(p\). Use the
squarefree comparison retaining that character. For its
layer, take the \(C_p\)-module \(V/M\) and add a trivial
space of dimension \(\dim M-\dim L\). The inactive fiber
has size \(a\), since the comparison layer has dimension
\(\dim V-\dim L\). In the active fiber, the intersections
containing the added space alone realize the original
\(b\): they are exactly the subspaces descended from
\(D\ge M\), and the quotient by each such intersection is
the original module \(V/D\). Thus the comparison dominates
for both values of the weight. The same proof allows
several coprime primary layers with prime-order images,
since their upper weights multiply and each required
character can be retained in the squarefree comparison.

GAP verified the decreasing-weight branch for an irreducible
\(C_7\) action on \(C_2^3\), over the quotient
\(S_5\times C_7\) with a point stabilizer \(S_4\) at the
bottom. The central model bounded 50 by 64 at index 280,
and 12 by 20 at index 140 when the bottom meets the layer in
a line.

### Composite cyclic images on irreducible layers

Suppose \(V\) is irreducible for the cyclic action image
\(C_d\). Identify \(V\) with the additive group of a finite
field of characteristic \(r\), with the action given by
multiplication. For every nontrivial subgroup of the
image, the quotients by invariant subspaces have zero
fixed space. If the subgroup has order \(e\), its
invariant subspaces are exactly the linear subspaces over
the subfield of cardinality \(r^{\operatorname{ord}_e(r)}\).

In characteristic two a central layer always suffices for
this irreducible cyclic action. Assume the quotient index
is squarefree, and if it is even assume it has the global
2-character trivial on \(Y\) used above. When \(Y\) acts
nontrivially, the relative fibers have size one by the
normal-kernel bound \(\lvert(V/D)^Y\rvert\). The same
bound follows from coprime averaging if the index is odd.
When \(Y\) acts trivially and \(J\) has nontrivial action,
a fixed invariant intersection \(D\) contributes at most
\(\lvert V/D\rvert\), again by that bound. Index this many
choices by the additive cosets of \(D\). The zero coset
goes to \(D\), and a nonzero coset \(x+D\) goes to
\(D+\mathbb F_2x\). Every image contains the bottom
intersection \(L\). The images of zero cosets are subfield
subspaces. The others have binary dimension congruent to
one modulo the subfield degree \(f\), where \(f>1\).
In an image \(W\) of the second kind, \(D\) is the
unique subfield subspace of codimension one over
\(\mathbb F_2\): any two such subspaces would have
intersection of binary codimension at most two in \(W\),
whereas the dimensions of both and of their intersection
are multiples of \(f\). Once \(D\) is recovered, \(W/D\)
has exactly one nonzero element, which recovers the coset.
Thus the active total is bounded by the number of binary
subspaces of \(V/L\).

For inactive \(J\) the relative count per intersection is
one if \([J:Y]\) is odd, and \(\lvert V/D\rvert\) if it is
even. The central comparison realizes exactly these two
inactive weights, with the global character detecting the
even index. They form an inclusion-monotone upper weight
for the whole interval. This also establishes the
comparison in odd quotient index without any character
other than those already used for the squarefree theorem.
For example, the characteristic-two layer \(\mathbb F_{16}\)
with image \(C_{15}\) has 67 inactive contributions at
\(L=0\). Its exact coprime active counts for image orders
3, 5 and 15 are 37, 17 and 17 by the subfield Gaussian
counts.

In any characteristic, suppose the quotient index is
coprime to \(r\), \(Y\) acts trivially and \(L=0\).
Let \(a\) be the inactive total, and call a prime of \(d\)
eligible if its prime-order restriction has total greater
than \(a\). For any nontrivial acting subgroup its total
is bounded by that of each of its prime-order restrictions:
invariance under the larger subgroup is more restrictive,
and the fixed-free complement count at every retained
intersection is identical. If the eligible primes all
have the same subfield degree \(f\), their product divides
\(r^f-1\). Retain only their characters and realize their
combined image by scalar multiplication on \(V\) over
\(\mathbb F_{r^f}\). Every nontrivial detection then has
the same active weight, greater than \(a\). A subgroup
detecting no eligible prime has original weight at most
\(a\), so the new monotone weight dominates throughout.
If there are no eligible primes, take the central layer.

### Large layers suppress nonscalar subfield weights

The preceding characteristic-two dominance has an odd
characteristic analogue once \(k=\dim_{\mathbb F_r}(V/L)\ge5\).
For a nontrivial acting subgroup with subfield degree \(f>1\),
let \(M\) be the subfield span of \(L\). The invariant
intersections containing \(L\) correspond to subfield
subspaces in \(V/M\). Write \(m=\dim_{\mathbb F_r}(V/M)=ft\le k\)
and \(Q=r^f\). The active fiber, when \(Y\) acts trivially,
is at most
\[
B=\sum_{i=0}^t {t\brack i}_Q Q^{t-i}.
\]
This also holds for a shared marked prime by the norm-kernel
bound. For odd \(r\), we have \(B\le r^{\lfloor k^2/4\rfloor}\), which is at
most the number of subspaces of the corresponding \(k\)-dimensional central layer, by counting
graphs of linear maps between two spaces of balanced dimensions.

Here is an elementary estimate for odd \(r\). The product
formula gives \({t\brack i}_Q\le(8/7)Q^{i(t-i)}\), since the
denominator product is bounded below by \(1-1/(Q-1)\) and
\(Q\ge9\). Consequently
\(B\le(8/7)(t+1)r^{f\lfloor(t+1)^2/4\rfloor}\).
For \(m\ge7\), the exponent is at most \((m+2)^2/8\):
the expression \((m^2/f+2m+f)/4\) is convex in \(f\) on
\([2,m]\), with its maximum at \(2\). At \(m=7\) the gap
from \(\lfloor m^2/4\rfloor\) is at least two by integrality.
At \(m\ge8\) it is at least \((m-3)/2\), from
\((m^2-4m-6)/8\ge(m-3)/2\).
In both ranges the resulting power of \(r\) exceeds
\((8/7)(m/2+1)\), which bounds the prefactor.
For \(m\le6\), the only cases with \(t\ge2\) are
\((f,t)=(2,2),(2,3),(3,2)\). The \(t=2\) expression
is \(2Q^2+Q+1\le 3Q^2\), and the \(t=3\) expression is
\(Q^4+3Q^3+2Q^2+Q+1<2Q^4\). These fit under
\(r^{\lfloor k^2/4\rfloor}\) at \(k\ge\max(5,m)\).
For \(t=1\) the expression is \(1+r^m\), and \(t=0\)
gives one. In characteristic two use the direct subspace injection above.

It follows that in effective dimension at least five
an irreducible cyclic action in any characteristic can be
replaced by the character consisting only of its scalar-image
primes, namely the primes dividing both the original image
order and \(r-1\). If \(Y\) acts nontrivially, the central
model suffices by the fixed-space bound. Otherwise, when
the acting subgroup is nonscalar, the preceding estimate
bounds the whole fiber by the inactive central count.
When it is scalar, its contribution is reproduced by
the scalar character on the comparison layer. With a
shared marked \(r\), the modeled fiber is additionally
increased to the scalar active count whenever \(r\) is
detected. Thus the comparison weight is inclusion-monotone
and can be realized using the retained characters.

### Exact marked weights for supersolvable quotients

The squarefree weighted comparison for a supersolvable
ambient group \(X\) accepts every nonnegative weight on
exact marked sets. Take a normal chief series with cyclic
prime-order factors. For a minimal normal term \(N=C_s\),
its intersection with the bottom \(Y\) is either \(N\) or
trivial, so the nonnormal-intersection branch of the solvable
proof never occurs. The remaining transformations of the
weight are \(w(S)+w(S\cup\{s\})\), \(2w(S)\), and
\((1+c(S))w(S)\), in the three cases described there. They
preserve nonnegativity, which is enough for the fiber upper
bounds. The quotient stays supersolvable and the comparison
retains every mark. In particular, an exact marked set can
be assigned a large weight even if a superset has smaller
weight.

This handles arbitrary cyclic coprime action images on an
elementary layer \(V\) when the acting quotient \(X\) is
supersolvable, \(Y\) acts trivially, and the bottom
intersection \(L\) is invariant under \(X\). Assume as
above that a shared characteristic \(r\) is globally
marked. Factor out \(L\) and realize the same cyclic
action in the comparison by multiplying the corresponding
prime characters. The image is squarefree because its order
divides \([X:Y]\). For each exact marked set the image of
\(J\) is determined, so its possible invariant intersections
\(D\) in \(V/L\) are also determined. In each resulting
module \(A=(V/L)/D\), split off the \(J\)-fixed space.
The moving part has all relative cocycles principal,
by restricting to the kernel of the shared character and
using that its action image is unchanged. The fixed part
has \(|A^J|\) relative homomorphisms if \(r\) is detected
and just one otherwise. Thus the exact count at \(D\) is
\(|A|/|A^J|\) if \(r\) is absent and \(|A|\) if \(r\) is
present. Both the invariant intersections and these counts
are reproduced over each comparison subgroup with the same
marked set. Summing the weights and multiplying the
comparison order by \(|V/L|\) proves the total bound.
The calculation also permits several such primary layers
since their fiber counts multiply.

GAP checked \(\mathbb F_{16}\) with \(C_{15}\) action over
\(D_{14}\times C_{15}\), with the bottom a reflection subgroup
of \(D_{14}\). The comparison matched 276 overgroups at
index 1680.

### A shared unmarked prime can have nonprincipal relative cocycles

For an arbitrary interval \(Y\le J\) and an elementary
\(r\)-module \(A\), put \(P=\mathbb F_r[J/Y]\) and
\(U=\ker(P\to\mathbb F_r)\), the permutation augmentation
submodule. The relative cocycle group is naturally
\(\operatorname{Hom}_{\mathbb F_r J}(U,A)\). Indeed,
the universal relative cocycle is \(j\mapsto e_{jY}-e_Y\).
Conversely, the vectors \(e_{jY}-e_Y\) for the nonbase
cosets form a basis, and prescribing their images by
a relative cocycle gives a well-defined linear map which
is equivariant by the cocycle identity.

This identifies an obstruction to removing the global
character hypothesis from the fixed-space estimate.
Take \(J=A_5\), \(Y=A_4\) the point stabilizer, and
\(r=5\). In the five-point permutation module let
\(C\) be the constant line inside \(U\), and set \(A=U/C\).
The \(Y\)-fixed space of \(U\) is precisely \(C\):
a fixed vector is constant on the other four points,
and the augmentation condition makes its base coordinate
equal to that value. Since \(5\nmid |Y|\), invariants are
exact under this quotient, so \(A^Y=0\). Nevertheless
the quotient map \(U\to A\) is nonzero and gives
a nonzero relative cocycle. Its multiples give at least
five complements. There is no 5-character on \(A_5\),
which is perfect.

GAP verified that the split group \(A\rtimes A_5\) over
the point stabilizer has exactly five full-projection
complements and eight overgroups in total, at index 625.
This disproves the extension of the fiber bound
\(\lvert A^Y\rvert\) to shared unmarked primes. The group
of order 625 given by the four-dimensional elementary
abelian group has ample room for the eight overgroups.

### A prime quotient index allows every abelian layer

Let \(X/Y\) denote the quotient interval after split
replacement and grading an abelian layer, and suppose
\([X:Y]=p\) is prime. Choose a Sylow \(p\)-subgroup
\(P\) of \(X\) containing a Sylow \(p\)-subgroup of \(Y\).
Then \(P_1=P\cap Y\) has index \(p\) in \(P\), is normal
there, and \(X=PY\) as sets. Restriction to \(P\) is
injective on relative cocycles for \(X\) over \(Y\).
Indeed the value on \(xy\), for \(x\in P,y\in Y\),
equals the value on \(x\). We may also relax
\(X\)-invariance of an intersection \(D\) to \(P\)-invariance.

For a primary component \(V\) of characteristic \(p\), a
relative cocycle on \(P\) over \(P_1\) is determined by its
value on one coset generator. This gives at most \(|V/D|\)
possibilities. Put a central elementary layer of dimension
\(\dim V-\dim L\) over \(C_p\) in the comparison. At each
intersection it realizes \(|V/D|\) complements over the
full quotient, and it allows every subspace containing
the original bottom intersection \(L\) after identification
with subspaces of \(V/L\).

For characteristic \(r\ne p\), use the \(P\)-invariant
decomposition \(V=V_0\oplus V_1\) into the \(P_1\)-fixed
space and the kernel of the \(P_1\) averaging idempotent.
Every \(P_1\)-invariant subspace splits across it, including
\(L\) and each attainable \(D\). Relative cocycles on
\(P\) into \(V/D\) are principal by averaging, with
parameter fixed by \(P_1\). They depend only on
\(V_0/D_0\). The action on \(V_0\) factors through \(P/P_1\).
Let \(M\) be the invariant span of \(L_0\) under \(P/P_1\).
The comparison layer takes \(V_0/M\) with its given action
and two central spaces of dimensions \(\dim M-\dim L_0\)
and \(\dim V_1-\dim L_1\). For each \(D\), use the
comparison intersection consisting of \(D_0/M\), the
entire first central space, and the copy of \(D_1/L_1\)
in the second central space. This is injective on
intersections, preserves their dimensions relative to
the bottom, and preserves the principal cocycle count.
Over the bottom quotient both models allow at most
the full subspace count in dimension \(\dim V-\dim L\),
which the comparison realizes at every dimension.

Let the same \(C_p\) act diagonally on the resulting
primary components, using the quotient identification
\(P/P_1\cong C_p\). The comparison group has order
\([G:H]\). Multiplying the primary fiber bounds and
preserving the dimension of each intersection gives
the comparison at each relative order. In particular
this handles a shared prime without an ambient
character, and it imposes no action-image restriction
on the other primary components.

### Prime-power quotient index with normal Sylow intersection

Suppose \([X:Y]=p^a\) and a Sylow \(p\)-subgroup \(P\)
of \(X\) has \(P_1=P\cap Y\) normal in \(P\).
Again \(X=PY\), and \(J\mapsto J\cap P\) sends the quotient
interval injectively into the subgroups over \(P_1\) and
preserves relative indices. For \(R=J\cap P\), restriction
of relative cocycles from \(J\) to \(R\) is injective.
Write \(Q=P/P_1\), the common quotient comparison group.

In characteristic \(p\), a relative cocycle on \(R\)
vanishing on \(P_1\) is determined by its values on lifts of
a minimal generating set of \(R/P_1\). If the set has
\(d\) elements, this gives at most \(|V/D|^d\) choices.
A central elementary comparison layer of dimension
\(\dim V-\dim L\) realizes exactly this bound at the
corresponding intersection: the homomorphisms from
\(R/P_1\) to the additive quotient factor through its
elementary abelian Frattini quotient of dimension \(d\).

In characteristic \(r\ne p\), use the same fixed and
moving decomposition for \(P_1\) as in the prime-index
argument. Assume now that the fixed part \(L_0\) of each
bottom intersection is invariant under \(P\). This
includes a trivial bottom intersection. Use \(V_0/L_0\)
with its \(Q\)-action and a central space of dimension
\(\dim V_1-\dim L_1\). For any \(R\ge P_1\), an attainable
intersection \(D\) splits across the two parts, and the
relative cocycles on \(R\) are the principal ones with
\(P_1\)-fixed parameter. Their count depends only on the
action of \(R/P_1\) on \(V_0/D_0\). The comparison
reproduces it at the intersection consisting of \(D_0/L_0\)
and a copy of \(D_1/L_1\) in the central space. This works
for every \(R\) with one comparison action. Multiplying
the primary layers gives an order-by-order bound. For
nonnormal \(L_0\), its invariant span under \(R\) may vary
with \(R\), so the prime-index construction with the span
under all of \(P\) does not by itself give this extension.

GAP checked \(X=A_4\), \(Y=C_3\) at quotient index four.
The layer was the three-dimensional augmentation module
in characteristic three and a central line in characteristic
two. The comparison bounded 16 overgroups by 772 at index
216 and verified the bound at all 12 occurring relative orders.

### Retaining a quotient of a \(p\)-group interval

Let \(U\) be a \(p\)-group, \(B\le U\), and \(T\triangleleft U\)
contain \(B\). There is an order-by-order comparison preserving
each exact projection to \(Q=U/T\): use \(E\times Q\) with
\(E\) elementary abelian of order \([T:B]\). For a subgroup
\(R\ge B\), fix its intersection \(D=R\cap T\) and its image
\(I\le Q\). If a minimum generating set of \(I\) has size \(d\),
each of its generators has at most \([T:D]\) possible cosets
of lifts modulo \(D\) in \(R\). That tuple determines \(R\),
which is generated by the lifts and \(D\). Thus the fiber
has at most \([T:D]^d\) elements.

If \([D:B]=p^j\), the number of possibilities for \(D\) is
bounded by the Gaussian coefficient counting the order
\(p^j\) subgroups of \(E\). To see the bound for any \(p\)-group
interval of index \(p^b\), induct using a central subgroup of
order \(p\). If it is contained in the bottom, quotient it
out. Otherwise the overgroups containing it are bounded by
\({b-1\brack j-1}_p\). Overgroups avoiding it project at
relative order \(p^j\), and each fiber has at most \(p^j\)
elements: differences of complements are homomorphisms to
\(C_p\) trivial on the bottom, and the overgroup can be
generated over the bottom by at most \(j\) elements. This
gives the Gaussian recurrence. For each corresponding
intersection in \(E\), the comparison realizes \([T:D]^d\)
distinct subgroups projecting to \(I\), as graphs modulo that
intersection. Hence the bound holds simultaneously for each
\(I\) and each \(j\).

This helps with a nonnormal Sylow intersection \(P_1=P\cap Y\)
when the quotient index is a power of \(p\). Restrict the
whole split model to its transitive subgroup with quotient
\(P\), preserving relative orders by intersection, and fold
the characteristic-\(p\) layer into a \(p\)-group \(U\) whose
bottom \(B\) consists of the \(p\)-layer bottom and \(P_1\).
In each coprime layer require the \(P_1\)-fixed space to be
\(P\)-invariant, and its bottom intersection to be invariant
there. The moving complement is then \(P\)-invariant by
semisimplicity, and is the kernel of the \(P_1\) averaging
operator. Replace the moving part by a central space of
the same dimension modulo its bottom intersection. As before,
relative cocycles are principal and their parameter is fixed
by \(P_1\), so this replacement only increases the counts.

Take \(T\) to be the preimage in \(U\) of the normal closure
of \(P_1\) in \(P\). The action on each fixed space factors
through \(Q=U/T\). After factoring out its invariant bottom
intersection, the coprime layer's fibers depend only on the
exact projection \(I\le Q\). Apply the projection-preserving
\(p\)-group comparison before attaching these layers to
\(E\times Q\), using the retained \(Q\)-action. It follows
that one comparison group dominates at every relative order.
The fixed-space hypothesis holds in particular when \(P_1\)
acts trivially on the coprime layers.

GAP verified this with \(P=D_8\) and \(P_1\) generated by
a reflection, a central binary line, and a ternary line
inverted by \(P/\langle P_1^P\rangle\cong C_2\). The source
had 22 overgroups and the comparison had 54 at index 24,
with the bound checked at all eight relative orders.

### Combining Sylow projections through a nilpotent transitive subgroup

Suppose the quotient interval \(Y\le X\) in the split abelian
layer model admits a nilpotent subgroup \(P\) with \(X=PY\).
Restrict the whole split model to its transitive subgroup
over \(P\). Put \(B=P\cap Y\), and write
\(P=\prod_s P_s\), \(B=\prod_s B_s\) by Sylow factors.
For each primary layer of characteristic \(r\), assume
the fixed space of \(B_{r'}=\prod_{s\ne r}B_s\) is
\(P\)-invariant and that its bottom intersection is invariant
under \(P_{r'}=\prod_{s\ne r}P_s\). No assumption is needed
on the action of \(P_r\) on this layer.

For each \(s\) put \(T_s=\langle B_s^{P_s}\rangle\) and
\(Q_s=P_s/T_s\). Replace the \(s\)-interval by the previous
projection-preserving comparison \(E_s\times Q_s\).
If \(R_s\ge B_s\) projects to \(I_s\le Q_s\), and
\([R_s\cap T_s:B_s]=s^{j_s}\), then \(R_s\) is generated
over \(B_s\) by at most \(j_s+d(I_s)\) elements. The first
\(j_s\) generate the intersection over \(B_s\); the last
\(d(I_s)\) lift generators of \(I_s\).
Every comparison subgroup with that projection and
intersection dimension \(j_s\) is isomorphic to
\(C_s^{j_s}\times I_s\). Indeed its graph homomorphism
into \(E_s\) modulo the intersection lifts along a linear
splitting. Thus it has elementary Frattini rank
\(j_s+d(I_s)\).

Fix \(R=\prod_s R_s\) and an attainable intersection in a
layer of characteristic \(r\), and let \(A\) be the quotient
by that intersection. It splits into the \(B_{r'}\)-fixed
and moving parts by the averaging idempotent, as do the
bottom intersection and the layer. The moving parts have
no relative cocycles: restriction to \(R_{r'}\) is principal
with a \(B_{r'}\)-fixed parameter, and after subtracting that
principal cocycle the values on \(R_r\) lie in \(A^{R_{r'}}\)
by commutation. Both fixed spaces are zero on the moving
part. Replace it with a central layer of the same dimension
modulo its bottom intersection.

On the fixed part, \(B_{r'}\) is trivial and hence the
\(P_{r'}\)-action factors through \(\prod_{s\ne r}Q_s\).
Retain this action after quotienting by the invariant bottom
intersection, and give the comparison's \(r\)-factor trivial
action. For \(F=A^{R_{r'}}\) on this part, the restriction
to \(R_{r'}\) has \(|A|/|F|\) possibilities. Each remaining
relative cocycle on \(R_r\) into \(F\) is determined by at
most \(j_r+d(I_r)\) values, so the total is bounded by
\((|A|/|F|)\,|F|^{j_r+d(I_r)}\). The comparison realizes
this count at the corresponding intersection, by the
preserved prime-to-\(r\) projection and the exact Frattini
rank of its \(r\)-factor. Thus the product of the
projection-preserving bounds gives one order-by-order
comparison for the entire interval, including shared
primes, without ambient characters.

GAP verified a test with \(P=D_8\times C_3\) and \(B\)
a reflection subgroup, acting on a ternary line by the
order-two rotation character. The source had 20
overgroups and the comparison 36 at index 36, with bounds
at all nine relative orders.

### Lean-checked comparison reductions

The standalone [IntervalComparison.lean](problems/mo-242299/IntervalComparison.lean) proves the normal-bottom case in the exact shape of the upstream existential target. It also proves that intersection with a subgroup transitive on the bottom cosets injects the subgroup interval and preserves the coset index, and combines these lemmas into a comparison-lifting theorem. The upstream statement inspected at blob `629ecda98e65` remains general. These are local reductions toward it.

The same Lean file now proves that the restriction preserves every relative index, that coprime subgroup indices imply a factorization, and hence that a Sylow subgroup is transitive at prime-power index. It also proves the full upstream comparison at prime index using the cyclic group of that order.

At prime-square index, Lean now verifies the disjoint nonbase-coset bound of at most p+1 strict intermediate subgroups. The comparison group is the additive plane over ZMod p. Its p+1 lines and its two endpoints give the required subgroup count.

The Lean file also checks the quotient relative-index formula, the prime-kernel rank split, the existence of a central order-p subgroup in a nontrivial finite p-group, and transfer through a quotient whose kernel lies inside the bottom. These supply the quotient side of the prime-power induction. The bound on fibers avoiding the central layer remains to be formalized.

Lean now also checks the complementary counting bound in a split central layer. An index-p^n subgroup needs at most n relative generators, so there are at most |A|^n homomorphisms into a finite group A trivial on the bottom. Subgroups of the direct product projecting bijectively and containing the bottom give distinct such graph homomorphisms. The remaining step is to transport an arbitrary nonempty central quotient fiber into this direct-product model.

The transport is now Lean-checked: choosing a reference complement identifies any nonempty central quotient fiber with a family of graph subgroups in a direct product. A central kernel of order p therefore has at most 1 + p^n overgroups above a quotient subgroup at relative index p^n. There is at most one overgroup containing the kernel, and the rest are counted by relative homomorphisms.

The same Lean file now checks both bounds for the rank recurrence. At rank k+1 a central quotient gives at most p^(k+1) lifts per quotient subgroup of rank k+1 and one per subgroup of rank k. In the elementary abelian comparison, graphs of linear functionals and products with the new line realize these two contributions in disjoint families. If the kernel is contained in the bottom, each relative rank injects into the corresponding quotient rank.

The prime-power proof is now complete in Lean. Induction on the ambient p-group cardinality compares each relative rank using the two recurrences. Sylow restriction extends that rank bound to any finite ambient group, and summing ranks gives the upstream existential conclusion whenever the index is a prime power, including index one.

Lean now also verifies the comparison for every finite nilpotent ambient group or interval admitting a nilpotent transitive subgroup. Goursat’s lemma shows that an interval over a direct product with coprime bottom indices splits into the factor intervals. The finite nilpotent group decomposes into its Sylow factors, each handled by the prime-power comparison.

Lean now also verifies the squarefree induction step for a central prime-order layer avoided by the bottom, when the quotient index is coprime to that prime. The relative homomorphism in a complement fiber must be trivial because its kernel index divides both the relative quotient index and the layer order. Each quotient subgroup has at most two lifts, bounded by the two product subgroups supplied by the cyclic comparison factor.

Lean now also checks the unweighted nonnormal-intersection branch. When a normal layer has prime relative index, any overgroup avoiding the full layer lies in the normalizer of the bottom intersection. The quotient and normalizer comparisons give two bounds, and the larger can be doubled by a cyclic padding factor. The squarefree arithmetic makes the relative index prime whenever the normal layer has prime-power order and is avoided by the bottom. [RelativeCocycles.lean](problems/mo-242299/RelativeCocycles.lean) separately checks coprime coset averaging, the vanishing case for zero stabilizer fixed space, and the bijection with principal parameters when the bottom acts trivially and the ambient fixed space is zero.

Lean now identifies complements in a split linear extension with graphs of relative cocycles. Above the full acting quotient, a prime-order kernel has one additional overgroup containing the kernel. For a scalar line at coprime relative index, this gives exactly p+1 overgroups when the bottom acts trivially and the quotient acts nontrivially, and two otherwise. This is the local fiber count used in the marked squarefree argument.

Lean now also checks the split scalar interval sum over every quotient overgroup. For squarefree quotient index and trivial bottom action, the fiber weight depends only on whether the relative index shares a prime with the cyclic scalar image. The proof constructs prime characters of a cyclic image and verifies exactly which relative indices they detect. It also checks the comparison group order through the canonical bottom index in a split extension.

Lean now also reconstructs a squarefree cyclic action from the retained prime characters using the Chinese remainder equivalence. The combined map is surjective because each distinct prime divides the order of its image. Thus a weighted quotient comparison retaining these characters lifts through a coprime split scalar layer, with the comparison group of the required total order. The scalar weight is monotone under divisibility.

Lean now lifts the marked comparison through a possibly nonsplit prime-cyclic extension. Each quotient fiber that contains a complement is transported to its split model. A fiber without a complement has only the subgroup containing the kernel, so split replacement bounds the full interval. Conjugation on the abelian kernel descends to the quotient and gives the same scalar action for every choice of complement. The squarefree index calculation also verifies the disjointness and coprimality hypotheses when a prime-order normal subgroup is avoided by the bottom.

The same Lean development now transfers an arbitrary nonnegative relative-index weight through a coprime prime cyclic layer with a bottom disjoint from the kernel. A quotient overgroup of relative index r has one lift containing the kernel, at index pr, and at most p other lifts at index r (at most one when the bottom action is nontrivial or the quotient overgroup action is trivial). Summing those terms gives the weighted quotient bound even for a nonsplit extension. The next comparison needs to retain the quotient characters on which the induced weights depend.

Lean now identifies the induced scalar rank weight using only the relative index and the prime marks of the action image when the bottom acts trivially and the quotient index is squarefree. For a weight increasing under divisibility, the transferred weight has the same monotonicity. To complete the weighted layer comparison, match this bound with the exact weighted count in the reconstructed split comparison group.

Lean now proves the exact weighted quotient sum when a homomorphic section contains the bottom. Its restriction supplies a complement in every quotient fiber. The full-kernel lift contributes the weight at relative index pr, and the exact complement count multiplies the weight at r. The same fiber decomposition still gives the upper bound without a section. The remaining comparison must identify the marked weight of the reconstructed action with the marked weight of the original action.

Lean now lifts the marked comparison for an arbitrary nonnegative rank weight from the quotient to a possibly nonsplit prime cyclic extension. The reconstructed split action has the same image as the original quotient action, so the exact weighted split count matches the induced marked quotient weight. The comparison group has order equal to the original bottom index. This conditional lift assumes that the bottom acts trivially, the quotient index is squarefree and coprime to the layer, and the quotient comparison retains the prime characters of the action. The squarefree induction still has to construct that quotient comparison across its other branches.

Lean now proves the weighted direct-product comparison for a central prime-cyclic layer and for a prime-cyclic layer with nontrivial bottom action, assuming disjointness and coprimality with the quotient index. Both cases transfer the rank weight as w(pr) + w(r). The proof identifies centrality with trivial quotient conjugation and compares against the exact weighted sum in the direct product. A separate descent theorem shows that characters of prime order different from the layer prime factor through the quotient, preserving their surjectivity and triviality on the image of the bottom.

Lean now proves the full marked weighted induction step across an avoided prime cyclic layer. A comparison for every divisibility-monotone rank weight in the quotient yields one at the total index and retains all required prime characters. A marked character of the layer's own order forces a direct-product splitting when the quotient index is coprime to that prime. In the noncentral branch all required characters descend and can be pulled back along the comparison group's projection. The marks of the scalar action itself arise from the prime-order quotients of its cyclic image. The remaining solvable squarefree induction must cover elementary abelian layers with a nonnormal bottom intersection.

Lean now checks the weighted nonnormal-intersection comparison. The interval embeds into the quotient and normalizer intervals, with the layer prime restored to the relative indices on the quotient branch. When a divisibility-monotone weight ignores that prime, a cyclic factor doubles the larger of the two comparison sums and restores the total order. The theorem carries any supplied property shared by the two padded groups. Separately, Lean shows that the layer prime is unmarked for a minimal normal layer with nonnormal bottom intersection and coprime quotient index. A global prime character restricts surjectively to the normalizer or has its prime dividing the padding index. The marked induction still needs to connect these facts to the character-retention property for both padded groups.

[SquarefreeComparison.lean](problems/mo-242299/SquarefreeComparison.lean) assembles the marked nonnormal-intersection step entirely from marked comparisons of the two smaller intervals. Clipping ranks to divisors of each smaller index preserves both the interval sum and the model sum. Every original mark relevant at the smaller index is available there. Both padded groups recover all original marks, by quotient descent or normalizer restriction and by using the cyclic padding factor when required. The same file checks the contained-kernel quotient step and the normal-bottom case via the trivial-bottom base case. Multiplying ranks by a fixed factor preserves support on the same marks. The scalar weight transform also preserves support when the primes of the action image are among the marks. The remaining solvable induction needs the avoided cyclic-layer weight transfer in this marked-only formulation and the assembly of the normal-layer cases.

To check the combined development, compile the sibling modules `IntervalComparison.lean` and `RelativeCocycles.lean` to an external build directory with `lake env lean -o` in the matching Mathlib environment. Add that directory to `LEAN_PATH` when checking `SquarefreeComparison.lean`.

Lean now proves the full solvable squarefree comparison for MO 242299 in [SquarefreeComparison.lean](problems/mo-242299/SquarefreeComparison.lean). The avoided cyclic layer needs only the two quotient weights that its proof uses. Clipping them to divisors of the quotient index preserves the contributions and makes their marks available in the quotient. A minimal nontrivial normal subgroup of a finite solvable group is abelian by the commutator criterion, and one of its nontrivial Sylow subgroups is characteristic, so the minimal normal subgroup has prime-power order. Induction on the ambient group order now covers contained kernels, normal and nonnormal bottom intersections, and avoided prime kernels. The constant weight gives the subgroup-count comparison. Lean's axiom audit reports only propext, Classical.choice and Quot.sound. The nonsolvable squarefree and general nonsquarefree cases remain open in Lean.

Lean now proves weighted split replacement for an avoided prime-cyclic layer without a coprimality assumption. A source fiber admitting a complement has the same size as the corresponding split fiber, via the common quotient action and common projected bottom. The other fibers have at most one subgroup. The distinct ranks of the full-kernel lift and the other lifts transfer the bound to arbitrary nonnegative rank weights at the same bottom index.

Lean also bounds the number of relative scalar cocycles by the relative index in a Sylow subgroup, with an extra factor of at most the layer prime when the bottom acts trivially and the ambient scalar action is nontrivial. The difference of two cocycles agreeing on that Sylow is principal by coprime averaging. A single value detects this difference in the nontrivial scalar action. Dedekind linear independence bounds the number of prime characters trivial on the Sylow intersection by the number of its cosets. These lemmas apply when the layer prime repeats in the quotient index.

Lean identifies the relative index in a Sylow subgroup containing a Sylow of the bottom as exactly the prime-power part of the bottom index. Consequently, above a quotient overgroup of relative index r, the avoided prime-cyclic layer has at most one full-kernel lift plus the prime-power part of r times the scalar action factor in complement lifts. This gives a weighted sum over the full quotient interval. When the bottom acts trivially, nontrivial scalar action in a fiber implies that its rank and the action image order share a prime, even at nonsquarefree index. This implication gives a rank-only upper weight monotone under divisibility of positive ranks. An exact model that reproduces or dominates the repeated-prime complement counts is still needed for a general lift to the required comparison group.

Lean now realizes the inactive repeated-prime weight in an exact comparison model. The weighted subgroup count in a product with a cyclic prime factor has one full-kernel term for each quotient subgroup and one term for each prime character of that subgroup. For a quotient model with an elementary abelian Sylow direct factor, each subgroup splits over the coprime direct factors, and its prime characters form the linear dual of the elementary abelian part. The number of these characters is exactly the prime-power part of the subgroup order. Thus an inactive scalar layer lifts any comparison with this model and increases the dimension of the elementary abelian factor by one. The conditional lift is in [RepeatedPrimeComparison.lean](problems/mo-242299/RepeatedPrimeComparison.lean), checked with the same sibling module build as SquarefreeComparison.

For the active repeated-prime model, Lean now decomposes bottom-trivial cocycles of a scalar semidirect product into a linear form on the elementary abelian module and a cocycle on the acting group. The module and coefficient line must have the same scalar action. When the acting group has prime-to-p order, the count is exactly the module order times p for a nontrivial scalar character and exactly the module order for a trivial one. The unit-character construction supplies both matched actions. Lean also supplies the Schur–Zassenhaus step as a homomorphic section of any extension with coprime kernel and quotient orders. To complete the active comparison, identify each quotient-model subgroup with its matched scalar split model using that section.

Lean now proves the conditional active repeated-prime lift in [RepeatedPrimeComparison.lean](problems/mo-242299/RepeatedPrimeComparison.lean). Each subgroup of the matched scalar model splits over its projected subgroup by Schur–Zassenhaus. The scalar action on the kernel is the restriction of the same unit character, so the exact cocycle count applies to every model fiber. If no square of an image prime divides the acting group order, a model subgroup detects the action exactly when its order shares an image prime. The exact weighted sum then realizes the rank-only upper weight. A quotient comparison of the matched shape lifts at the required order, enlarging the elementary abelian module without changing the character. When the quotient index is p^a q for distinct primes p and q, the active scalar image order divides both q and p−1. Lean constructs a character on the cyclic complement of order q with image order q if q divides p−1 and order one otherwise. The same character supports every avoided cyclic p-layer, using divisibility monotonicity of the rank weight for inactive layers. The prime-index interval supplies the base at dimension zero for every weight. The assembled Lean induction now bounds every relative rank by the corresponding subgroup rank of one scalar model when the interval has a quotient tower ending at index q, with each kernel either contained in the current bottom or cyclic of order p. The weighted quotient equality also serves the squarefree proof. The remaining two-prime cases include additional p-layers below an avoided q-layer and higher-dimensional irreducible normal layers.


[CyclicImageComparison.lean](problems/mo-242299/CyclicImageComparison.lean) proves the comparison through an avoided cyclic q-layer above an interval of index p^a. For each fixed intersection with the scalar kernel and each cyclic image subgroup, a lift of an image generator determines the subgroup up to its coset modulo the intersection. The elementary product realizes the entire coset bound because any nontrivial image generator has order divisible by p. The kernel's prime-power comparison supplies an order-preserving embedding, and assembling all fibers retains each projected subgroup of the scalar image. The split q-extension of that product then dominates every nonnegative rank weight, including when the original extension is nonsplit or the bottom action is nontrivial. The same elementary interval embedding now also supplies the plain prime-power comparison.


[ElementaryProjectionComparison.lean](problems/mo-242299/ElementaryProjectionComparison.lean) checks that the full cyclic mark can be weakened to the distinction between trivial and nontrivial projection while keeping every subgroup order. Map each cyclic subgroup into the coordinate flag at the same order. First-coordinate evaluation is surjective on each nontrivial flag member. Pulling back product subgroups along that surjective restriction transfers the whole coset count. The resulting order-q lift uses an elementary abelian acting group even when the source scalar action has image order greater than p. The p-characters of each model subgroup factor through its elementary projection, and adjoining a central p-line preserves that projection shape. This gives one comparison for all weights along a two-prime cyclic-layer tower when q does not divide p−1. The alternative q-layer base also checks when p does not divide q−1: the source admits a direct-product comparison, and by assigning each coprime direct-product subgroup to its corresponding split subgroup in the scalar semidirect product, that comparison can use any scalar q-action on the elementary p-part.

Lean derives the required interval tower from any prime-cyclic quotient series of the ambient group. If an avoided layer contributes a prime to the current interval index, that prime must be p or q. The resulting comparison covers every interval of index p^a q in groups with such a series. A shared tower induction now handles both prime orderings, using the elementary acting model when q does not divide p−1 and the matched scalar complement otherwise.


[AbelianLayerComparison.lean](problems/mo-242299/AbelianLayerComparison.lean) proves the comparison at index p^a q whenever an abelian normal subgroup has relative index q over the bottom intersection. The relative ranks divisible by q come from overgroups containing the layer, and the remaining overgroups normalize the intersection. In the normalizer, factoring out the intersection gives a cyclic q-extension with prime-power quotient index. Pad its elementary acting group by independent coordinates to the dimension required by the full quotient. The q-free contributions are bounded using the normalizer model inside this padded group. The q-divisible contributions use the subgroups containing its q-kernel and the full prime-power rank comparison. If p does not divide q−1, the padded q-action is trivial and the same bounds also hold in the matched scalar complement model.

The terminal abelian layer also works in either model of the shared two-prime tower induction. Kernels contained in the bottom pass to the quotient without changing ranks, and avoided cyclic p-layers then lift the same model. The resulting comparison covers two-prime intervals admitting such a tower, even when the terminal q-relative layer has a nonnormal intersection with the bottom.

[PrimeQuotientComparison.lean](problems/mo-242299/PrimeQuotientComparison.lean) formalizes the first steps for the higher-dimensional coprime layer. Restriction to the Sylow preimage preserves each relative rank. A Sylow subgroup containing one from the bottom supplies a section aligned with the bottom, so the resulting split interval has independent kernel and quotient coordinates in its bottom. Averaging over the Sylow bottom commutes with the ambient action when the bottom is normal and splits every invariant subspace. The fixed space of an invariant quotient is the corresponding quotient of the fixed space, and the relative cocycles at invertible index are counted by fixed parameters modulo ambient invariants. A separate generator bound covers cocycles at prime index regardless of characteristic.

The full-projection fibers now also have a Lean equivalence with relative cocycles after factoring each prescribed invariant intersection. When the bottom is normal in the acting group, those cocycles take values in the bottom-fixed submodule and descend exactly to the quotient. Lean identifies this coefficient action with the quotient of the original fixed space by the fixed part of the intersection. Factoring any invariant subspace already contained in that intersection preserves the remaining action and hence the cocycles. Lean now checks that the fixed and moving quotient coordinates determine the original intersection. Their total dimension together with the fixed-span padding is the original relative dimension. The fixed span can be chosen uniformly as the least invariant subspace containing the fixed part of the bottom. Lean now realizes the quotient coordinates and full padding as a product submodule and embeds each full-projection fiber into the corresponding model fiber. The inclusion of the first quotient coordinate is injective and intertwines the action, so it transports cocycles. For projection to the bottom, Lean recovers the subgroup from its section and kernel intersection, computes its order, and proves that a linear equivalence to the comparison space transports the intersection with its relative dimension intact. Lean now joins the full-projection fibers into one injection preserving the relative dimension of the kernel intersection. For the other branch, it injects the subgroups into the comparison subspaces. The relative-index formula separates the kernel dimension and projection index, and at prime index the projection is either the bottom or the entire group. The joined map now embeds the entire split prime-quotient interval into one model with trivial bottom. Each image subgroup has order equal to the original relative index, and the model coefficient dimension is the original relative kernel dimension. Lean verifies that the Sylow bottom at prime index is normal and has order invertible in the coefficient field. The composition with Sylow restriction and the aligned section now proves the comparison for an arbitrary finite coprime elementary abelian extension of prime projected index. For a minimal normal layer in a solvable group, the prime torsion is the whole layer, and the layer prime differs from the projected index prime when the original index is not a prime power. Lean checks the resulting subgroup-count comparison under those hypotheses. The remaining nonsquarefree work includes avoided elementary abelian layers with composite projected index.

At composite projected index, [PrimeQuotientComparison.lean](problems/mo-242299/PrimeQuotientComparison.lean) now recovers each subgroup containing a normal coprime bottom section from the averaged image and the moving kernel intersection. The order of the subgroup is the product of those two coordinate orders and the order of the bottom section. The resulting product comparison works at coprime prime-power projected index with normal Sylow bottom disjoint from the kernel. Factoring an ambient-invariant bottom intersection extends the split result. With zero bottom-fixed space, every overgroup contains the section on its own projection. Passing its kernel intersection and projection to their respective quotients gives a direct-product comparison even when the bottom intersection is invariant only under the bottom. A nontrivial normal bottom action on an irreducible layer forces this zero-fixed-space case.

The Sylow-restricted interval now uses the canonical quotient action and the two bottom coordinates directly. This proves the composite projected-index comparison for invariant intersections and for irreducible layers with nontrivial normal bottom action. It also covers a nonnormal Sylow bottom if the bottom intersection spans the coefficient space under every covering projection. For arbitrary projections and intersections, Lean now gives an exact relative cocycle equivalence and counts each fiber by the order of the bottom-fixed quotient modulo the projection-fixed subspace whenever the relative index is invertible.

[ProjectedFiberComparison.lean](problems/mo-242299/ProjectedFiberComparison.lean) sums those multiplicities with the exact relative index weight. Sylow restriction supplies an upper bound for an arbitrary coprime extension with prime-power projected index. In the minimally transitive case the Sylow preimage is the whole group, so the projected group is a prime-power group and the canonical linear split interval realizes the exact weighted sum. This formula applies without normality or invariance assumptions on the bottom beyond invariance under its own projection.

The weighted formula now expresses every multiplicity as a prime power whose exponent is the image dimension of the relative moving subspace in the kernel quotient. Averaging kernels are nested under projection inclusion, with no normality requirement. If the largest relative moving subspace is contained in the bottom intersection, all fibers have size one and the comparison is a direct product. [SmallCoprimeDegree.lean](problems/mo-242299/SmallCoprimeDegree.lean) uses the finite general linear group order to obtain the same direct-product comparison below the multiplicative order of the coefficient prime modulo the projected prime. Below twice that order, if the sole relevant factor is not divisible by the square of the projected prime, every projected action image is trivial or has prime order. The dimension of a nonfixed summand is divisible by the multiplicative order. In this first active relative degree range, Lean proves every fiber has size one or the coefficient prime to the multiplicative order, including for nonnormal bottom projection. The larger value occurs exactly when the bottom acts trivially on the coefficient quotient and the projection acts nontrivially. On each saturated quotient, an invariant intersection either lies in the fixed summand or contains the entire moving block. For a chain with a nontrivial saturated action, Lean finds the least active projection; at any later projection where the saturated action is trivial, saturation has gained at least one moving-block dimension. For a cyclic projected interval, a coordinate of the elementary flag detects the projections at or above the cutoff. Lean transports kernel intersections by a linear equivalence that sends the preimage of the fixed block to the model fixed block and a lift of the moving block to the model moving block. The map preserves moving-block containment after saturation. When saturation absorbs a full moving dimension, another equivalence places the entire model moving block within its image. The comparison action on the elementary flag now has the chosen prime-order image above the cutoff and trivial image below it. Lean also verifies that the image determines the fixed space and that the moving dimension of each active action is exactly the multiplicative order. Trivial padding now realizes the full relative dimension. Lean verifies the padded fixed and moving blocks and detects trivial action on the coefficient quotient by moving-block containment after saturation. Lean now uses the count formula to reduce domination against the trivial-bottom model to one implication about surviving quotient actions. It also shows that a larger fiber must lie at a strict projection with nontrivial saturated action, and verifies model invariance from either fixed-block containment or moving-block inclusion. Lean builds the coordinate injection from a projection embedding and one kernel-space equivalence per projection, then lifts the multiplicity inequalities to a subgroup embedding preserving every relative index. The branch where every larger projection has trivial saturated action is complete and uses an exact-order elementary direct product. The active cyclic branch now has the kernel equivalence at each active projection and the alternate equivalence for projections whose saturation has absorbed a moving block. The cyclic quotient correspondence transfers the flag and its cutoff to the original projections and preserves their relative indices. Lean now selects the equivalences projection by projection and lifts the fiber embeddings to a subgroup embedding in one padded semidirect product of exact order. This handles the split normal-bottom cyclic projected quotient with the projection-chain condition. The chain condition now follows from cyclic prime-power order alone, and the subgroup comparison transfers to the original extension under Sylow restriction. Normality and cyclicity of the ambient projected quotient suffice because the chosen Sylow subgroup surjects onto it. For an invariant bottom intersection, the direct-product comparison now works even with nonnormal projected bottom when the bottom acts nontrivially: its image is the full prime-order image, and all fiber multiplicities are one. This case lifts to the original extension through Sylow restriction. For a bottom contained in the character kernel, quotienting by a normal subgroup of the kernel preserves the mark, and Lean verifies the direct factor decomposition when a central section maps bijectively to the character image. The central quotient and elementary model recurrences now count each mark separately when the central layer lies in the character kernel. If the character is bijective on the central layer, a canonical kernel lift leaves at most the corresponding prime power minus one active avoiding lifts per projected subgroup. The elementary terminal model now matches active avoiding lifts by nonzero graphs and lifts containing the central layer by cylinders. Inactive lifts inject into the central quotient and then the zero-coordinate subspaces. Lean checks the rank comparison for both marks in this terminal branch. The full marked rank induction now extends the unmarked coordinates when the central layer is in the character kernel. It compares both character classes with the same marked elementary model. The marked projection embedding now feeds the fiber comparison for trivial bottom action. Lean combines the two bottom-action cases and transfers the invariant-intersection theorem through Sylow restriction, allowing nonnormal projected bottoms and arbitrary prime-power projected intervals in this degree range. With a surviving global block, Lean detects all local active projections through the global character because a kernel of dimension smaller than the block cannot hide an active action. This supplies the marked projection comparison when the bottom acts trivially, while a nontrivial bottom action forces multiplicity one throughout. The result lifts through Sylow restriction. When global saturation kills the action, Lean still detects all projections below any active projection by one prime-order character. The saturation at an active projection uses fewer than one moving-block dimension, and the difference in saturation dimensions must be at least one full block for an active restricted action to die. The local character kernels now agree on all overlaps. The join of two distinct maximal active projections absorbs at least one full block beyond the larger of their local saturation dimensions. At the exact first active dimension, each active projection preserves the bottom intersection, the stabilizer is the greatest active projection, and a strictly larger kernel intersection has fiber size one. At the exact first active dimension at least four, the two-dimensional graphs and the whole module supply at least the field power plus one subspaces. This bounds the projected fibers and gives an exact-order comparison of total subgroup counts through Sylow restriction, without the prime-square condition. Throughout the first active degree range, the active contribution is at most the fixed-space subspace count times the field power of the moving dimension plus one. The full relative coefficient quotient has room for this product when the moving dimension is at least four. Lean checks the full exact-order total comparison and its Sylow lift without the prime-square condition. For moving dimensions two and three with positive padding, two different graph ranks plus the zero and whole subspaces supply the required capacity even when the local saturated quotient has smaller dimension than the full relative quotient. At exact dimension two the lower bound is the field size plus three subspaces, and at exact dimension three it is twice the projective plane point count plus two. These cover characteristic two at dimension two and characteristics two and three at dimension three. Outside the bottom stabilizer, an exact dimension of at most two leaves at most two overgroups per projection. The excess inside a proper stabilizer is now bounded by the extra sections over elementary projections containing the marked line. Lean combines the counts and the Sylow lift at exact moving dimensions one and two. For a proper bottom stabilizer, the model uses a prime-order subgroup of the local action image and its extra sections are counted by the dimension of the averaging kernel. The prime-square condition is unnecessary in this branch. If every strictly higher projection has trivial saturated action, each fiber has size one with no restriction on the image order. At the exact moving dimension, a projected bottom that acts after global saturation forces trivial fixed space when the coordinate intersection equals the bottom intersection. Larger intersections have coefficient quotient below the first active dimension, so their actions are trivial and all multiplicities are one. The direct-product comparison in this case preserves every relative index. At the exact moving dimension, Lean verifies that finite-field units account for the full projected-prime part of the linear automorphism group order, so every projected prime-power action has cyclic image. The marked projection embedding now works for every nontrivial cyclic character. The induction quotients by a central prime layer inside the character kernel whenever that kernel is nontrivial. The faithful cyclic base has at most one subgroup at each positive rank and matches it with an elementary subspace containing the marked line. The relative fixed-space quotient formula at exact moving degree has the same two multiplicities for arbitrary prime-power images. Combining it with the marked projection embedding preserves every relative index in the globally active, bottom-trivial case. The full exact-order total comparison at moving dimensions one and two now follows through Sylow restriction without a prime-square condition. The inactive-versus-active projection bound then closes the first active dimension in general. Outside the bottom stabilizer, an inactive source fiber has at most as many coordinates as the full relative coefficient quotient has subspaces. Inside the stabilizer an active fiber has at most the field power plus one. When the subspace bound is larger the direct product absorbs both cases. When it is smaller, the marked model realizes the subspace count at each inactive projection and the field power plus one at each active projection. The comparison now includes exact dimension three in every characteristic. The unified Sylow-lifted theorem handles every relative coefficient dimension below twice the first active dimension. The two-block projection bound uses the dimension of the moving summand after quotienting by the coordinate intersection. The intermediate invariant subspaces have one block's dimension and disjoint nonzero vectors, so their number is at most the field power of one block plus one. When each block has dimension at least three, graph subspaces of the middle rank have capacity for the entire weighted two-block count. Multiplying by the fixed-space subspace count and pulling back through the saturated quotient bounds the projection fiber by the subspaces of the full relative coefficient quotient. The one-block proof now uses the moving dimension rather than the dimension of the entire saturated quotient. If the first active dimension is at least four, the coefficient subspace count absorbs each of the zero-, one- and two-block fibers. The exact-order direct-product comparison lifts through Sylow restriction throughout the range below three times the first active dimension. The lifted total comparison also holds when the first active dimension is three. In the second active range, the one-block case uses bases of the smaller rank after duality to bound fixed-space subspaces. Graph subspaces at middle ranks in relative dimensions six through eight absorb the product in characteristic at least five. In characteristics two and three the moving block alone has the required count. Below the second active dimension the earlier exact-order comparison handles the remaining cases. The second active range for two-dimensional blocks now includes relative dimension five in every characteristic. Middle-rank graph subspaces absorb the weighted two-block count with at most one fixed dimension, and also the one-block count with up to three fixed dimensions. In relative dimension four over the two-element field the elementary recurrence gives thirty-five planes, which together with zero and the whole space absorb the weighted two-block count. In all characteristics, the scalar model on two copies of a degree-two field supplies the active weight through its extension-field lines, zero and the whole plane. Each line quotient has one section per element because a nonidentity scalar has no nonzero fixed vector in that quotient. The source projection bound in relative dimension four uses the coefficient subspace count for zero and one moving block, and the two-block weight only for a projection that preserves the bottom intersection. When the bottom stabilizer is proper, the stabilizer projections inject into the subgroups of the unmarked elementary coordinates. The scalar model has an active projection over each unmarked subgroup. Lean combines the counts in a group of order exactly the bottom index and lifts this comparison through Sylow restriction. When the bottom intersection is invariant, the four-dimensional linear group has a Sylow subgroup inside the product of the two degree-two field unit groups. Lean conjugates the source action to independent scalars on those summands. A projection on which the first character is trivial fixes an entire block, so one cyclic character marks all fully moving projections. If the projected bottom acts trivially, the marked projection embedding and the scalar-plane model give the total comparison and its Sylow lift. If the bottom acts nontrivially, its fixed space has dimension at most two. The zero-kernel multiplicity is then at most the field power of one block, and the two-block weighted bound fits in the full coefficient subspace count. Lean now checks the unified Sylow-lifted comparison below the third active dimension for every block dimension at least two. For block dimension one in relative dimension two, the proper-stabilizer branch uses the prime-field scalar plane. Outside the stabilizer the saturated coefficient quotient has dimension at most one, and inside it the model realizes the full two-block count. For an invariant diagonal plane, equality of bottom and projection fixed spaces gives unit section multiplicity. With both bottom characters active, every projection has that equality and the direct product gives the exact-index comparison. With one active bottom character, the character on the fixed line determines the marked supplement. With trivial bottom action, the scalar-plane model uses the character that detects more projections. Lean verifies all three cases and the Sylow lift for odd projected prime. At projected prime two, the invariant diagonal argument still applies. For an irreducible projection, Lean bounds the fiber by its two possible kernel intersections, with total at most the size of the bottom-fixed space plus one. This is at most the central plane weight if the bottom acts nontrivially. If the irreducible whole image is cyclic, commutativity makes the bottom-fixed space invariant, yielding a direct-product comparison whenever the bottom is active. For trivial bottom, the same cyclic image detects all active projections and the marked model applies. For active bottom and noncyclic irreducible image, coprime semisimplicity places every reducible projection in the proper stabilizer of the bottom-fixed line. Irreducible projections fit the central weight, and the proper-subgroup weight bound gives the exact-index model. Globally reducible actions split into scalar lines at projected prime two as well. For a trivial bottom and a noncyclic irreducible two-group image, the finite endomorphism field rules out a commuting image. The scalar preimage has index at least four and the bottom projection has index at least eight. A nonscalar projection has weight at most p squared plus twice p plus one. The scalar preimage therefore confines the larger weights to an interval with at least two fewer binary coordinates. Lean verifies the binary subspace count and the marked scalar comparison in this last case, completing the exact-index total comparison below three times the first active dimension for all coprime prime-power intervals. In the third active range for block dimension at least two, a three-block moving space has at most the projective-plane count of invariant intersections of each intermediate rank. The rank-one-block intersections pack disjoint nonzero vectors. The rank-two-block intersections pack annihilators because any two distinct such intersections span the moving space. Their combined weight fits under a graph-subspace count in the moving space. Together with the one- and two-block capacity bounds, Lean lifts the comparison through Sylow restriction up to four times the first active dimension for blocks of dimension at least two. For order two in dimensions six and seven, separate the bounds by moving rank. In the remaining order-one third active range, the relative dimension is three. Lean bounds the one-moving-line fibers by the central count using the plane subspace bound. The scalar three-space model realizes the weighted projective-plane count on active projections. Lean bounds the two- and three-moving-line fibers with the scalar model when the bottom stabilizer is proper and lifts the comparison through Sylow restriction. For invariant irreducible cyclic images, active bottom gives the direct product and trivial bottom uses the marked cyclic model. For diagonal actions Lean counts fixed dimensions from the trivial coordinate characters and compares fibers by both bottom and projection fixed ranks. Two bottom-trivial character marks suffice to pay for all heavier fibers in one scalar three-space model. With one bottom-trivial character, unmarked projections preserve the bottom fixed space. With none, the direct product suffices. For projected prime greater than three the three scalar factors account for the full Sylow order in the linear automorphism group. Conjugacy gives the three scalar characters and the exact-index comparison lifts to the original extension, using the proper-stabilizer theorem for noninvariant bottom. Projected primes two and three remain. For projected prime two, Lean verifies the odd index p²(p²+p+1) of the plane-and-line block subgroup and conjugates every binary action into it. When the plane stays irreducible, Lean shows that the only invariant intersections are zero, the plane, the complementary line and the full space. The intersection coordinate is determined by its quotient dimension. Each weight is bounded by the coefficient prime to that dimension and by any common exponent bound. If the projection fixes the complementary line, the common exponent is at most two and the resulting sum 2p²+p+1 fits under the central subspace count. A nontrivial bottom action caps the common exponent at two as well, even when the complementary line moves. With trivial bottom and cyclic plane image, the plane-inactive projections fix two dimensions and fit the central count. The line-inactive projections have one fixed dimension and fit the intermediate weight. Two cyclic marks then give the exact-index comparison by realizing the larger active-projection count. A reducible restriction of a globally irreducible commuting plane acts by scalars, since every eigenspace is invariant under the global image. A nontrivial binary bottom image on that plane contains a scalar involution. If the bottom also acts on the line, the bottom has no fixed vectors. Otherwise the scalar involution separates the two blocks in every kernel intersection. For each plane subspace there is one line-containing coordinate of weight one and at most one other coordinate of weight at most p. The bound (p+3)(p+1) fits under the central three-dimensional subspace count, giving the exact-index comparison. When a bottom element acts only on the line, it separates the blocks in every kernel intersection. The quotient map to the plane induces equivalences on the bottom and projection fixed spaces because its kernel has no bottom-fixed vectors. Either choice of line intersection therefore preserves the plane multiplicity. The interval count is at most twice the plane count, and a direct product of the binary plane comparison group with a cyclic group of order p realizes at least that many subgroups at the required index. Lean now checks the irreducible commuting plane case for all bottom actions. Lean now assembles the three scalar characters of the reducible plane and line and applies the diagonal theorem. The binary comparison thereby reduces to a noncommuting irreducible plane image. A bottom acting trivially on the plane but nontrivially on the line still admits the doubled plane comparison. If both bottom actions are trivial and the image is noncommuting, the scalar preimage has index at least four and the projected index exponent is at least three. For a nonscalar reducible projection, Lean separates one eigenline by removing the other two eigenvalues successively. The independent codimension weights have product (p+1)(p²+(p+1)p+1), which also bounds the four coordinates of an irreducible plane projection. The scalar active weight is at least twice that common bound for p ≥ 3. The scalar model has at most as many inactive projections as the subspace count in binary dimension a−1, while the heavier source weights occur only in the scalar preimage, with at most the count in dimension a−2. Lean combines these bounds with binary subspace growth and constructs the exact-index comparison when the noncommuting plane has trivial bottom action. For active bottom plane, Lean checks that a one-dimensional bottom-fixed plane subspace is preserved by every reducible projection. Its proper stabilizer confines the heavier weights, and the irreducible projections fit the central count. If the bottom-fixed plane is zero and the bottom fixes the complementary line, averaging over the bottom projects onto the line and splits every kernel intersection. The line-containing intersections have unit weight and the others have weight at most p. If the bottom also acts on the line, the bottom has no fixed vectors and the direct product comparison applies. This completes the projected-prime-two comparison and lifts it through Sylow restriction. For projected prime three, the diagonal subgroup has index p³(p+1)(p²+p+1). Lean verifies that the last factor is divisible by three exactly once when p ≡ 1 mod 3. Lean embeds the semidirect product of the diagonal units and all coordinate permutations, so its order has exactly the required factor of three. Sylow conjugacy gives a monomial action. A nontrivial permutation projection contains a 3-cycle and a fixed vector is determined by one coordinate, so its fixed dimension is at most one. The trivial permutation case reduces to the diagonal theorem. Lean checks that the same one-coordinate argument bounds each eigenspace of a monomial 3-cycle by one dimension. At odd projected prime and order one, every reducible three-space splits into scalar lines by the invariant complement and the odd plane comparison. A reducible projection containing a coordinate 3-cycle therefore has distinct eigenvalues on that element, and its fiber fits the separated-eigenline bound. An irreducible projection has only the zero and full kernel intersections. For trivial bottom, the heavier fibers are confined to the diagonal kernel of index three and the scalar model realizes the required total bound. For active bottom, reducible projections preserve the bottom-fixed space and belong to its proper stabilizer when the ambient action is irreducible and the fixed space is nonzero. A zero bottom-fixed space gives the direct product. These results complete the ternary case and, with the binary and larger-prime comparisons and Sylow restriction, give the coprime exact-index total bound below four times the first active dimension. For the next dimension, Lean factors each linear group term into a coefficient power, a geometric sum, and a scalar-unit factor. At order one a geometric sum of length less than the projected prime is nonzero modulo that prime. This gives diagonal form whenever the projected prime exceeds dimension, now including four-space. The scalar model counts a marked projection by summing p to the codimension of every subspace, without a dimension restriction.

### A384275 fixed points and the two Mersenne-exponent leads

- A384275 R1.H2 has no pending exact receipt. The title and body search surfaced only the closed reduction PR. I evaluated the exact greedy recurrence through 3,000,000 terms, extending the 100,000-term check described in the pinned statement. The search tracks which primes divide an older term and takes the least unused admissible multiple of a prime dividing the previous term. It matched an independent direct gcd scan term for term through 2,000. The final value was 3,124,665, the maximum was 4,166,212, and the only fixed points were 1, 2 and 9. The exclusion of later fixed points remains open. [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/statements/oeis-a384275.lean)
- For A217494 and A217498, completing the square and testing the discriminant against all 52 known Mersenne-prime exponents produced no polynomial hits in either case. A finite list of fixed trial divisors cannot handle unbounded prime exponents. For an odd prime divisor `q` of `2^p - 1` with prime `p`, the order of 2 modulo `q` is exactly `p`, so each fixed `q` can cover at most one exponent. [GIMPS exponent list](https://www.mersenne.org/primes/)

### Goldberg–Seymour stage elementarity

The cached adaptations 1019711, 1020414 and 1022497 end at H2, which assumes stage elementarity as `hNB`. The open leaf is H1. On the exact Goldberg reduction blob `41d2da3aef291776400f0b2ccfd071996ad03db2`, there is a route to H1 from an independent proof of the full Goldberg–Seymour theorem.

Apply the full theorem to the edge set `insert e s`. Since its maximum degree plus one is at most `k` but it cannot be colored with `k` colors, there is an odd vertex set `U` with more than `k * (|U| - 1) / 2` internal edges. In the given proper coloring of `s`, each color has at most `(|U| - 1) / 2` internal edges. Thus `e` is internal to `U`, and every color matches exactly `|U| - 1` vertices internally. Each color is missing at at most one vertex of `U` and has at most one edge crossing its boundary. A color missing anywhere in `U` has no crossing edge. The closure operation therefore stays inside `U`. The alternating-path extension stays inside too. Its fixed color is missing at an endpoint of `e`, so a path that leaves and returns would require two crossings of its other color. An injective path cannot traverse the sole crossing edge twice. Induction puts every stage inside the elementary set `U`.

The most direct independent Lean source is `GoldbergSeymour.noBad_all` in Traverso Gianini’s `HierFinal.lean`. Its `NoBad` definition concludes elementarity of precisely the positive stages in question. The materialized import closure contains 110 Lean files and 1,297,773 source bytes, and the source pins Lean 4.35.0-rc3 while the platform pins Lean 4.33.1. A direct bundle exceeds the 512 KiB checker limit. A viable filing would need a smaller dependency extraction or a reduction into individually checked pieces. [Pinned direct proof](https://github.com/jtraverso/goldberg-seymour/blob/76b97d2544ab1d30/GoldbergSeymour/HierFinal.lean)

The remaining dependency is a checker-sized bridge to the independently formalized full theorem. The cached H2 proof uses H1, so it cannot discharge that dependency. [Independent Lean formalization](https://www.math.cmu.edu/~wes/trellis.php) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/opg-goldbergs-conjecture.R2.lean)

Flint–Cookson Hills reuse 925899 is a separate mismatch. The source establishes eventual rank loss, which is already the landed H2 of the H3 reduction. The reduction also needs full rank at arbitrarily large heights to prove H3. That sibling H1 has earlier [receipt #30581](https://lefttosolve.com/r/30581).

### A376118 upper bound and A379603 digit sieve

- **A376118 R3.H2** is absent from upstream main, with no pending exact receipt or exact title/body PR result. The lower-bound sibling R3.H1 has landed. The deterministic scan of all 5,034,515 odd-length equality patterns gives exactly 1,093 terms below `10^24`, matching the OEIS and landed Lean lists term for term. No pattern with at least four digit classes has exactly one prime. R3.H2 still needs a kernel-checkable upper bound. [Reproduction and results](problems/a376118/README.md)
- **A379603 R1.H3.R1.H3.R1.H2** is absent from upstream main, with no pending exact receipt or exact title/body PR result. The exact suffix sieve on reduction blob `ead7fc8c6b` found no witness for all four leading blocks at lengths `11 ≤ n ≤ 21`. A depth-first traversal reuses the suffix and interval checks, enforces parity at the first digit, and rejects intervals that cannot meet the next necessary leading digit. This extended the test through `n = 27` without retaining the exponential frontier. The general exclusion remains open. [OEIS conjecture](https://oeis.org/A379603) · [Pinned sieve](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/oeis-a379603.R1.H3.R1.H3.R1.lean)

### A187808 prime-tuple tail and A000330 height

- **A187808 R2.H2.R1.H2** survived an exact search for every `641 ≤ n ≤ 1,000,000`. The search sieved the candidate linear primes and tested both quadratic values with deterministic strong tests to the first seven prime bases. Every tested value was below $2\cdot10^{12}$. The largest least four-prime index was `k = 25273` at `n = 868351`. For fixed `n`, the four forms in `k` have no prime obstruction. At primes at least five they exclude at most four residues. At three one can choose a nonzero residue of `k`, and at two one can choose odd `k` when `n` is odd. This explains why a single-prime obstruction cannot disprove the tail. It leaves the uniform existence of a witness below `n` open. [OEIS conjecture](https://oeis.org/A187808) · [Primality bounds](https://doi.org/10.1090/mcom/3134) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/oeis-a187808.R2.H2.R1.lean)
- **A000330 R1.H2** asks for a height bound that is uniform in the modulus. The local-solubility sibling H1 has landed. That makes H2 equivalent to actual three-term representation. An exact triple gives the bound, and the reduction already proves the converse by taking a modulus larger than all errors in the finite box. The cubic identity $P_r(n)+P_r(-n)=n^2$ handles every nonnegative square uniformly in `r`, using zero as the third term. Also $P_r(n)+P_r(-n-1)=(4-r)n(n+1)/2$. These identities give represented families but leave general targets open. [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/oeis-a000330.R1.lean)

### MSE 2615963 Chebyshev congruence

For an odd prime \(p\) let \(C_d\) be the rescaled polynomial in the platform statement. In \(\mathbb F_{p^2}\), parametrize \(x\in\mathbb F_p\) by \(x=u+u^{-1}\). The roots of \(u^2-xu+1=0\) belong either to \(\mathbb F_p^\times\) or to the norm-one group. Counting the two groups separately gives two preimages for every \(x\), including \(x=\pm2\) because \(u=\pm1\) belongs to both. The recurrence gives \(C_d(x)=u^d+u^{-d}\). Inversion permutes each group, and the sum of \(u^d\) over a cyclic group is its size when its order divides \(d\), and zero otherwise. Thus the sum of \(C_d(x)\) over the field is \(\mathbf 1_{p+1\mid d}-\mathbf 1_{p-1\mid d}\) modulo \(p\).

For odd squarefree \(n\), the conjectured congruence holds exactly when, for every \(p\mid n\), exactly one of \(p-1,p+1\) divides \(n-1\), and \(m=n/p\) satisfies \(m\equiv s\pmod p\), where \(s=+1\) for the \(p-1\) choice and \(s=-1\) for the \(p+1\) choice. In fact \(m\equiv s\pmod{p-s}\) as well, so \(m\ge p(p-s)+s\) for composite \(n\). Taking the largest prime divisor rules out two or three distinct prime factors. A progression search using that inequality checked all candidates through \(10^{10}\), visiting 36,409,710 progression entries and finding no simultaneous solution. The field-sum formula also agreed with the direct polynomial recurrence for every degree through 200 at every odd prime below 60.

If \(3\mid n\), then its sign is positive and \(n\equiv3\pmod4\). For any other prime divisor, \(p-s\) has valuation one at 2 and is prime to 3, since it divides \(n-1\). These conditions give \(p\equiv11\pmod{12}\) for the positive signs and \(p\equiv1\pmod{12}\) for the negative signs. The congruences \(sm\equiv1\pmod p\) require \(\sum_{p\mid n}s/p-1/n\) to be an integer. The first 1,000 primes in the two classes have reciprocal sums below 0.403 and 0.332, respectively. These bounds follow from a sieve through 100,000 and rounding each reciprocal upward to a multiple of \(10^{-12}\). If there are at most 1,001 distinct prime factors, the integer is strictly between zero and one, using \(n\ge1155\). Thus any counterexample divisible by three has at least 1,002 prime factors.

The same signed sum also gives restrictions without assuming \(3\mid n\). Write \(k=\omega(n)\), \(x_p=s_p n/p\), and \(\sum_p x_p=1+In\) with \(I\) integral. If \(k\le8\), then \(|I|<1\). For \(k=8\) use the sum of the eight smallest odd prime reciprocals plus the reciprocal of their product. For \(4\le k\le7\) use the first seven reciprocals plus \(1/1155\). Consequently \(I=0\) and \(k\) is odd, ruling out 4, 6 and 8 prime factors.

If \(n\equiv3\pmod4\), then the sign is positive for \(p\equiv3\pmod4\) and negative for \(p\equiv1\pmod4\), so every \(x_p\equiv1\pmod4\). For \(k\le71\) the positive and negative reciprocal sums are bounded above by 0.997772 and 0.672718, respectively. These upper bounds come from the first 71 primes in each class, rounding each reciprocal upward to \(10^{-12}\); the last primes are 787 and 853, respectively. Using \(n\ge1155\) again gives \(|I|<1\), hence \(\sum_p x_p=1\) and \(k\equiv1\pmod4\). The signs have product \(+1\), since \(s_p=-\chi_4(p)\), \(k\) is odd, and \(\chi_4(n)=-1\). Therefore \(\prod_p x_p=n^{k-1}\equiv1\pmod{16}\). But multiplying \(x_p=1+(x_p-1)\) modulo 16 gives \(\prod_p x_p\equiv1+\sum_p(x_p-1)=2-k\). Thus a counterexample with \(n\equiv3\pmod4\) and at most 71 prime factors can have only 17, 33, 49 or 65 factors.

The simultaneous signed conditions remain open in general. The pinned tree lacked H3 and the exact receipt lookup was clear. [Original question](https://math.stackexchange.com/questions/2615963/a-congruence-involving-chebyshev-polynomials) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/mse-2615963.R1.lean)

### A004290 repunit-divisor families

The exact block formulation expresses the shortest binary-decimal multiple of a repunit divisor through decimal digit counts of the multiples of that divisor. A finite check and a monotonic length bound establish R2.H2 for 1,596 denominator and shift families, covering all exponents of ten in those families. The general leaf still admits cores outside these families. [Derivation and reproducible check](problems/a004290/README.md)

### MO 214595 periodic divisor cover

At period 1,663,200 the original reduction leaves 47,300 classes. Twenty-seven additional congruences from primes at most \(10^8\) reduce this to 39,051. Each congruence has a verified divisor and cycle, so it excludes every matching exponent at least 512. The uncovered classes still leave the requested finiteness open. [Divisors and verification](problems/mo-214595/README.md)

### Erdős 367 exceptional windows

For fixed \(k\ge3\) and \(r\ge1\), the number of exceptions to the bound in H2 with \(n\le X\) is
\[
O_{k,r}\!\left(X^{1-(2+1/r)/(2k)}\right).
\]
Indeed, every powerful integer has a representation \(a^2b^3\) with \(b\) squarefree, according to the parity of its prime exponents. Thus there are at most \(3\sqrt T\) powerful integers through \(T\), and their reciprocal sum above \(Y\) is \(O(Y^{-1/2})\) by dyadic summation. For \(X\le n<2X\), an exception has at least one of its \(k\) powerful parts exceeding \(Y=X^{(2+1/r)/k}\). For each shift, count multiples of powerful integers above \(Y\) to get \(O_k(XY^{-1/2})\) such windows. Summing the dyadic bounds gives the claim.

The powerful part of the window product differs from the product of individual powerful parts by at most \(\prod_{p\le k-1}p^{\lceil k/p\rceil}\), with the product over primes. An extra prime factor can only come from exponent-one occurrences in individual terms when the prime divides at least two terms. That requires \(p\le k-1\), and there are at most \(\lceil k/p\rceil\) multiples of \(p\) in the window. Thus the same exceptional-set estimate, with the same exponent, also applies to the powerful part of the window product.

For \(k=3\), an exact prime-power sieve through \(n=10^7\) found 80 windows exceeding \(n^2\). The maximum ratio to \(n^2\) was at \(n=9800\), with powerful parts \(9800,9801,169\); the comparison of ratios used integer cross-multiplication. The estimates still allow infinitely many exceptional windows. The published uniform result uses a radical lower bound implied by abc. [Problem and known bounds](https://www.erdosproblems.com/367) · [Conditional Lean result](https://github.com/scottdhughes/erdos367) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/Erdos367.erdos_367.parts.i.R1.H2.R1.lean)

### Verified external proofs for the Schoenfeld and Robin leaves

- **A237721 R1.H1.R1.H2** is the square of the explicit Schoenfeld bound. On \(x\ge73.2\), multiply the strict absolute-value bound by \(8\pi>0\) and square both nonnegative sides, using \((\sqrt x)^2=x\) and \(|\psi(x)-x|^2=(\psi(x)-x)^2\). This gives the exact platform target. Andrew Sutherland's end-to-end verification checked the unconditional bound from grh-lean at 72fead10 and schoenfeld-rh-lean at 0e52d7b1 on Lean 4.35.0. The independent Schoenfeld development uses 24 of its own files and 63 modules from other projects. [Verified unconditional bound and logs](https://math.mit.edu/~drew/shortgrh/#an-arithmetic-consequence-schoenfelds-bound) · [Exact platform target](https://lefttosolve.com/p/oeis-a237721.R1.H1.R1.H2)
- **Lagarias R1.H1.R1.H1** asks for Robin's strict inequality above 5040 under the Riemann hypothesis. The independently checked Robin1984 equivalence at 5ce18bf3 gives precisely that implication. The same verification also checks the unconditional Robin and Lagarias inequalities when combined with Alpöge's proof. This verification used Lean 4.33.1 and Mathlib 0df444a3, the versions in our platform checker. [Verification and exact statements](https://math.mit.edu/~drew/grh/) · [Exact platform target](https://lefttosolve.com/p/RiemannHypothesis.lagarias_criterion.R1.H1.R1.H1)

Both exact proof paths were absent from the pinned upstream tree at a4e0dbf7e5 and had no pending exact site receipt. The platform linter permits the target prerequisite and Mathlib imports. The independently checked external modules are outside that import set, so this audit establishes the mathematics and identifies the packaging dependency. The Lean FRO and Mathlib Initiative independently certified Alpöge's proof and its statement on November 21. [Certification](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

### MO 191889 large norm and fixed cofactor

Elkies and Goel proved the original minimality statement. The exact Gaussian scan excludes every permitted cofactor in H2 for `b ≥ 10^9`, with 316 nonprimitive hits, and excludes `k = 337` throughout H2. The Tunnell and Gaussian coordinate filters retain 72,351 parameters through `10^8`. Lean checks the Tunnell coefficient identity. Applying it to the triangle premise requires a formal analytic necessity theorem, and the remaining parameters still need exclusion. [Derivation and reproduction](problems/mo-191889/README.md)
