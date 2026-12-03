# The neighboring-side digon candidate

Write V_j = exp(ijθ) for the vertices of the unit regular n-gon, with θ = 2π/n. Consider the circles on the diameters V_0 V_1 and V_0 V_{n−1}. They intersect at V_0 = 1 and W = cos θ. Indeed, the circles are reflections through the real axis and their shared points lie on that axis, where both circle equations reduce to (x−1)(x−cos θ) = 0.

For odd n > 2, the shorter arc from V_0 to W on the first circle is interrupted at its midpoint by the circle with diameter V_1 V_{(n+1)/2}. To see this, the center of the first circle is c = (V_0+V_1)/2 and its radius is sin(θ/2). Measured around c, the arguments of V_0 and W are −π/2+θ/2 and −π/2−θ/2. Their shorter arc therefore has midpoint Q = c−i sin(θ/2).

The common chord of the first circle and the circle with diameter V_1 V_{(n+1)/2} lies on the line through V_1 perpendicular to V_0−V_{(n+1)/2}. Its angle modulo π is π/2+θ/4, because V_{(n+1)/2} = exp(i(π+θ/2)). On the first circle, the arguments of V_1 and Q about c are π/2+θ/2 and −π/2. The line through them consequently has angle π/2+θ/4 modulo π. Thus Q belongs to both circles and the indicated shorter arc cannot be an edge of a digon. Reflection supplies the corresponding interruption on the other circle.

A floating-point screen checked consecutive intersection endpoints on each supporting circle for n = 3 through 40. It found no shared consecutive endpoint pairs for odd n. For n congruent to two modulo four, it found exactly n candidates, all supported by the two neighboring-side circles at a vertex. For multiples of four, there were additional candidates with disjoint diameter endpoints. A shared consecutive pair is a necessary condition for a digon. The screen does not certify the intersections or check all face incidences.

[OEIS conjecture](https://oeis.org/A359009)

## Excluding all shared-endpoint digons for odd n

Rotate the common diameter endpoint to V_0. Write t_j = jθ/2, so the tangent rays at V_0 on the circle C_j with diameter V_0 V_j have directions t_j and t_j+π. For 0 < j < k < n the second intersection P of C_j and C_k lies on their radical axis, the line from V_0 perpendicular to V_j−V_k. On both circles the ray from V_0 to P has direction t_j+t_k. Indeed, relative to their forward tangents that direction makes angles t_k and t_j in (0,π), respectively, which puts it in the inward half-plane of both circles.

On C_j the arc from V_0 towards the forward tangent reaches P after a positive central angle 2t_k. The antipode V_j occurs halfway around C_j. Thus the arc from V_0 to P avoiding V_j starts forward when k < n/2 and backward when k > n/2. The analogous arc on C_k starts forward when j < n/2 and backward when j > n/2. A digon edge cannot pass through V_j or V_k, which are also arrangement vertices.

If j < n/2 < k, the allowable tangent rays have directions t_j and t_k+π. They are consecutive in the cyclic list of tangent rays only when j = 1 and k = n−1. The midpoint obstruction above eliminates that pair. If both indices lie above n/2, reflection reduces to both below it. Now suppose j < k < n/2. Take l = j+(n+1)/2, which is at most n−1. The circle with diameter V_j V_l has common chord with C_j on the line through V_j of direction t_l modulo π. The central arguments of V_0 and V_j on C_j are t_j−π/2 and t_j+π/2. The other end of the common chord has argument 2t_l−π−(t_j+π/2) modulo 2π. Its positive angular advance from V_0 is therefore 2(t_l−t_j)−π = π/n. This lies strictly between 0 and 2t_k, so the third circle interrupts the only possible arc on C_j.

Every odd-order digon would therefore have to use two diameters with disjoint endpoints.

## Restricting shared-endpoint digons for even n

For even n ≥ 6, the same tangent argument applies to two non-antipodal diameters sharing a vertex. Reflection again reduces a same-side pair to j < k < n/2. Choose l = j+n/2+1. Since j ≤ n/2−2, this is a valid vertex index. The common-chord calculation gives an angular advance of θ on C_j. It lies strictly between 0 and 2t_k = kθ, so it blocks the candidate arc. For indices on opposite sides of n/2, the only consecutive pair of usable rays is still the pair j = 1, k = n−1.

Every antipodal diameter gives the unit circle. Its intersections with each noncentral diameter circle are precisely that diameter's two endpoints. Every polygon vertex is on the unit circle, so a digon supported by the unit circle would have to use consecutive polygon vertices. Rotate them to V_0,V_1. The inner semicircle of C_1 from V_0 to V_1 is interrupted by W = cos θ on C_{n−1}. The outer semicircle is interrupted by the second intersection with C_2. Its positive angular advance from V_0 on C_1 is 2t_2 = 2θ < π, as in the shared-endpoint calculation. The forward tangent of angle t_1 points out of the unit disk, so this is the outer semicircle. Both potential edges on C_1 are therefore interrupted.

For even n ≥ 6, any digon using diameters that share an endpoint must use the two neighboring-side circles at that endpoint. The remaining questions are whether these particular arcs always bound a face and which pairs of disjoint diameters can bound one.

## The square

For n = 4 the distinct circles are the unit circle and the four side circles. Each side circle has radius 1/√2, its center is halfway along the corresponding side, and it meets the unit circle exactly at that side's endpoints. Opposite side circles are tangent at the origin. Adjacent side circles meet at the origin and their common polygon vertex. Hence each side circle has exactly three arrangement vertices. The origin lies on its inner semicircle, since the origin is strictly inside the unit disk.

The unit circle and each side circle bound one digon between their outer arcs joining the corresponding side's endpoints. The four pairs of adjacent side circles also bound one inner digon each, between their arcs from the origin to their common vertex. For the latter, both arcs and the region they enclose are inside the unit disk except for the common polygon vertex. Each of the other side circles meets that boundary only at the origin and has a polygon vertex outside the region, so its circle with the origin removed lies outside. For an outer digon, each other side circle can meet its boundary at at most one polygon vertex, and has a polygon vertex outside the region. The same connectedness argument applies. Thus the eight regions are faces. Opposite side circles share only one vertex, so the list exhausts all possible supporting pairs and gives T(4,2) = 8.

## The neighboring-side digons exist for every even n ≥ 6

Set t = π/n, q = sin t, and use the complex coordinate w = 1/(1−z). The polygon vertex V_0 goes to infinity, W goes to X = 1/(2q²), and V_j for j ≠ 0 goes to 1/2 + (i/2) cot(jt). The two short neighboring-side arcs become rays bounding the open wedge x > X, |y| < tan(t)(x−X). For a non-antipodal circle through V_0 the image is a line with real intercept 1/(2 sin²(jt)) and slope −tan(jt). These intercepts are at most X, and the slope magnitudes are at least tan t, so no such line crosses the wedge interior or cuts either ray. The unit circle maps to x = 1/2.

Consider a circle whose diameter endpoints have half-angles a = jt and b = kt with 1 ≤ j < k ≤ n−1. Put d = b−a, s = sin d, c = cos d, and u = sin a sin b. If c = 0, the circle is the unit circle. Otherwise substitution into the circle equation gives an image circle with real center coordinate (sin²a+sin²b)/(4uc) and radius s/(4u|c|). Using sin²a+sin²b = s²+2uc, its rightmost coordinate is

- 1/2 + s(1+s)/(4uc) if c > 0.
- 1/2 + s|c|/(4u(1+s)) if c < 0.

For c < 0, use u ≥ q² and s|c| ≤ 1/2 to bound the latter by 1/2 + 1/(8q²) < X. For a fixed gap d with c > 0, u is minimized when one half-angle is t or π−t, by the identity 2u = cos d−cos(a+b). At that minimum the added term is proportional to the product sin d/sin(t+d) and (1+sin d)/cos d, both increasing for 0 < d < π/2. Thus for d ≤ π/2−2t the rightmost coordinate is at most its value for the pair (t, π/2−t), which is 1/(4q²) < X. At the remaining gap d = π/2−t, the smallest u for pairs away from the endpoints is 2q cos²t, attained at a = 2t or its reflection. This gives rightmost coordinate at most 1/2 + (1+1/cos t)/(8q²) < X, since q ≤ 1/2 and cos t ≥ √3/2.

The two exceptional circles have diameters V_1 V_{n/2} and V_{n−1} V_{n/2}. The first one meets the line supporting its neighboring-side ray at X and at the image of V_1, which is on the other side of X. Its center has coordinates ((1+q²)/(4q²), cot(t)/4). The dot product of the vector from X to this center with the direction (1,tan t) of the upper ray is (2q²−1)/(4q²) < 0. Hence every point on the upper ray beyond X is strictly farther from the center than X is. The circle misses both open rays, and its image cannot lie wholly inside the wedge since it contains the image of V_1. Reflection handles the second circle. Thus no other circle meets the open wedge, and its preimage is a face bounded by the two short arcs.

Rotation gives one such digon per vertex. Together with the exclusion above, this gives exactly n digons incident to polygon vertices for even n ≥ 6. The digons with disjoint diameter endpoints remain to be classified.

## A second orbit when four divides n

Take n divisible by four with n ≥ 8, and keep t = π/n. The diameter circles through the origin are precisely the ones with endpoints a quarter-turn apart. Their centers have common norm r = 1/√2, equal to their radii, and are spaced in angle by 2t. Choose two of those centers c and d whose smaller angular separation is π−2t. The two circles meet at 0 and P = c+d. Let L be the intersection of their open disks.

For z = ρu with ρ > 0 and |u| = 1, the disk inequalities are ρ < 2c·u and ρ < 2d·u. They force the direction of u to lie within t of the angular bisector of c,d. Adding gives ρ < (c+d)·u ≤ |P| = √2 sin t. The same bound with equality allowed holds for the closed lens, with equality only at P. Every circle that misses the origin has distance at least √2 sin t from it. Indeed for endpoints at smaller angular separation 2kt, its nearest distance from the origin is |cos(kt)−sin(kt)| = √2 sin(|kt−π/4|), and the smallest positive gap from π/4 is at least t. Thus none of those circles cuts L or the two open arcs of its boundary.

It remains to check the other circles through the origin. A center e whose direction lies strictly between c and d along the smaller arc is a positive linear combination e = αc+βd. The triangle inequality and the common norm r imply α+β > 1, since c and d are not parallel. Therefore 2e·u > ρ wherever 2c·u and 2d·u are at least ρ > 0. The whole punctured closed lens lies inside this disk. Any other center lies outside the smaller angular arc, at angular distance at least π/2+t from the bisector, because the centers are spaced by 2t. For directions of the lens, its dot product with u is nonpositive, so its circle misses that punctured lens. This exhausts the circles through the origin.

The boundary of L consists of two uninterrupted circular arcs, so L is a digon face. Its other vertex P has norm less than one, and neither of its vertices is a polygon vertex. Rotating L gives n distinct digons, since its unique nonzero boundary vertex P has an orbit of size n. This orbit and the n neighboring-side digons prove that T(n,2) ≥ 2n for n divisible by four and at least eight. The square calculation covers n = 4. Together with rotational divisibility this proves the full multiple-of-four assertion.

## The remaining diameter pairs cannot cross as chords

Suppose two noncentral diameter circles have disjoint endpoints and their two straight diameters cross. Write the endpoints of the first diameter as A,B and the second as C,D. The unit circle minus A and B consists of two arcs. Exactly one is inside the first diameter disk: if its center is c, the power of a unit point z is 2|c|²−2c·z, which changes sign at A and B. Since the diameter endpoints interleave, C and D have opposite signs for that power.

Each of the two arcs of the second diameter circle from C to D therefore contains an intersection with the first diameter circle. Two distinct circles have at most two intersections, so there is exactly one on each arc. Consequently both arcs joining those intersections on the second circle contain a polygon vertex. Neither arc can be a single edge of a digon. This excludes every pair with crossing straight diameters.

For the remaining disjoint pairs, both putative digon vertices must be strictly inside the unit disk or both strictly outside. In fact, the arcs of either supporting circle between its own polygon endpoints each lie wholly on one side of the unit circle. A digon edge must avoid those endpoints and therefore stay on one of those arcs.

## Exterior intersections require nested minor arcs

Let a noncentral diameter have endpoints at arguments φ−m and φ+m, with 0 < m < π/2. Its disk has center cos(m) exp(iφ) and radius sin m. If z = r exp(iγ) is in this closed disk and r > 1, the disk inequality gives

    cos(γ−φ) ≥ (r²+cos(2m))/(2r cos m) > cos m.

The strict inequality follows because the difference of the numerators is r²+cos(2m)−2r cos²m = (r−1)(r−cos(2m)) > 0. Thus the direction γ lies strictly in the shorter unit-circle arc between the diameter endpoints.

Two circles whose minor arcs are disjoint therefore cannot meet outside the unit circle. For disjoint endpoints and noncrossing chords, two intersecting minor arcs must be nested. After excluding the unit circle as a digon support, this leaves only nested minor arcs for any exterior digon with disjoint endpoints. Interior digons are not subject to this restriction.

## Exact test for an interruption

An arc between the two intersections of circles with centers c,d and radii r,s lies on one strict side of their radical axis. Use the affine function

    f(z) = 2(d−c)·z + |c|²−|d|²−r²+s²

to identify the side. Suppose a third circle has center e and radius h. For e ≠ c put v = e−c, D = |v|², K = (D+r²−h²)/2, and H = r²D−K². Its intersections with the first circle are absent if H < 0. Otherwise they are

    z± = c + (Kv ± √H Jv)/D,

where J rotates a vector counterclockwise by π/2. This follows by fixing the projection onto v with the radical-axis equation and using |z−c|² = r². If e = c, distinct circles do not meet. The sign of f(z±) tells whether the third circle interrupts the chosen open arc. This includes tangencies (H = 0), while f(z±) = 0 corresponds to an existing endpoint. The sign is that of an expression A ± B√H and can be decided by comparing signs and the squares A² and B²H. Thus an exact intersection test can work with the real algebraic vertex coordinates and avoids computing angles or sorting floating-point intersection points.

## The apparent extra candidates at n = 46

The floating-point screen initially returned 50 shared endpoint pairs, four more than the 46 neighboring-side digons. The extra pairs are rotations and reflections of the circles on diameters (1,31) and (3,29). Both centers lie on the same ray. In coordinates along that ray, write a = cos(16π/46), b = cos(20π/46). The centers are (a,0) and (b,0), and the squared radii are 1−a² and 1−b². Subtracting their circle equations gives x = a+b at either intersection, and substitution gives y² = 1−a²−b². Both a and b are less than 1/2, so the two intersections are separated by more than √2. The screen's purported endpoints for each extra candidate were less than 10⁻⁷ apart, both near the same intersection. They cannot represent the two vertices of a digon on those circles.

A second numerical check matched each candidate's endpoints to the two intersections of its actual supporting circles and required distinct matches. At n = 46 it retained exactly the 46 neighboring-side pairs. This checks the source of the spurious candidates, while a general exclusion of disjoint supports at orders congruent to two modulo four is still needed.

## Nested diameters with a common bisector

Two noncentral diameters with the same minor-arc bisector and disjoint endpoints cannot support a digon. Rotate the bisector to angle zero and write their endpoint angles as ±a and ±b, where 0 < a < b < π/2. Their intersection points, if distinct and real, have x = cos a+cos b and y = ±h, with h² = 1−cos²a−cos²b. In particular h² > 0.

Use the additional circle on endpoints of angles a and −b. At the two intersections of the original circles its power is

    A ± B,   A = h²+cos(a+b),   B = (sin b−sin a)h.

Put Σ = (a+b)/2, δ = (b−a)/2, and U = −cos(a+b). Then h² = U cos(2δ), so U > 0, A = −2U sin²δ, and B = 2 cos Σ sin δ √(U cos(2δ)). The inequality B² > A² reduces to cos²Σ cos(2δ) > U sin²δ. Since U = 1−2cos²Σ, this is equivalent to cos²Σ > sin²δ, which follows from Σ+δ = b < π/2.

The powers therefore have opposite signs at the two intersections. Every arc between those points on either original circle contains a zero of the power of the additional circle. Hence both potential digon boundaries are interrupted. The argument applies to arbitrary unit-circle endpoints with that symmetry.

## Nested minor arcs cannot yield interior intersections

For a noncentral diameter with center cos(m) exp(iφ), rotate coordinates so that φ = 0. Its straight chord lies on x = cos m. On its diameter circle the power identity is |z|² = 2 cos(m) x−cos(2m). In particular a point P of the diameter circle strictly inside the unit disk satisfies x < cos m. All points of the minor unit-circle arc lie on the other side of that chord. Thus the rays from P to the points of the minor arc stay in one open half-plane of directions. Its directed angular span is π/2, because its endpoint rays are perpendicular and the span is less than π.

From any point strictly inside the unit disk, the map from a unit-circle point to its ray direction about P is a continuous orientation-preserving bijection. Each ray meets the unit circle at exactly one point, and the orientation follows by moving P continuously to the origin. Consequently a minor arc strictly containing another with disjoint endpoints must have strictly larger directed angular span. They cannot both have span π/2. Hence diameter circles with nested minor arcs have no intersections strictly inside the unit circle.

Together with the exterior restriction, this gives disjoint minor arcs for the remaining interior digon cases and nested minor arcs for the remaining exterior cases.

## Exactly one orbit supported by two circles through the origin

Let n ≥ 8 be divisible by four. For two distinct centers c,d of circles through the origin, let γ be their smaller angular separation. An opposite pair is tangent and gives no digon. Otherwise their second intersection is P = c+d with |P| = √2 cos(γ/2). If γ < π/2, P is outside the unit disk while the origin is inside. Each arc between them on a supporting circle must pass a polygon vertex. If γ = π/2, P is a polygon vertex and the two diameters share that endpoint. The earlier shared-endpoint restriction excludes this pair, since quarter-turn diameters are not neighboring sides for n ≥ 8.

Suppose π/2 < γ ≤ π−4t. Relative to the bisector, the two centers point at angles −γ/2 and γ/2. Choose the next center e beyond d, at γ/2+2t ≤ π/2. There is a unit direction u along the bisector or arbitrarily close on the d side for which

    0 < e·u < min(c·u,d·u).

Indeed at the bisector the two right-hand projections are equal and strictly larger than e·u. If e·u is zero there, a sufficiently small turn towards e makes it positive and preserves the strict upper bounds. The point 2(e·u)u is then on the circle centered at e and strictly inside the lens of c,d.

The lens lies within radius |P| < 1, so a polygon endpoint on the circle centered at e is outside it. Removing the origin leaves that circle connected. The point P is also off the circle centered at e, because along the bisector the radial intersection of that circle is strictly nearer the origin than P. Thus the circle centered at e must cross an open boundary arc of the lens. Since P and the origin are both interior to the unit disk, the lens arcs are the only arcs between them that avoid polygon endpoints. This rules out the pair.

The only remaining separation is γ = π−2t, already shown to give a digon. There are exactly n unordered pairs with this separation, so precisely n digons have two supporting circles through the origin.

## Opposite minor-arc bisectors

Disjoint diameters with opposite minor-arc bisectors also cannot support a digon. Rotate them to endpoint angles ±a and π±b, with 0 < a,b < π/2. Their centers have first coordinates cos a and −cos b. If the circles meet at two distinct points, subtracting their equations gives x = cos a−cos b and y = ±h, with h² = 1−cos²a−cos²b > 0.

On the additional circle with endpoints at angles a and π−b, the powers of those two intersections are A ± B, where A = h²−cos(a+b) and B = (sin a+sin b)h. Put Σ = (a+b)/2, δ = (b−a)/2, and U = −cos(a+b). Then h² = U cos(2δ), A = 2U cos²δ, and B = 2 sin Σ cos δ √(U cos(2δ)). The inequality B² > A² reduces to sin²Σ cos(2δ) > U cos²δ. Since U = 2 sin²Σ−1, this is equivalent to cos²δ > sin²Σ. It holds because Σ+|δ| = max(a,b) < π/2.

Thus the additional circle has opposite powers at the two intersections. Every arc between those intersections on either support meets that circle, so the pair cannot bound a digon.

## An angular bound from circles sharing a diameter endpoint

Fix a noncentral supporting circle on V_0,V_j. Measure central angles on it from V_0 in the positive direction. For k different from 0 and j, the circle on V_0,V_k meets it again at central angle kθ, by the radical-axis calculation in the shared-endpoint argument. The same calculation with V_j as the base vertex gives intersections at angles π+(k−j)θ for k different from 0 and j. Either formula can land at a polygon vertex, which is already a marked point. Include V_0 and V_j themselves.

For even n the two angle grids coincide. The first grid lacks only jθ and the second only π−jθ after including the endpoints. Hence the full grid of spacing θ is marked, except possibly one position when 2jθ ≡ π modulo 2π. This exception is precisely a quarter-turn diameter, whose circle passes through the origin. Every open edge on an even-order supporting circle therefore spans at most θ, or at most 2θ for a quarter-turn diameter.

For odd n the grids are offset by θ/2. Their union has spacing θ/2 and at most two missing positions, so every open edge spans at most 3θ/2. If the two missing positions are nonconsecutive the bound improves to θ. These are upper bounds since intersections with other circles can add marks.

For odd $n$, rotate and orient the diameter so that $1 \le j < n/2$. In units of $\theta/2$, the two possible holes have indices $2j$ and $n-2j$ modulo $2n$. Their difference $n-4j$ lies strictly between $-n$ and $n$. The holes are therefore adjacent exactly when $|n-4j|=1$, that is, when $j$ is the nearest integer to $n/4$. Every other supporting diameter has edge span at most $\theta$.

In particular, for a disjoint pair with supporting radii r and s, the distance between its two circle intersections must be at most 2r sin(g/2) and 2s sin(g'/2), where g and g' are the respective angle bounds. Any pair failing these inequalities cannot support a digon, regardless of which other arrangement circles meet its boundary.

## Screening the angular gaps

A floating-point screen put the two candidate intersections on each supporting circle's endpoint grid and required one of the intervening arcs to contain no grid point. One diameter was rotated to (0,j) with j < n/2. For the sampled odd orders 15, 25, 41, 51, 61, 75, 81, 91, 99, 101, and 121, the grid removed every disjoint pair. At n = 151, however, four records passed. They are the pairs (0,23) with (27,53) or (121,147), and (0,26) with (30,53) or (124,147). In that order, the circles on (8,103), (2,32), (3,93), and (2,35) cut the short arc on each support in a subsequent numerical intersection calculation. Thus the endpoint-grid approach alone leaves cases requiring additional circles, even for odd n.

No exterior pair passed the grid in these odd orders or in the sampled even orders 18, 20, 26, 30, 40, 42, and 50. This is numerical evidence for investigating an exterior exclusion using just the grid.

The [order-151 blocker verifier](check_order151_blockers.py) now certifies those four interruptions with outward-rounded rational intervals. Machin's identity brackets π, the Taylor remainder and a derivative bound enclose the vertex coordinates, and integer square roots enclose the circle intersections. In each record the blocker's power has strictly opposite signs at the two intersections, so it cuts both proposed boundary arcs. Run the file directly with Python 3 and assertions enabled. The grid scan that identified the four records remains floating-point.

## Exhaustive verification at n = 151

The [order-151 grid verifier](check_order151_grid.py) checks every disjoint noncrossing pair after rotating one diameter to (0,j) for 1 ≤ j ≤ 75. Of the 551,300 records, 292,600 have a strictly negative circle-intersection discriminant. For 258,696 records, two marked vertices on one supporting circle lie strictly on opposite sides of its radical axis with the other support, so both arcs between any support intersections are interrupted. The remaining four records have the independently certified blocking circles above.

The script uses floating point to select which certificate to try. Every exclusion is tested with rational intervals and the script fails if a certificate cannot be verified. Run it directly with Python 3 and assertions enabled. Together with the geometric exclusions for shared endpoints and crossing chords, this certifies T(151,2) = 0.

## Complementary diameter gaps for orders congruent to two modulo four

For n = 4k+2 consider the disjoint pair (0,j) and (k+j,3k+1), with 1 ≤ j < n/2. Their minor half-angles a = jt and b = π/2−a are complementary. The two centers make an angle π−t. These pairs and their reflections recur among the candidates left by the endpoint grid.

Rotate the first center to the positive real axis. Write c = cos a and s = sin a. The first circle has center (c,0) and radius s. The second has center (−s cos t,s sin t) and radius c. Rotating the second circle through 2t reflects its center across the real axis. The powers of a point on the unrotated second circle with respect to the rotated one therefore have signs determined by the sign of its y-coordinate.

The radical axis of the original pair crosses the real axis at

    x = (c²−s²)/(c+s cos t).

For a < π/4, this point is strictly inside the first disk. Indeed its distance from the first center is

    c−x = s (s+c cos t)/(c+s cos t) < s,

because c > s and cos t < 1. Hence the radical axis cuts the first circle at two points with opposite y signs. They are the two intersections of the supporting circles, and the rotated second circle has opposite powers there. It cuts all arcs between them. For a > π/4, swap the circles and reflect the coordinate system, applying the same argument with b < π/4. This uses the first supporting circle rotated through −2t as the blocker. Equality a = π/4 cannot occur when n = 4k+2.

Thus this whole complementary-gap family fails to produce a digon for every such order. The endpoint-grid screen also leaves other families at some orders, so excluding this family does not alone give the general count.

## Radial sectors forced by rotational copies

Suppose two noncentral supporting circles have centers c and d on different unoriented lines through the origin. A regular polygon diameter center has direction φ equal to an integer multiple of t = π/n. Rotate the circle centered at c through 2kt, for k = 1,…,n−1. The rotated circle has the same radius and the same distance from the origin. Its power on the original circle is therefore a linear function with zero set the line through the origin of angle φ+kt modulo π, because that line is the perpendicular bisector of the two centers. These rotations supply all n grid lines of spacing t except the line of c. The other support supplies all except the line of d. Together they supply every radial grid line.

If the two support intersections P,Q lie strictly on opposite sides of one of these lines, at least one rotated support gives opposite powers at P,Q. This rotated circle cannot be the other support, since that support has zero power at both points. The resulting circle must cut both arcs between P and Q, excluding a digon. Consequently, when P,Q are nonzero, a digon on such supports requires their directions to lie in a common closed radial sector of width t. Two directions failing this condition have a radial grid line strictly between them along the shorter angular interval, and hence on opposite sides. Opposite directions are also separated by any grid line other than their own.

## Exhaustive verification at n = 26

Run the grid verifier with argument `26` to check the 2,168 disjoint noncrossing pair records, excluding antipodal diameters. It certifies 1,180 negative intersection discriminants and 962 exclusions by marked vertices on opposite sides of a radical axis. The other 26 records each have a blocker with opposite powers at the two circle intersections. Of those, 24 come from the complementary-gap family and the other two are a reflected pair. The geometric restrictions on shared endpoints, crossing chords, and the unit circle cover the omitted supports. The 26 neighboring-side digons therefore exhaust the faces with two edges at this order.

The radial test has a division-free certificate. For the two supporting centers c,d, write K = |d|²−|c|², and let u be a unit direction of a radial grid line. With s = (d−c)·u, the point where that line meets the supports' radical axis is (K/s)u when s ≠ 0. The grid line strictly separates the intersection points if this point lies strictly inside the first support disk. Equivalently,

    r²s² > |Ku−sc|².

This test uses only signs of expressions in the original vertex coordinates and involves no intersection square roots. At n = 150 the four noncomplementary records left by the endpoint grid are (j,a,b) = (16,43,101), (16,65,123), (58,85,101), and (58,107,123), with supports (0,j) and (a,b). Rational interval evaluation verifies the inequality at grid angles 19t, 13t, 33t, and 83t respectively, with s bounded away from zero in each case.

## Exhaustive verification at n = 150

Run the grid verifier with argument `150`. It checks 534,872 disjoint noncrossing pair records, excluding antipodal diameters. It proves 286,005 discriminants negative and excludes 248,715 more records using the endpoint grids. Of the 152 remaining records, 148 are complementary-gap pairs and four are the noncomplementary records above. The verifier certifies opposite powers for a blocking circle in each record. The geometric exclusions and the 150 neighboring-side faces then give T(150,2) = 150.

## Exhaustive verification at n = 18

Run `python3 check_order151_grid.py 18` to check all 624 disjoint
noncrossing pair records, excluding antipodal diameters. Rational interval
checks rule out intersection for 338 records and exclude 270 more with
the angular grid. The 16 remaining records all have complementary gaps
and each has a certified interrupting circle.

## Status of the four-part statement

[A359009](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a359009.lean) asks for all four assertions at once. The sibling [A358782 statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a358782.lean) expresses the odd-order crossing condition, and its theorem still has a proof placeholder. The rational checks certify the listed finite orders. A uniform exclusion of disjoint-support digons for odd orders and orders congruent to two modulo four is still open, as is the odd-order crossing assertion.
