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
