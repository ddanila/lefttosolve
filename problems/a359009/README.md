# The neighboring-side digon candidate

Write V_j = exp(ijθ) for the vertices of the unit regular n-gon, with θ = 2π/n. Consider the circles on the diameters V_0 V_1 and V_0 V_{n−1}. They intersect at V_0 = 1 and W = cos θ. Indeed, the circles are reflections through the real axis and their shared points lie on that axis, where both circle equations reduce to (x−1)(x−cos θ) = 0.

For odd n > 2, the shorter arc from V_0 to W on the first circle is interrupted at its midpoint by the circle with diameter V_1 V_{(n+1)/2}. To see this, the center of the first circle is c = (V_0+V_1)/2 and its radius is sin(θ/2). Measured around c, the arguments of V_0 and W are −π/2+θ/2 and −π/2−θ/2. Their shorter arc therefore has midpoint Q = c−i sin(θ/2).

The common chord of the first circle and the circle with diameter V_1 V_{(n+1)/2} lies on the line through V_1 perpendicular to V_0−V_{(n+1)/2}. Its angle modulo π is π/2+θ/4, because V_{(n+1)/2} = exp(i(π+θ/2)). On the first circle, the arguments of V_1 and Q about c are π/2+θ/2 and −π/2. The line through them consequently has angle π/2+θ/4 modulo π. Thus Q belongs to both circles and the indicated shorter arc cannot be an edge of a digon. Reflection supplies the corresponding interruption on the other circle.

A floating-point screen checked consecutive intersection endpoints on each supporting circle for n = 3 through 40. It found no shared consecutive endpoint pairs for odd n. For n congruent to two modulo four, it found exactly n candidates, all supported by the two neighboring-side circles at a vertex. For multiples of four, there were additional candidates with disjoint diameter endpoints. A shared consecutive pair is a necessary condition for a digon. The screen does not certify the intersections or check all face incidences.

[OEIS conjecture](https://oeis.org/A359009)
