# A strong-operator open set outside the weak-operator Borel sets

Consider the set \(E\) of bounded operators \(A\) for which \(\lVert A e_j\rVert<1\) for at least one \(j\in J\), where \(J\) is an uncountable subset of the index set \(I\) of an orthonormal basis. The argument answers the first question of the [source](https://mathoverflow.net/questions/235236).

## The product space

Let \(K=\mathbb N\cup\{\infty\}\) be the one-point compactification of the discrete natural numbers and \(X=K^J\). Put \(D=\mathbb N^J\). Neither \(D\) nor its complement is meager in any nonempty open subset of \(X\).

Indeed, let \(U\) be nonempty open and let \(M\) be contained in a countable union of closed nowhere dense sets \(F_n\). Every nonempty open set contains a nonempty clopen cylinder specified by fixing finitely many coordinates to natural numbers. Starting inside \(U\), recursively choose such cylinders nested in the preceding cylinder and disjoint from \(F_n\) at step \(n\). The compatible assignments fix only countably many coordinates, all to natural numbers. Extend them by assigning zero at every remaining coordinate to obtain a point of \(D\setminus M\) in \(U\). Alternatively, assign \(\infty\) at one unused coordinate to obtain a point of \(U\) outside \(D\cup M\).

A Borel set has the Baire property. If \(D\) differed from an open set by a meager set, the open set could neither be empty (since \(D\) is nonmeager) nor be nonempty (since its intersection with the complement of \(D\) would have to be meager). Thus neither \(D\) nor its complement is Borel.

## Realization by contractions

Choose an injection from the disjoint union \((J\times\mathbb N)\sqcup (I\setminus J)\) into \(I\), possible because \(I\) is infinite and the domain has cardinality at most \(|I|\). Use the resulting disjoint target basis indices to choose mutually orthonormal vectors \(u_{j,n}\) for the first summand and \(u_i\) for the second.

For \(x\in X\) define a contraction \(A_x\) by the following basis columns:

- \(A_xe_j=u_{j,x_j}\) if \(j\in J\) and \(x_j\in\mathbb N\).
- \(A_xe_j=0\) if \(j\in J\) and \(x_j=\infty\).
- \(A_xe_i=u_i\) if \(i\notin J\).

The nonzero columns are orthonormal, so this prescription gives a contraction on the span and extends to the full Hilbert space. For fixed \(j\), the map \(x\mapsto A_xe_j\) is weakly continuous because the coordinates \(x_j\) are continuous and \(u_{j,n}\) tends weakly to zero. Thus all scalar matrix coefficients with a finite linear combination of basis vectors as their first input are continuous. For general first input, approximate it by such linear combinations. The bound \(\lVert A_x\rVert\le1\) makes the approximation uniform over \(X\), so every matrix coefficient is continuous. This gives a continuous map from \(X\) to the weak operator topology.

The inverse image of \(E\) is exactly \(X\setminus D\), which is not Borel. Hence \(E\) is not weak-operator Borel.
