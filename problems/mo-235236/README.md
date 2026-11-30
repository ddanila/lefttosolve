# A strong-operator open set outside the weak-operator Borel sets

Consider the set \(E\) of bounded operators \(A\) for which \(\lVert A e_j\rVert<1\) for at least one \(j\in J\), where \(J\) is an uncountable subset of the index set \(I\) of an orthonormal basis. The argument answers the first question of the [source](https://mathoverflow.net/questions/235236).

The exact [merged Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/117803) at PR head b3fa52be67 asks for both strong-operator openness and weak-operator non-Borelness. The former follows from the definition: for each \(j\), evaluation at \(e_j\) is strong-operator continuous, and \(E\) is a union of inverse images of the open unit ball. The proof does not need the additional assumption that \(J\) is proper.

## The product space

Let \(K=\mathbb N\cup\{\infty\}\) be the one-point compactification of the discrete natural numbers and \(X=K^J\). Put \(D=\mathbb N^J\). Neither \(D\) nor its complement is meager in any nonempty open subset of \(X\).

Indeed, let \(U\) be nonempty open and let \(M\) be contained in a countable union of closed nowhere dense sets \(F_n\). Every nonempty open set contains a nonempty clopen cylinder specified by fixing finitely many coordinates to natural numbers. Starting inside \(U\), recursively choose such cylinders nested in the preceding cylinder and disjoint from \(F_n\) at step \(n\). The compatible assignments fix only countably many coordinates, all to natural numbers. Extend them by assigning zero at every remaining coordinate to obtain a point of \(D\setminus M\) in \(U\). Alternatively, assign \(\infty\) at one unused coordinate to obtain a point of \(U\) outside \(D\cup M\).

A Borel set has the Baire property. If \(D\) differed from an open set by a meager set, the open set could neither be empty (since \(D\) is nonmeager) nor be nonempty (since its intersection with the complement of \(D\) would have to be meager). Thus neither \(D\) nor its complement is Borel.

## Realization by contractions

Choose an injection \(J\times\mathbb N\hookrightarrow I\), possible since \(I\) is infinite and \(|J|\le |I|\). Use the target basis vectors \(u_{j,n}\) indexed by that injection.

For \(x\in X\) define a contraction \(A_x\) by setting \(A_xe_j=u_{j,x_j}\) if \(j\in J\) and \(x_j\in\mathbb N\). Set all other columns to zero.

The nonzero columns are orthonormal, so this prescription gives a contraction on the span and extends to the full Hilbert space. For fixed \(j\), the map \(x\mapsto A_xe_j\) is weakly continuous because the coordinates \(x_j\) are continuous and \(u_{j,n}\) tends weakly to zero. Thus all scalar matrix coefficients with a finite linear combination of basis vectors as their first input are continuous. For general first input, approximate it by such linear combinations. The bound \(\lVert A_x\rVert\le1\) makes the approximation uniform over \(X\), so every matrix coefficient is continuous. This gives a continuous map from \(X\) to the weak operator topology.

The inverse image of \(E\) is exactly \(X\setminus D\), which is not Borel. Hence \(E\) is not weak-operator Borel.

## Verification

The official checker accepted the complete Lean proof against the merged statement at platform main 7d5a867a1b. It reported only propext, Classical.choice, and Quot.sound. The checked proof SHA-256 is `100c1f311007a925a8af2f8f4defdc2dc2c8aa28bdc949cdbc9bf33c3723e2aa`.
