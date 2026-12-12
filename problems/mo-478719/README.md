# MO 478719

The [countable proof](../../proofs/mo-478719.R2.H2.lean) gives the sharp value
$n/(n+1)$ for every observation count $n$. The uncountable formula has a
set-theoretic obstruction at four observations on a domain of cardinality
$\aleph_4$.

[DiagonalFreeSets.lean](DiagonalFreeSets.lean) proves that the exact
`IsLUB (guarantees X n) 0` conclusion, for $n>0$, is equivalent to the
existence of arbitrarily large finite free sets for every finite-valued
map on $n$-element subsets of $X$. It uses
`zero_upper_iff_large_free` from the landed reduction
`mo-478719.R1.H3.R2` at blob `33b97aa64c4ab01f3d85356702dd68c53edc4050`
and verifies attainment of zero for the formal statement.

At $n=4$, the two model results apply to the same prediction problem.

- Under GCH the free-set theorem attributed to Erdős, Hajnal, Máté and Rado
  gives a free set of size $\aleph_1$ for each finite-valued map on the
  four-element subsets of $\aleph_4$. Restricting to finite subsets gives
  the required arbitrarily large free sets and hence the value zero.
  [Mohsenipour and Shelah, introduction](https://shelah.logic.at/files/94949/1072.pdf).
- Starting from GCH, Komjáth and Shelah obtain a cardinal-preserving
  forcing extension with a finite-valued map on the four-element subsets
  of $\aleph_4$ that has no free set of a certain fixed finite size.
  Use $\tau=\aleph_0$ and their successor index $4$ in Theorem 1.
  Extend the map by the empty set on other input sizes. The landed
  equivalence gives a strictly positive guarantee in that extension.
  [Komjáth and Shelah, Theorem 1](https://shelah.logic.at/files/199136/645.pdf).

Thus the diagonal assertion at $(k,n)=(4,4)$ is independent of ZFC
relative to consistency. This also rules out a ZFC proof of the full
formula or of the even diagonal leaf `mo-478719.R1.H3.R2.H1`. The two
model results concern this diagonal and leave the other cases of the
full formula to be analyzed separately. The Lean file checks the
equivalence used to transfer the model results. The cited set-theory
results are external inputs.
