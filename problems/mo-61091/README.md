# MO 61091

The [exact statement](https://mathoverflow.net/questions/61091/some-questions-on-unitarisability-of-discrete-groups)
asks whether a function of finite $T_1$ norm and infinite square sum implies
the existence of an infinite set whose indicator has finite $T_1$ norm.
The locally finite case was submitted as [receipt #84639](https://lefttosolve.com/r/84639).

[Threshold.lean](Threshold.lean) handles every witness with an infinite
positive level set $S=\{x : |f(x)| \geq \delta\}$, where $\delta > 0$.
For a finite-cost decomposition
$f(s^{-1}t)=a(s,t)+b(s,t)$, multiply both terms by
$1/f(s^{-1}t)$ on that level set and by zero elsewhere. The resulting
sum is the indicator of $S$. The multiplier has absolute value at
most $1/\delta$, so both row and column costs remain finite.

The checked bridge to the exact root statement leaves the case in
which all positive level sets are finite, even though the square sum is
infinite. In that case the extraction needs a different argument because
each fixed threshold gives a finite set.

Lean checked the bridge against statement blob
`5380ed1e2368da1e5cb37dc6286a2eede98bf154` with only the standard axioms.

[Foelner.lean](Foelner.lean) rules out a witness on groups with the finite
right Følner covering property. For a finite set of labels $A$, choose a
nonempty finite set $S$ whose right translates $Sx$, for $x\in A$,
fit in a finite set $T$ of size at most $(1+\delta)|S|$.
Sum the pointwise triangle inequality over the rectangle $S\times T$.
If $R$ and $C$ are the row and column costs of the decomposition,
this bounds the sum of $|f|$ on $A$ by $R+(1+\delta)C$. Letting
$\delta$ decrease to zero and taking the supremum over finite $A$
bounds the full $\ell^1$ sum by the $T_1$ norm. Finite $T_1$ norm
then forces a finite square sum on these groups.
