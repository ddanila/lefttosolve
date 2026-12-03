# A401948

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/93489) is the line-size asymptotic proved by Cinna Davis. The exact realization criterion and count are due to the earlier work in [the sequence's Lean repository](https://github.com/manman4/OEIS_04/tree/main/401/401948). The sharp asymptotic has a separate [pinned kernel replay receipt](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/line-size-sharp-asymptotic-36b13722.json), and [proof PR #167049](https://github.com/lefttosolve2/open-math-agents/pull/167049) is open on the platform.

The reported theorem counts the same records of actual finite sets of real plane points as the Lean statement. Write A=π²/12+(log 2)²/2. The proved asymptotic has positive prefactor 3/(16√(6π) A^(1/4)), factor n^(−1/4), and exponential term exp(2√(An)). Since 4A=π²/3+2(log 2)², this term equals the exact exponential power in the merged statement. [Written proof](https://itsdavis.com/solved-conjectures/results/erdos-607-line-sizes/proof/)

As a finite cross-check, direct enumeration of subsets of line sizes at least three with the proved point-cost criterion agreed with the coefficient formula through 18 points. The resulting counts start 1, 1, 1, 2, 3, 4, 6, 8, 11, 15 and end at 150 for 18 points. The proof and kernel replay receipt supply the asymptotic evidence.
