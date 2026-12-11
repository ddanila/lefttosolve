# Length three at ratios 4 and 25

The search excludes separated solutions with centered smaller index
A at most 10^100 for both ratios. Here A = a−1 and B = b−1 for the
binomial indices a and b. The identity and separation become
```text
B³ − B = N(A³ − A),   A ≥ 2,   B ≥ A + 3.
```

Let α be the real cube root of N and r = B/A. Since the cubic
function x³−x is strictly increasing for x ≥ 1 and
(NA)³−NA > N(A³−A), we have B < NA. The cubic identity gives
```text
0 < α − r = (N − r) / (A²(α² + αr + r²)).
```
For N = 4, we have r³ > 4(1−1/A²) ≥ 3 and α > 3/2.
In particular r > 7/5, which makes the displayed error less than
1/A². For N = 25 and A ≥ 3, we have r³ > 25(1−1/A²) ≥ 200/9,
so r > 14/5. With α > 29/10 this also makes the error less than
1/A². The case N = 25 and A = 2 lies strictly between the cubic
values at B = 5 and B = 6.

Write B/A = p/q in lowest terms, with A = gq and B = gp. Since
q ≤ A, Fatou's continued-fraction theorem puts p/q among the
convergents and intermediate convergents of α. Substitution gives
```text
g² = (Nq − p) / (Nq³ − p³).
```
Consequently each candidate fraction needs just one exact check for
a positive integer square and the stated size and separation conditions.
[Fatou's theorem](https://etheses.dur.ac.uk/11193/1/Final_minimal_plus_epsilon_amended.pdf?DDD21+=#page=20)

The [scanner](check_length_three.py) brackets α by rational endpoints
using integer cube comparisons. It accepts a continued-fraction digit
only when both endpoints agree and increases precision if necessary.
At the first convergent whose denominator exceeds the cutoff it
includes all intermediate convergents still within the cutoff.
The default run checked 2,207 fractions for N = 4 and 2,125 for N = 25.
A direct monotone search through A = 2,000 independently agreed.
The check uses exact Python arithmetic and the completeness argument
above has not been formalized in Lean. The search gives no upper bound
on A for an unrestricted solution.
