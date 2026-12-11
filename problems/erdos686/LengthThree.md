# Length three at ratios 4 and 25

## Complete reduction to Thue equations

There are no separated solutions at either ratio. Let A = gu and B = gv,
where g is their positive greatest common divisor. Define d = Nu³−v³.
The centered cubic identity gives Nu−v = g²d. Since B < NA for a
positive solution, d is positive. Both u and d are coprime because
u and v are coprime and d divides Nu−v. Also
```text
(N³−N)u³ = ((Nu)³−v³)−d.
```
The difference of cubes on the right is divisible by Nu−v, so
d divides (N³−N)u³. Coprimality gives d | N³−N. Lean checks this
[divisibility step](LengthThreeThue.lean).

For each positive divisor d, the [PARI/GP script](check_length_three_thue.gp)
enumerates all integral pairs (v,u) with v³−Nu³ = −d. It uses
`thueinit(x^3-N, 1)` for unconditional initialization. It checks each
reported pair directly, then reconstructs g from g² = (Nu−v)/d and
checks positivity, coprimality, the original equation and separation.
PARI/GP 2.17.3 returned nine pairs across the 12 equations at ratio 4,
and 30 pairs across the 60 equations at ratio 25. For centered A ≥ 2
the only positive reconstructed pair is (2,3) at ratio 4, which gives
overlapping blocks. [PARI/GP Thue documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html)

Run from this directory with `gp -q < check_length_three_thue.gp`.
The completeness of the Thue solver is used externally to Lean.

## Independent bounded search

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
