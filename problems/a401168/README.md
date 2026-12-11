# A401168 continued-fraction check

The merged R2 reduction isolates a possible failure at an
odd square S = (2n+1)². It requires a convergent p/q below
α = log(2+√3)/2 with q dividing S and α−p/q strictly less
than 1/(4S²). The merged H1 proof checks indices below 390.

[check_convergents.py](check_convergents.py) excludes this
strip at every index from 0 through 19,999 using exact integer
arithmetic. The logarithm equals atanh(1/√3). The script encloses
it by rounding the positive series outward on a dyadic grid
and bounding the omitted terms by a geometric series. It
runs the continued-fraction algorithm on both rational
endpoints, accepting each digit only when both floors agree.

For each convergent below α, an even denominator cannot divide
S. If the denominator q is odd and L is the lower endpoint,
then α−p/q ≥ L−p/q > 0. For an odd square S=qk to fall in
the strip, k must be odd and satisfy
4q²(L−p/q)k² < 1. This gives a finite exact cutoff, and
integer square roots check all remaining k. The largest cutoff
observed was 45. There were 6,681 below-α convergents with
odd denominators in the checked prefix.

~~~sh
python3 problems/a401168/check_convergents.py
~~~

This is an external exact audit. The checker proof still
needs to address unbounded convergent indices.
