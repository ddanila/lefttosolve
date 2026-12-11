# Erdős 891 exceptional windows

Fix a prime P and let M be the product of the k primes up to P.
A window of length M contains one multiple of M. If the window
has no number with more than k distinct prime factors, that
multiple has exactly the first k primes as its support.

[WindowBound.lean](WindowBound.lean) checks that the number of
failing positive starts below X is at most
M · 2^k · floor(sqrt(X+M)). Each failure is the difference
between a smooth number at most X+M and an offset below M.
Mathlib bounds the number of those smooth numbers, and each
one gives at most M possible starts. Instantiate the Lean
cutoff K at P+1 to match the merged H2 leaf.

For fixed P this proves the required window property for a
density-one set of starts. The full leaf asks for every
sufficiently large start, so the exceptional starts remain
to be addressed.
