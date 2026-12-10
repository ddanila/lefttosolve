# Erdős 1052 finite prime-support check

The exact prime powers (X_i) of an even unitary perfect number have
distinct prime bases, include a power of 2 and satisfy
(prod_i (1+1/X_i)=2). Conversely, these conditions give an even unitary
perfect number (prod_i X_i).

Run `scripts/capped.sh python3 problems/erdos1052/check_prime_count.py 7`
from the repository root. The bound includes the prime 2. Sorting the
exact prime powers gives a unique search order. If the running product is
(A<2), there are at most (k) slots left, and the next power is (X),
the full product is at most (A(1+1/X)^k). As soon as this upper bound
falls below 2 the search at that level terminates. It decreases with
(X) and tends to (A<2). When one slot remains, the only possible
power is (A/(2-A)). All tests use exact rational arithmetic.

The complete search at seven factors returns (6,60,90,87360). Only 90
has a repeated odd prime. In the two-prime residual branch with at most
three outside contributors, there are at most six odd primes: the two
residual primes, up to three outside contributors, and possibly an
unrepeated outside 3. Consequently that branch cannot give a new solution. The
case with more outside contributors still needs a bound. The enumerator
has not been formalized in Lean.
