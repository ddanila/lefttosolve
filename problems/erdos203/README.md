# Erdős 203 covering density

The merged H1 leaf seeks a cover of the exponent grid by one
residue rectangle per distinct prime p outside {2,3}. If the
periods in the two coordinates are a and b, the rectangle has
density 1/(ab) in a common period box. Also, a and b are
multiples of the orders of 2 and 3 modulo p. To see the first
divisibility, apply the certificate at the representative and
one full period after it, then cancel the representative power.
The other coordinate works the same way.

[RectangleCount.lean](RectangleCount.lean) checks the finite
area inequality and the multiplicative-order argument. Dividing
the area inequality by the common box area shows that the sum
of 1/(ord_p(2)·ord_p(3)) over the primes used must be at least one.

[check_prime_budget.py](check_prime_budget.py) computes the
orders by stripping prime divisors from p−1 and rounds each
reciprocal upward to a multiple of 10⁻¹⁵. The total for the
664,577 eligible primes up to 10,000,000 is at most
0.238237408844500. Thus these primes can cover less than a
quarter of the grid, regardless of the residue choices.
Any H1 certificate needs the larger primes to contribute
at least 0.761762591155500 in combined reciprocal order area.

~~~sh
python3 problems/erdos203/check_prime_budget.py --limit 10000000
~~~

There is no bound here on the remaining prime contribution.
