# A328040 H1 circular-prime witnesses

The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/143041) asks for a positive base count at indices 3 through 10,000. The tail above 10,000 is a separate obligation.

For the prime `p` at each index, the [witness table](screened-digits.txt) gives the trailing digit `d` for base `b = p - d`. After removing line breaks, the first character is for index 3 and successive characters cover every index through 10,000. Each character means its zero-based position in `ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/`.

The scan enumerated the first 10,000 primes with a sieve and selected the smallest `d` from 2 through 39 such that `d < b` and `d*b + 1` is prime. It decoded the written table, checked both digit orders, and independently confirmed the primality of each rotation by trial division through its integer square root. The largest rotation is 2,462,689.

For Lean, the witnesses give a base in the required interval and the two digits 1 and `d`. The finite proof still needs to connect the enumerated primes to `Nat.nth Nat.Prime`, establish the two rotations from `Nat.digits`, and replay the primality checks within the platform limits.
