# A328040 H1 circular-prime witnesses

The [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/143041) asks for a positive base count at indices 3 through 10,000. The tail above 10,000 is a separate obligation.

For the prime `p` at each index, the [witness table](screened-digits.txt) gives the trailing digit `d` for base `b = p - d`. After removing line breaks, the first character is for index 3 and successive characters cover every index through 10,000. Each character means its zero-based position in `ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/`.

The scan enumerated the first 10,000 primes with a sieve and selected the smallest `d` from 2 through 39 such that `d < b` and `d*b + 1` is prime. It decoded the written table, checked both digit orders, and independently confirmed the primality of each rotation by trial division through its integer square root. The largest rotation is 2,462,689.

For Lean, the witnesses give a base in the required interval and the two digits 1 and `d`. The finite proof still needs to connect the enumerated primes to `Nat.nth Nat.Prime`, establish the two rotations from `Nat.digits`, and replay the primality checks within the platform limits.

The checked [A252668 primality helper](../../proofs/oeis-a252668.R1.H1.R1.H4.lean) gives a route for both checks. For an integer above `B` and below `(B+1)^2`, primality is equivalent to coprimality with `B!`. Use `B = 323` for prime enumeration and `B = 1569` for rotations. For values at most `B`, direct primality checks suffice. The existing `primeStep_sound` argument connects checked adjacent primes to `Nat.nth`.

The largest gap between consecutive primes in the prefix is 72. The [half-gap table](screened-prime-half-gaps.txt) uses the same alphabet as the digit table. Start the prime list at 2 and 3, then double each encoded half-gap and add it to the last prime. The table reconstructs the first 10,000 primes. Independent factorial-GCD checks confirmed the entire reconstructed list and all 9,998 rotations. Among the 9,998 rotations, 9,059 are distinct and 6,246 distinct values lie outside the first 10,000 primes. Independent odd-divisor trial division at each rotation would test 2,202,155 divisors. These counts give a basis for benchmarking the factorial-GCD route in Lean.
