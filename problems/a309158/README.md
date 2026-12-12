# A309158 and prime differences

The [reduction](../../reductions/oeis-a309158.R1.lean) for
[OEIS A309158](https://oeis.org/A309158) separates three open questions.
Write $p$ for the starting prime, $q$ for its successor and $m$ for any
admissible cutoff. Every even distance from $2$ through $p-1$ must occur
between two primes in $[p,m]$.

## Unconditional bounds

For $p\ge 7$ we have $m\ge p+q-5$. If $p\equiv 1\pmod 3$, the
distance $p-5$ cannot start at $p$ because $2p-5$ is divisible by 3.
For $p\equiv 2\pmod 3$ the distance $p-1$ has the same obstruction.
The witness must start at or beyond $q$. The constant 5 is sharp at $p=7$.

For any $B$ there are arbitrarily large prime starts at which every
admissible cutoff exceeds $2p+B$. Take a sufficiently large prime
$p\equiv 1\pmod{(B+6)!}$ using Mathlib's theorem on primes congruent to
one. Each $p+i$ with $1\le i\le B+5$ has the proper divisor $i+1$.
This also rules out a uniform additive bound without assuming that
cutoffs always exist.

## What remains

1. **H1** asks for all required distances by $3p$. Taking the first
   endpoint with full coverage gives a prime since a composite endpoint
   could be removed. Even the distance 2 for arbitrarily large starts
   would imply infinitely many twin primes.
2. **H2** asks for finiteness of the remaining equality candidates. For
   $p\ge11$, equality at $2p-1$ forces $p,p+4,p+6,2p-3,2p-1$ all prime
   and $p\equiv37$ or $97\pmod{210}$. The top five distances already
   follow from these primes. For $p-1,p-3,p-5,p-7,p-9$ respectively,
   use starts $p,p,p+4,p+4,p+6$. Coverage through $p-11$ is still needed.
3. **H3** asks for infinitely many steps with a bound at which an old
   distance is missing but every new distance and every distance that
   could use the old starting prime already occurs in the new interval.
   The remaining witnesses survive the change of start. The least cutoffs
   therefore agree.

## Numerical check

Run `scripts/capped.sh python3 problems/a309158/examples.py`. For indices
2 through 1000 the equality starts are 3, 7, 37 and 97. The quintet alone
also permits 1297 and 2137, where coverage fails at the equality bound.
Of 625 plateaus, 538 satisfy the sufficient condition in H3. This scan
is independent of the Lean proof.
