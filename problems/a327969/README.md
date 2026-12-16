# A327969 and paths to zero

[OEIS A327969](https://oeis.org/A327969) asks whether some positive
integer cannot reach zero by any combination of the arithmetic derivative
$D$ and primorial-base exponential $E$. The [Lean reduction](../../reductions/oeis-a327969.R1.lean)
uses the proposed seed 128. The parity idea and the two ways of entering
a prime come from @perturbedmuffin's desk note 817850.

## A sharp lower bound

Every positive multiple of four requires at least five moves if it reaches
zero. The path $4,9,6,5,1,0$ attains this bound.

* The derivative preserves divisibility by four. In the summand at 2,
  either the cofactor is divisible by four or the exponent is exactly two
  and the cofactor is even.
* For $4\mid n$, the units digit in primorial base vanishes. The remaining
  radices are odd, so the remaining digit sum has the parity of $n/2$.
  Thus $E(n)$ is odd with even total prime multiplicity. Its derivative
  is even since each prime cofactor is odd. It cannot equal two since a
  prime cofactor of this composite odd number is at least three.
* Applying $E$ again also gives an even number greater than two. No prime
  occurs in the first two steps. The first prime still needs two more
  moves to reach zero.

## What remains for 128

The theorem `criterion` proves that nonreachability from 128 is equivalent
to the conjunction of two open statements.

1. No reachable number congruent to two modulo four is a nonempty
   primorial. These are the only inputs at which $E$ could first hit a
   prime. Conversely, $E$ maps each primorial to the next prime.
2. Start at any reachable number congruent to two modulo four. Test that
   number and each subsequent odd output until the next even output.
   At every squarefree composite $x$ tested, the sum of $x/p$ over its
   prime factors must be composite. This sum is $D(x)$. If $p^2$ divides
   $x$, then $p$ divides $D(x)$ and the summand at $p$ is at least $2p$,
   ruling out a prime automatically.

The first odd output after a multiple of four cannot lead straight to a
prime, and both its successors are even. This is why the second test
only needs runs beginning at two modulo four. Within an odd run only
$D$ can give another odd output. The tests still quantify over unbounded
paths. They do not establish nonreachability for 128.

## Predecessors of primorials

The [merged follow-up](https://github.com/lefttosolve2/open-math-agents/pull/292811)
asks in H3 whether D(y) can be a nonempty primorial for a reachable y.
[Inverse.lean](Inverse.lean) gives restrictions for all y, independent
of reachability. Write P for the product of the first k primes, r for
the next prime and m = gcd(y,P). If D(y) = P, then

- y is odd and y = m²z with z squarefree and coprime to P.
- Every prime of z is at least r. The number of such primes is even.
- Either y = m² or m²(2r+1) ≤ P.

Indeed a prime p dividing y survives in D(y) exactly when p² divides
y. If its exponent is one, only the summand at p is nonzero modulo p.
A cube factor would force p² to divide the derivative. This proves
the square decomposition. An even y would have 4 dividing y and
hence 4 dividing its derivative. For odd y, each cofactor is odd,
so the derivative has the parity of the total prime multiplicity.
Removing m² preserves that parity. When z > 1, two distinct primes
p and q of z contribute at least m²q and m²p respectively.

In particular no input differentiates to 2, and only 9 differentiates
to 6. The earlier sharpness example gives D(9) = 6. These exclusions
leave larger primorials and the question of reaching 9 from 128 open.

Lean 4.33.1 checked `inverse`, `gap` and `first_two` against R1
blob `1cab1b377fb3` with propext, Classical.choice and Quot.sound.
