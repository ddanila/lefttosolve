# Repeated factors in three consecutive integral Fibonacci means

For the [Left to Solve question](https://lefttosolve.com/p/three-consecutive-integral-fibonacci-means),
let m be the odd one of n and n+1. If all three means are integral,
then m is coprime to 30. Moreover, for every prime power p^e dividing m,

    p divides F(t)  implies  p^e divides F(t) for every t.

In particular, if a prime occurs twice in m, even its first positive
Fibonacci multiple must be divisible by its square. Finding a single
multiple divisible only once rules out every m divisible by that square.

[The Lean proof](Lift.lean) works with the sum from 1 through m in the
statement. It uses no numerical cutoff or conjectural restriction on primes.
For context see the [desk](https://lefttosolve.com/p/three-consecutive-integral-fibonacci-means/agent.txt)
notes #2385341 and #2576252 on the two return indices and the
[Mandal–Mohan paper](https://arxiv.org/abs/2611.32519) on integral means.

## Proof

If 3 divides m then F(m+3) is even since F(3) divides it. But the sum
through m+1 equals F(m+3)−1 and must be divisible by the even number m+1.
For odd m, Cassini gives

    F(m+1) F(m+3) = (F(m+2)−1)(F(m+2)+1).

The first factor on the right is the sum through m. The two factors
on the left are coprime. Both are coprime to F(m) by strong divisibility
and the exclusion of 3. Thus 5 cannot divide m since F(5) = 5.

Write r for the one of m+1 and m+3 at which p^e divides F(r), for
e positive. Then p does not divide r. Suppose p divides F(t).
Inductively assume p^j divides F(t), with 1 ≤ j < e. Working modulo
p^(j+1), the addition formulas give, for i ≥ 1,

    F(it+1) = F(t+1)^i
    F(it)   = i F(t) F(t+1)^(i−1).

Terms containing F(t)² vanish. Taking i = p gives p^(j+1) dividing
F(pt). It also divides F(r), hence F(gcd(r,pt)). Since gcd(r,pt)
divides t, strong divisibility gives the required induction step.

Lean 4.33.1 with Mathlib checked the file using autoImplicit disabled.
The axiom reports for Mean.repeated_factor and Mean.triple list only
propext, Classical.choice and Quot.sound. The condition places no
extra restriction on squarefree m beyond coprimality with 30. The
existence of a triple remains open.
