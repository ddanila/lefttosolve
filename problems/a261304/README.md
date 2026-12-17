# A261304 and the number of jumps between zeros

[OEIS A261304](https://oeis.org/A261304) asks whether every zero z
gives a prime 4z+3. [Jumps.lean](Jumps.lean) proves a necessary condition
for a composite result using the recurrence and divisor lemmas in
[upstream R1](https://github.com/lefttosolve2/open-math-agents/blob/a5403b512b2c2726da506a26664336200d3619ac/reductions/oeis-a261304.R1.lean).

Take consecutive zeros s and z. Count the indices n strictly between
them where gcd(a(n),4n+3) exceeds one, and call this count J.
Put B = ⌊√(20s+19)⌋+1. If 4z+3 is composite, then

    4z + 3 + 5B + 4 ≤ (10B + 8) 2^J.

Since z > s, this requires at least (log₂ s)/2 − O(1) jumps.

## Proof

Write D = 4a(n)+4n+3, q for its least prime factor and F = 4n+3−a(n).
The candidate D starts at 20s+19 and never increases within the block.
If D becomes prime, all subsequent positive steps have gcd one because
the gcd divides D and is smaller than D. Thus a composite exit means
q ≤ B throughout. Track the quantity

    F + 5(a(n) mod q) + 5B + 4.

It starts at most 10B+8. At a unit step D stays fixed. The residue
cannot be zero as otherwise q would divide the gcd. It drops by one
and F rises by five, so the quantity is conserved. At a jump the gcd
divides the positive F, so F rises by at most F+4. The new residue is
less than B, allowing at most a doubling. At the final zero the residue
vanishes, giving the inequality.

## Checks and limitation

With Lean 4.33.1 and the upstream statement and R1 compiled on LEAN_PATH,
run `scripts/capped.sh lean -j2 -DautoImplicit=false problems/a261304/Jumps.lean`.
The axiom audit for `A261304.necessary` reports only propext, Classical.choice
and Quot.sound.

Run `scripts/capped.sh python3 problems/a261304/check.py` with GNU factor.
The program skips runs of unit steps by taking the smallest residue of
a(n) modulo a prime dividing D. Each row gives the block index, s, z, J
and the minimum J required for a composite exit. Of 29 blocks starting
at s = 2, the inequality excludes composite exits in 21. For example,
the block from 7846 to 38020 has 19 jumps against a threshold of 6,
yet 152083 is prime. A universal upper bound on J below that threshold
therefore cannot finish the proof.
