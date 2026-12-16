# A329576 — a valid permutation

[The target](https://oeis.org/A329576) asks whether the lexicographically
least valid sequence is a permutation. Here is a paper proof that valid
permutations exist, adapting @wzwzwz9394's [five-term construction,
note #2410979](https://lefttosolve.com/p/oeis-a329563) to six terms.
It also gives existence of a least valid sequence. These conclusions
do not identify the two sequences.

## Pattern

Index from zero. Use distinct positive integers, odd at even positions
and even at odd positions. For positions i < j at distance at most five,
require a prime sum precisely when

* j−i = 1, or
* j−i = 3 and i is not divisible by three.

The five adjacent edges and two of the three distance-three edges
give seven prime pairs in every six consecutive positions. Even distances
give even sums greater than two automatically.

## Inserting any unused positive value

Extend a prefix of length divisible by 18 following this pattern by
18 positions numbered locally 0 through 17. Put the desired unused
integer at h = 8 if odd, h = 9 if even. Treat old positions as negative
indices. The only required prime edges crossing the cut are
(−1,0), (−2,1), (−1,2), omitted for the empty prefix. Edges reaching
h stay inside the block. Each free position therefore has at most one
fixed prime neighbor. Every new edge of distance at most five has at
least one free endpoint.

The prime sums are affine forms in 17 variables with distinct nonempty
supports of size one or two. Their Green–Tao complexity is at most one.
For a two-variable target, group the other forms by those missing its
first variable and the rest, which miss its second variable. Neither
span contains the target. For a singleton target, group forms missing
its variable together and put all others in a second class. Each form
in the second class has a different second variable absent from all
other members of that class, so no combination can isolate the singleton.

For every prime modulus the prime forms can be kept nonzero.

* At two impose the prescribed parity.
* At three assign all free even **indices** the same residue avoiding
  the negatives of the values at −1 and h, ignoring absent positions.
  Then each free odd index sees at most two forbidden residues, one
  from the common residue and one from a possible fixed neighbor.
* For primes at least five assign free positions successively. At most
  four prime neighbors impose exclusions at any position.

For each required composite odd-distance edge choose a separate prime
larger than 31 and every fixed value. Impose zero for that edge sum
and nonzero for every prime form modulo this prime. On the resulting
affine hyperplane no prime form vanishes identically. Different
supports give nonproportional linear parts, and coincident singleton
supports have distinct fixed constants modulo this prime. At most 30
proper hyperplanes cannot cover this space. Thus all these congruences
and parity can be imposed simultaneously by the Chinese remainder theorem.

Write each free value as its chosen residue plus the common modulus
times a fresh variable. The prime forms retain their complexity and
are locally admissible, since at other primes this change is invertible.
Apply [Green and Tao, Linear equations in primes, Corollary 1.7](https://arxiv.org/pdf/math/0606088)
on a product of disjoint positive intervals [2iN,(2i+1)N] for variables
numbered i = 1 through 17. The positive local factors and full-volume
box give prime values simultaneously for sufficiently large N. All new
free values are distinct and larger than every fixed value and auxiliary
prime, so the imposed composite sums have proper divisors. This proves
the extension.

Iterate with the least missing positive integer. The least missing
value strictly increases after each block, giving a valid permutation.
Separately, starting from the empty prefix choose the smallest next
value admitting an infinite valid continuation. Each finite prefix
extends, so every pair and window in the limit satisfies validity.
The first differing position proves lexicographic minimality.

## Remaining obligation

The second construction could omit an integer. The first construction
inserts it after several arbitrarily large auxiliary choices. It gives
no way to keep the smaller choices made by the second construction.
Even requiring the fixed pattern at the outset would exclude the
published prefix, since 1+4 is prime at indices 0 and 3 where the pattern requires a composite.

Run `scripts/capped.sh python3 problems/a329576/check.py` from the
repository root to check the window counts, prime supports and all
27 residue triples modulo three for each insertion position. This
finite check does not formalize the prime theorem or the infinite argument.
