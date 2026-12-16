# Erdős 273 and prime factors of a common period

A covering by distinct moduli p−1 for primes p ≥ 5 induces two
disjoint collections of half-moduli d = (p−1)/2. Restrict to even
and odd inputs separately, then divide out the parity. Each collection
must cover all integers, using one residue class per modulus.

## A bound independent of the exponents

Let S be the set of primes dividing the least common multiple of the
half-moduli on both sides. The [support checker](check_support_bound.py)
shows that **S has at least five elements**. It does not bound the
exponents or assume any upper bound on the primes.

For a prefix P of the sorted primes in S, suppose the remaining at most
r primes are all at least t. The sum of 1/d over all positive integers d
supported on S, including 1, is at most

    (∏ over p in P of p/(p−1)) · (t/(t−1))^r.

This follows by summing geometric series independently. Subtract the
reciprocals of the P-supported integers through one million that are
either 1 or have composite 2d+1. Each such integer occurs in the full
series but cannot serve as a modulus. All omitted invalid integers
remain credited, so the resulting bound is conservative.

## Accounting for overlaps

Use the first 120 admissible P-supported moduli up to the cutoff, or
all if fewer exist. Unused ones may be assigned arbitrary residues
and sides since adding classes preserves coverage. Enumerate the side
assignments of the first twelve, fixing the last by symmetry.

A class modulo d meets any earlier class modulo a coprime to d in
density 1/(ad). For two such predecessors a,b the joint intersection
of all three has density at most 1/lcm(a,b,d). Subtracting this upper
bound from the two pair densities gives a lower bound on duplicate
coverage at insertion. Take the strongest single or pair bound
available from earlier assigned classes on that side. This is the
same [ordered overlap test](check_period_bound.py) as for finite periods.

For each pair of nonnegative integer weights adding to 32, credit
each optional class to its better side and all remaining mass to
the larger weight. Two covers require weighted density at least 32
for every choice. The common denominator used for the integer
arithmetic is a multiple of all listed moduli and the denominator
of the mass bound. It need not be the period of a hypothetical cover.

## Exhaustiveness

Test the prefix alone first. Then try each next prime t in increasing
order. Once the upper bound excludes a whole tail, all later primes
are excluded by the same calculation. Otherwise recurse with t
appended. The recursion stops after five distinct primes. Output
lists necessary candidates only.

Run from the repository root with
`scripts/capped.sh python3 problems/erdos273/check_support_bound.py`.

The run visited 83 prefixes. Exactly ten five-element sets survive,
each of the form {2,3,5,7,p} with p prime and 11 ≤ p ≤ 43.
The test gives no construction for those ten cases and no exclusion
for larger supports. This is an exact Python calculation, without
a Lean certificate.
