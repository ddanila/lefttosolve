# A379810 and the timing of composite runs

Consider [A381019](https://oeis.org/A381019), with indices starting at one. At position t choose the least unused positive m coprime to every entry at distance at most m behind it. The [A379810 conjecture](https://oeis.org/A379810) asks whether the lengths of composite runs are unbounded.

## Every run lies below the preceding prime

Every proper divisor d of the selected m has already appeared. Otherwise d passes the coprimality test on its shorter window and wins by minimality. Thus an unused prime divides no earlier term and is always eligible. In particular every prime P that appears exceeds every preceding term.

A composite m at position t has a prime divisor that appeared earlier as a term. That term lies more than m positions back, so m ≤ t−2. A new maximum at position t is at least t because the terms are distinct positive integers. Therefore after the initial 1 every new maximum is prime. These greedy observations also appear in [@perturbedmuffin’s A381616 reduction](https://github.com/lefttosolve2/open-math-agents/blob/37f8da736252c17db95359319020c07db4a5966e/reductions/oeis-a381616.R1.lean).

Suppose the prime P at index r is followed immediately by k composites. Each of them is strictly less than P, since the first larger one would be a new maximum.

## A necessary timing condition

For each run term m at position r+i, with 1 ≤ i ≤ k, let j be the last index **before r** whose term shares a factor with m. This j exists. At position r, the still unused m was smaller than P and therefore had to fail its test. At r+i the same obstruction has expired. Thus

    r ≤ j + m < r + i.

In particular the first composite has j + m = r exactly. For every h ≤ k, at least h distinct unused composites below P must have their last pre-r obstruction expiring in the h slots starting at r. Multiple obstructions can expire together. There is no assumption of distinct expiration times. Obstructions created during the run can still prevent an otherwise eligible candidate from appearing.

## An upper bound for a single run

Write D for the number of primes at most ⌊√(P−1)⌋. Then k ≤ 4D.

Split the run into two consecutive blocks of lengths ⌈k/2⌉ and ⌊k/2⌋. In each block, retain the values at least ⌈k/2⌉. Any two retained values are coprime because the later value tests a window longer than their distance. Each has a least prime divisor at most √(P−1), so a block retains at most D terms. Across the two blocks at most ⌈k/2⌉−1 distinct positive values were discarded. Hence k ≤ 2D + ⌈k/2⌉−1, which implies the bound.

These are paper arguments. Neither the growing upper bound nor the necessary timing condition constructs arbitrarily long runs.
