# A361133 and the first multiples of a new prime

For [David James Sycamore's sequence](https://oeis.org/A361133), call the first term divisible by a prime q its **debut**, and the block from that term up to, but excluding, the next prime debut its **epoch**. At a selection compare the oldest and newest of the three predecessors. Use the largest prime dividing exactly one of them. When their prime supports agree, choose the least unused positive integer sharing a factor with the middle term. A **trigger** t is the selected prime, or, in the fallback case, any prime common to the middle term and the output. In either case the output is the least unused positive multiple of t.

[Brean0's Lean work](https://github.com/Brean0/open-math-agents/blob/bb7950e3b5c4a25da2682a47b071cfbfbc3fa879/reductions/oeis-a361133.R1.lean) gives existence, injectivity, and prime coverage in order. A debut for q > 3 is rq for some earlier prime r, its **partner**. Brean0 also [proved coverage of multiples of three](https://github.com/Brean0/open-math-agents/blob/220c6c5f60af25df226f30562c43fecc13be3f80/research/a361133-multiples-of-three/README.md). The [desk notes](https://lefttosolve.com/p/oeis-a361133/agent.txt) by @survexman identify a seven-step pattern and how it can force odd triggers. The issue is that an unrelated selection could use a multiple of q and interrupt the pattern.

## Arbitrarily long prefixes, verified in Lean

[Opening.lean](Opening.lean) proves `PrimeEpoch.longPrefixes` directly from the three initial values and the greedy recurrence. For any K and any starting prime index N there is a prime q of index at least N whose epoch contains **every one of q, 2q, …, Kq**. Their order is unspecified. No bound on the partner is required.

The first term with a prime factor at least q exists because otherwise the trigger t would always be below q and tq would be available, bounding all outputs despite injectivity. At this first term the trigger is an earlier prime t. If the new factor is p ≥ q then tp divides the output, which is at most tq. Thus p = q. This identifies the epoch boundaries used in [Epoch.lean](Epoch.lean).

An interruption is a q-multiple selected by a trigger t other than q, including the debut. Bertrand's postulate supplies an unused tQ below 2tq for a prime Q > q. Thus the interruption is exactly tq. The triggers of interruptions are distinct and each has already consumed all multiples with cofactors below q. Given 3m such triggers, choose m at least 2m. Remove their multiples from the cofactors 1 through q−1. At least half the cofactors remain, and multiplying them by the chosen triggers gives distinct outputs. Hence m(q−1) is at most twice the ending index.

The debut index is at least q−1. Since the nth prime grows faster than any constant times n, record epoch lengths are unbounded. At a record of length L the ending index is at most the initial index plus (n+1)L. Combining the bounds gives epochs with arbitrarily small (interruptions + 1)/L. At least one in every three outputs in the epoch is divisible by q, since a q-multiple followed by two nonmultiples forces another q-multiple. This leaves arbitrarily many selections by q itself. Each must take the least unused positive multiple, which proves the prefix assertion.

## Verified obstruction

[Barrier.lean](Barrier.lean) proves `PrimeBarrier.no_preemption` for the upstream rule, including the fallback. Assume a positive multiple of some prime p is missing. For every fixed K ≥ 1, sufficiently late in the sequence the following holds uniformly in the primes q.

* All of q, 2q, …, Kq have appeared.
* Some positive Q < 2q divides no earlier term.
* Each of the last three terms is at most (K + 1/2)q.

Under these hypotheses, an output divisible by q must use trigger q. For applications take Q to be the next prime after q. The numerical bound concerns only three terms, even in an arbitrarily long epoch.

### Proof

Let m be the omitted multiple of p. Every output triggered by p is at most m. Suppose the trigger t exceeds K and differs from p. Let x be the most recent preceding multiple of t. It occurs among the three predecessors. For sufficiently large x there exists z with

    x < z,    (2K+1)z < 2tx,    t divides z,

whose only prime factors are p and t. The threshold is independent of t.

Indeed, for t > (2K+1)p, take the first t times a power of p strictly above x. It is at most px. For the remaining finitely many t, two products A < B of powers of p and t can be found with 4K B < (4K+1)A. Normalize the powers of t by dividing by the largest power of p below or equal to them. The resulting distinct numbers lie in [1,p), so two fall in the same interval of width 1/(4K). Clear denominators. Choose N with Bᴺ > p Aᴺ. Scale the list

    t Aᴺ, t Aᴺ⁻¹ B, …, t Bᴺ

by the largest power of p keeping the first entry at most x. The last entry exceeds x. The first entry above x works by the ratio bound and K < t.

Injectivity lets us assume x exceeds m and the initial terms. No earlier t-selection could have taken z while x was still unused. None occurred after x, by its choice as the last multiple of t. A p-selection cannot take z either. Thus z is still available. The next output is at most z, strictly below tq by the bound on x. If t = p the same conclusion follows from m < x. This rules out a q-multiple for any trigger t > K different from q. For t ≤ K the product tq is used and tQ is available below 2tq, again ruling out a q-multiple.

## Consequence on paper

**If there is a fixed bound R such that epochs with partner at most R have unbounded lengths, every positive multiple of every odd prime appears.** The proof below uses the Lean obstruction. The epoch argument itself has not been formalized.

Suppose some multiple of an odd prime p ≥ 5 is missing. Fix any desired finite number of steps. Take a sufficiently late epoch longer than this with partner r ≤ R. Take enough steps to reach cofactor max(R,3p)+5. We can fix r by the pigeonhole principle. If r = p, the arbitrarily late p-triggered debuts already give a contradiction. Write Q for the next prime. By the prime number theorem Q/q tends to 1, so KQ ≤ (K + 1/2)q for each of the finitely many K needed below. Take q larger than all the cofactors used in the argument. Q divides no term before the epoch ends.

**Partners 2 and 3.** The opening is rq, q, sq with {r,s} = {2,3}. Each time q divides exactly one compared term, q is the largest differing prime. The next output X is triggered by 3, at most 3Q, and cannot be a multiple of q since 3q is used and 3Q < 6q. Comparing q with X forces 4q. Comparing sq with 4q then gives Y. For s = 3 its trigger is 3. For s = 2 the fallback shares a prime with X, so Y ≤ 3Q as well. In both cases the trigger differs from q. The obstruction with K = 4 excludes q dividing Y.

Next compare X and Y. Any differing prime is below q. In the equal-support case the middle term 4q permits 2Q, smaller than the next available q-multiple. Thus this selection Z also avoids q by the obstruction with K = 4, using X, 4q, Y. There is no need to bound Z.

In this case inductively start with a triple of the form (m−1)q, Y, Z with m = 5, 9, 13, … and both Y and Z free of q. All q-multiples through (m−1)q have appeared and no others. The next seven terms are

    mq, (m+1)q, (m+2)q, U, (m+3)q, V, W.

The first three are forced by comparing a multiple of q with a nonmultiple. The trigger for U is the largest prime dividing m or m+2, since these are coprime odd numbers. It is at most m+2, so U ≤ (m+2)Q and U avoids q since the corresponding trigger times q is already used. This forces (m+3)q. The trigger for V is the largest prime dividing m+2 or m+3, again coprime. The same argument bounds V by (m+3)Q and excludes q. Now compare U and V. If their supports differ, the trigger is below q. Otherwise the even middle cofactor permits 2Q, excluding trigger q. Apply the obstruction with K = m+3 to U, (m+3)q, V. This excludes q from W and restores the induction hypothesis.

**Fixed partner r ≥ 5.** The opening is rq, q, 2q, X, 3q, Y, Z. The trigger for X is r. We have X ≤ rQ < 2rq, so X avoids q, forcing 3q. Then Y is triggered by 3. It satisfies Y ≤ 3Q < rq for sufficiently large q and avoids q since 3q is used. It also avoids r, since all positive r-multiples below rq were used before the debut. Thus the comparison of X and Y gives a trigger t ≥ r, distinct from q. If t = r, the used rq and available rQ exclude a q-multiple. If t > r, use the large-trigger part of the proof above (`PrimeBarrier.obstruction` with K = r). The three predecessors X, 3q, Y are all at most rQ ≤ (r + 1/2)q. This part does not need the smaller multiples to be used. Thus Z avoids q.

The subsequent groups now use the ordered list 4, 5, 6, … with r deleted. In each group take four successive cofactors a, b, c, d. The terms are

    aq, bq, cq, U, dq, V, W.

The same seven-step argument applies. The supports of a and c differ, as do those of c and d. Before the skip, a is divisible by 4 and c = a+2. They cannot have equal support since their gcd is 2 and two powers of two above 2 cannot differ by 2. At the skip there are two possibilities starting with a divisible by 4.

* For r = a+1 the group is a, a+2, a+3, a+4. The first and third entries differ in parity and the last two are consecutive.
* For r = a+3 the group is a, a+1, a+2, a+4. Both comparisons use even entries differing by two, as above.

After the skip the groups start at 1 modulo 4 as in the smaller-partner case. The triggers for U and V are at most c and d respectively. All cofactors up to each such bound have been used by the moment of selection, including r. For W apply the obstruction with K = d. In a fallback any prime divisor of d gives an available multiple at most dQ < (d+1)q, excluding q as trigger even when d is odd.

**Forcing p.** If p ≡ 3 mod 4, then p ≥ 7. For r > p, the pair c,d = p−1,p occurs before the skip. For r < p, the pair is p,p+1, either after the skip or in the group skipping p−2. Partners 2 and 3 also give p,p+1. In every case V is triggered by p.

If p ≡ 1 mod 4 and r > 2p, the pair a,c = 2p−2,2p occurs before the skip, forcing p at U. For r < 2p the pair c,d = 3p,3p+1 occurs in the groups starting at 1 modulo 4. Since 4 divides 3p+1, all its prime factors are less than p, forcing p at V. Arbitrarily late selections triggered by p contradict the bound by the missing multiple. The prime 3 is already covered by the cited opening argument.

If all sufficiently late partners are bounded, the required lengths are automatically unbounded. At the debut rq, every ru with 1 ≤ u < q was used earlier. Hence the debut index is at least q−1. Bounded epoch lengths would instead give an index O(π(q)), impossible since π(q) = o(q). If partner 2 occurs infinitely often, the same ru argument covers all even numbers.

**Still open.** The prefix theorem supplies arbitrarily long epochs. The remaining problem is to control comparisons when the partner grows. Even a single early interruption can change the seven-step pattern. In particular, if X and Y force tq and the next output U is triggered by t, the next comparison is Y against U. When t divides Y it also divides U and cancels. A claim that interruption triggers must increase needs to rule out such shared factors at every step. In particular the threshold in the verified obstruction depends on K, so the use of K = r in the opening cannot be extended directly to growing partners. Even given unbounded lengths, a separate argument is needed for powers of two if partner 2 stops appearing. No proof of the full permutation claim is asserted.

## Check

From the pinned Mathlib Lake project with Lean 4.33.1 on PATH, run `/path/to/lefttosolve/problems/a361133/check.sh`. It builds all three modules in a temporary directory with warnings as errors under the repository memory cap. The kernel reports only propext, Classical.choice and Quot.sound.

As a cross-check on the paper case split, for each prime partner r ≤ 997 form the list of consecutive cofactors starting at 5 for partners 2 and 3, or at 4 with r deleted otherwise. For the first 753 groups of four, take the greatest prime in each of the two support differences (a,c) and (c,d). The union contained every prime p from 5 through 997 except possibly r. All 27,722 pairs with p distinct from r passed. This checks the proposed pattern only, without assuming that any actual epoch lasts that long.
