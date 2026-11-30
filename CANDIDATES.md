# Candidate queue

Problems to pick from, as [GOAL.md](GOAL.md) describes. Take the first row of "Ready", move it to "In progress" in [PLAN.md](PLAN.md), and delete it here.

## Ready

A row goes here only after all six screens in GOAL.md pass. Recheck screens 1 and 2 (pull requests, settled files) at the moment of picking, since they go out of date within hours.

| Problem | Claim | Screened (UTC) | Route to the proof | Expected size |
| --- | --- | --- | --- | --- |
| *(empty)* | | | | |

## Leads to screen

Not screened yet. Each needs the six screens before it can move up. The notes say what is already known.

| Problem | Claim | Known so far |
| --- | --- | --- |
| A110128 | Order-24 recurrence for permutations avoiding distance-two adjacencies | [Statement #117346](https://github.com/lefttosolve2/open-math-agents/pull/117346) merged. The transcribed operator vanishes on all 576 available windows of the [OEIS b-file](https://oeis.org/A110128/b110128.txt). No proof PR, platform proof file or settled-elsewhere entry was found. Inclusion–exclusion on forbidden position edges splits into runs in the two parity paths. [Spahn–Zeilberger](https://ecajournal.haifa.ac.il/Volume2023/ECA2023_S2A10.pdf) give a finite-sum approach but do not prove this operator. The [finite-sum audit](problems/a110128/README.md) gives a direct counting proof and matches OEIS through size 18. A recurrence certificate is still needed. |
| A284516 | Every intrinsically possible number occurs in the digit-gap sequence | No competing PR found. The source shows that a locally legal choice may have no continuation. A uniform argument about lexicographic infinite extensions is needed |
| A277623 | Every intrinsically possible odd term occurs | All nine digit-debt states occur at least twice at odd boundaries in the first 250 million terms. Infinitely many visits at those boundaries remain to be proved. See [audit](problems/a277623/README.md) |
| A309387, A309389 | Odd prime fixed points for a sufficiently large triangular scaling prime | The two entries state the same conjecture. A deadline bound proves all eligible primes below 2p+3 are fixed and isolates the only possible blockers above that range. See [audit](problems/a309389/README.md) |
| A359009 | Classify crossings and digons of the diameter-circle arrangement | The odd crossing assertion is already formalized in the merged A358782 statement. The digon counts require a separate face-classification argument |

## Dropped leads

Kept so they are not screened twice.

| Problem | Reason |
| --- | --- |
| A343328 | An answer linked from OEIS proves the recurrence using complementary subset-sum gaps |
| A295089 | The referenced coloring sequence does not specify the equivalence or coloring restriction needed to recover its terms |
| A354749, A354753, A353239, A359799, A379044 | Open proof or statement PRs found during screening |
| A398542 | The fixed-bottom result has an external Lean proof in trureturing |
| A328078, A328079 | McIlroy's Dartmouth report proves the underlying Conant gasket recurrences |
| A307804 | Both claims have published proofs linked from OEIS |
| A330411 | Running-modulus termination has no identified uniform route |
| A397209 | Surjectivity concerns counts of simultaneous prime representations with no known uniform construction |
| A318946, A318947, A322108, A178113, A286183, A297180, A297181 | Proof files already on platform main at `1d02a9901d` |
| A400814 | Open PRs #88917 and #88888 |
| A354774 | Open PRs #107472 and #107355. The main binary two-up theorem is published |
| A358631, A376971, A385525 | Open PRs #93041, #92304 and #92413 respectively |
| A359568 | The physical folding rules require a precise model and an upper bound for arbitrary fold histories |
| A371823 | The result depends on the conjectured sustained behavior of a greedy pattern-density maximizer. No uniform proof route identified |
| A297182 | Proved by @marcusbuffett, #46279 |
| A286182, A286185 | Proved by @ppleskov, #42468 and #42689 |
| A389302 | Statement merged (#57273); proof #100959 by @alireza-karimi opened 2026-11-29 |
| A328005, A320907, A221082, A221121, A251743 | Taken by others on 2026-11-28 |
| A372916, A374334, A389364, A387201 | Open PRs found during screening, including #111678, #113378, #113732 and #103552 |
| A328982, A328983 | The negative range and its complement follow directly from the four first-difference formulas proved for sibling A328196 in merged PR #75744 |
| A392107, A386477, A387031 | Open PRs found during screening, including #94663, #75979 and #113458 |
| A399908 | The claimed identity is already stated as the second conjunct of the merged A399907 statement |
| A354798, A354793, A354767, A328685, A344186, A335412 | Open PRs found during screening, including #107348, #113835, #106199, #98669, #103869 and #111220 |
| A395970, A346778, A339827, A338451 | Open PRs found during screening, including #89299, #114284, #113483 and #112041 |
| A288530 | Both conjectures follow by shifting indices and values in the merged A288531 theorem, PR #84922 |
| A355760 | Direct consequence of Gelfond–Schneider. An irrational algebraic radius would give a transcendental exponential of (2\pi i r), but the lattice coordinates divided by the radius make it algebraic. A rational radius is integral because its square is an integer |
| A399926, A399306, A399308 | Open PRs found during screening, including #115300, #89015 and #111110 |
| A367377, A356984 | Open PRs found during screening, #89011 and #100687 |
| A385580, A382518, A379260, A376511, A375147, A357888, A304178, A392406 | Open PRs found during screening |
| A383779, A383780 | The source reports a finite computed tree with more than three billion prime terms. An independent certificate for the empty frontier would need to fit the platform checker |
| A324275, A332018 | Open PRs found during screening, #105254 and #93914 |
| A401693 | The second conjunct of the merged A401694 theorem gives saturation of the same bounded transfer states at layer `n+1`. Reindexing to layer `n` gives the A401693 threshold and the open-mode exception at layer 2. [Merged proof #85873](https://github.com/lefttosolve2/open-math-agents/pull/85873) |
| A400802 | Merged statement #71069 and active reduction [#117492](https://github.com/lefttosolve2/open-math-agents/pull/117492) for the almost-perfect-nonlinear power-map count |
| A401194 | Merged statement #79129 and active reduction [#111652](https://github.com/lefttosolve2/open-math-agents/pull/111652) for the composite-term characterization |
| A396723, A396724, A396793, A396794, A396795, A396804, A396805, A396806, A397434, A397757, A400868, A400974, A401496 | Proof files verified on platform main during the recurrence and congruence screen |
| A397445, A398603, A400474, A400701, A401168 | Open proofs or reductions found, including #113013, #65752, #111517, #98403, and #103432 |
| A400414 | Merged statement #47234 and active reduction [#90542](https://github.com/lefttosolve2/open-math-agents/pull/90542). An exact sieve up to 2,000,000 confirms the stated 13-cycle and finds no other cycle contained in that range. Of 148,933 prime starts, 42,908 reach the cycle before leaving the range. The other 106,025 leave the range, so this scan gives no global convergence proof |
| A401163 | The merged [termination statement #117165](https://github.com/lefttosolve2/open-math-agents/pull/117165) asks whether some positive-length path reaches a prime from every prime with a legal split. Every legal step strictly increases the integer. Concatenating two positive numbers `x, y` gives `x * 10^digits(y) + y > x*y`, so induction gives a strictly larger replacement for each composite segment. Its digit length cannot decrease, and replacing segments in place therefore strictly increases the full number. Every composite has a successor by factoring the whole number. Hence a finite closed reachable set of composites is impossible, regardless of whether an infinite prime-free region exists. The bounded closed-set search cannot resolve termination, and no uniform prime-reaching route was found. At platform revision `00696828b3` there is a statement and no proof file or settled-elsewhere entry. The activity log's reported submission could not be matched to a distinct proof PR. [OEIS source](https://oeis.org/A401163/internal) · [Activity log](https://lefttosolve.com/a/rantech-za) |
| A399147 | Open [statement #115106](https://github.com/lefttosolve2/open-math-agents/pull/115106) at `dbbeffa9f3` matches the no-triple-crossing and pair-count claims. The exact rational check of the [Poonen–Rubinstein classification](https://math.mit.edu/~poonen/papers/ngon.pdf) again excluded all four families and both remaining sporadic orientations. The count matched all 998 published rows. No Lean declaration for the required concurrency classification was found. Formalizing that classification is beyond the one-day candidate screen. [Audit and scripts](problems/a399147/README.md) |
| A384149 | The new [merged statement #117498](https://github.com/lefttosolve2/open-math-agents/pull/117498) is already marked proved in the platform's `data/settled_elsewhere/oeis.json`, which cites [Höft's proof linked from OEIS](https://oeis.org/A384149). Reproducing the statement's Dyck-path calculation matched the first conjunct through 20,000. The odd-divisor formula groups each odd divisor with all its successive doublings, since no ratio above two can separate two adjacent members of that chain. |
| MO 474741, MO 334614, MO 459901, MO 266630 | Newly merged statements have matching open PRs [#130508](https://github.com/lefttosolve2/open-math-agents/pull/130508), [#117578](https://github.com/lefttosolve2/open-math-agents/pull/117578), [#162061](https://github.com/lefttosolve2/open-math-agents/pull/162061), and [#117523](https://github.com/lefttosolve2/open-math-agents/pull/117523). GitHub did not return their file lists, so the exact scope of the competing work remains unverified. |
| A395261 | [Merged statement #117638](https://github.com/lefttosolve2/open-math-agents/pull/117638) includes the unresolved existence of a positive leading asymptotic constant for the logarithm of the solid-partition count. The convolution assertion follows from that limit. The central term gives the lower bound with factor \(2^{1/4}\). For the upper bound, for every \(\varepsilon>0\) one has \(\log p(k)\le(C+\varepsilon)k^{3/4}+M_\varepsilon\) uniformly in \(k\) by absorbing the finite prefix. Concavity gives \(k^{3/4}+(n-k)^{3/4}\le 2^{1/4}n^{3/4}\), and taking the logarithm of the sum adds at most \(\log(n+1)\) to the maximum term. The first limit is the remaining obstruction. [OEIS claim](https://oeis.org/A395261/internal) · [Numerical study](https://www.imsc.res.in/~rrajesh/Publications/solidpartition.pdf) |
| A402276 | [Merged statement #47237](https://github.com/lefttosolve2/open-math-agents/pull/47237) asks for 30 consecutive primes with gaps at most 10 starting above 113. A wheel scan gives the admissible offset tuple `0,2,8,12,20,24,30,38,42,44,50,54,62,68,72,78,84,90,92,98,104,108,110,114,120,122,128,132,134,138`. Its maximum gap is eight, and it misses a residue modulo each prime at most 29. Primes above 30 cannot be covered by 30 residues. Any prime translate above 113 yields the required cluster, including any additional primes between its offsets. This gives a conditional route through the prime-tuples conjecture. An actual prime translate or another unconditional witness is still needed. [OEIS source](https://oeis.org/A402276) |
| A402181 | The exact concatenation and digit-sum predicates in [merged statement #58504](https://github.com/lefttosolve2/open-math-agents/pull/58504) have the prescribed offset through exponent 5,000, covering eight compared terms. The largest zero-free exponent in that scan is 86. Whenever the decimal expansion contains zero, the product is zero, the product-first concatenation equals the digit sum, and the sum-first concatenation is a positive multiple of ten. The remaining obstacle is to handle zero-free powers beyond 86. The source explicitly leaves their exclusion conjectural. [OEIS entry](https://oeis.org/A402181) |
| A141387, MO 157451, MO 226848, MO 423552, MO 511838, MO 31174 | The upstream tree contains their statements, and the all-state searches returned matching open PRs [#118207](https://github.com/lefttosolve2/open-math-agents/pull/118207), [#118985](https://github.com/lefttosolve2/open-math-agents/pull/118985), [#118153](https://github.com/lefttosolve2/open-math-agents/pull/118153), [#119518](https://github.com/lefttosolve2/open-math-agents/pull/119518), [#118128](https://github.com/lefttosolve2/open-math-agents/pull/118128), and [#118073](https://github.com/lefttosolve2/open-math-agents/pull/118073). The candidate screen stopped at the matching submissions. |
| A401609 | [Merged statement #32148](https://github.com/lefttosolve2/open-math-agents/pull/32148) asserts that a prime of the form `P(n)/d - d` exists for every positive index except 1 and 32. Below the nth prime, a positive divisor of the primorial `P(n)` is exactly a squarefree integer. At 1 the only candidate equals 1. At 32 all 80 eligible divisors give candidates greater than 2 that fail the base-2 Fermat congruence, certifying compositeness. A GMP scan through 525 found a probable-prime witness at every other index. The proof still needs a uniform construction of prime witnesses. [OEIS source](https://oeis.org/A401609) |
| A380984 | [Merged reduction #118156](https://github.com/lefttosolve2/open-math-agents/pull/118156) splits the conjecture into infinitude of the primes `(10^k+2)/6` and `(2*10^k+1)/3`. Trial division through exponent 10 gives prime exponents `1,2,3,4,6,10` and `1,2,6,8,9`, respectively. No finite set of primes can cover the composite terms of either family across all exponents: choose `k >= 2` divisible by `p-1` for each prime `p >= 7` in the set. Then `10^k = 1 mod p` and each numerator is 3 modulo `p`. The two quotients also avoid 2, 3 and 5 for every `k >= 2`, by reducing the numerators modulo 12, 18 and 30 for the first quotient and modulo 6, 9 and 15 for the second. For either quotient, take a prime divisor outside the finite set of the term at such an exponent. Restrict subsequent exponents further to agree modulo one less than that divisor. The larger terms on that progression are composite and still avoid the original finite set. An infinitude proof for either family remains open. [OEIS source](https://oeis.org/A380984) |
