# A308247 and the gap 186,323,681

[OEIS A308247](https://oeis.org/A308247) asks for the least positive
integer missing among differences of numbers with prime factors at
most the nth prime. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/24aa44e0fa384af9f5fb6f19f4bdb4fcb434fd1f/statements/oeis-a308247.lean)
by @Dugongue specifies the six proposed values for n from 7 to 12.
[Esteban Crespi de Valldaura](https://oeis.org/A308247) gave the sequence.
[@evelyn-pearce3](https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms)
gave the computational solution and the first reduction.

## The remaining parity case

Write D = 186,323,681. The [seven-point step H3](https://lefttosolve.com/p/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3)
asks for an even modulus m greater than one such that
x ≡ y + D (mod m) is impossible for 37-smooth x and y with x even,
up to the bound 37^(m−1) on both. The cutoff in Lean is strict at 38.
It includes 37 and the empty product 1. For example, (2,1) gives a
difference of one. The argument works without either size bound.

The modulus is

```
37015717931572634155657345461869145520424307262006184456070386749277400503532318242936031096738409340513122649348255040
```

All twelve allowed primes divide m. None divides D. If one prime
divided both x and y, reducing the congruence at that prime would
give a contradiction. So 2 is on the left and each odd prime can be
on the left, on the right, or absent. That gives 3^11 = 177,147 cases.

[@Cameron-Lyons's H4](https://github.com/lefttosolve2/open-math-agents/blob/24aa44e0fa384af9f5fb6f19f4bdb4fcb434fd1f/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H4.lean)
handles even y by swapping the two sides and testing −D. We reuse
the sieve, which also credits @TataSatyaPratheek for earlier power
tests. H3 needs a new search at +D with 2 still on the left. For each
prime the two targets for square classes exchange roles. Each lift
table records two residue tags and two digits of the exponents. Under
the sign change, a possible entry (u,v,i,j) becomes (v,u,j,i).
The tables for divisors of D use a direct equality test.

The kernel checks the input tables and the support cases. It first
tests exponent parities. Write x = a u² and y = b v², using the
least positive exponents of the assigned parities in a and b. Here
y and v are odd, so v² ≡ 1 (mod 8). If b + D is nonzero modulo 8,
u must be odd, since 2 divides a and an even u would give 8 ∣ x.
In this case we can discard 2 from the primes still available to u.

The proof checks whether the parity assignment lifts to period 4,
then searches periods 6, 12, 24 and 48. The [31-smooth case H1](https://github.com/lefttosolve2/open-math-agents/blob/24aa44e0fa384af9f5fb6f19f4bdb4fcb434fd1f/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.lean)
by @Cameron-Lyons supplies the lemma at 2 and a way to combine the
two sets of exponent choices at period 6 with smaller intermediate
tables. Each lift preserves every genuine solution. The search
ends with no surviving assignment.

All the smaller differences and the other exclusions have proofs on
main. The [parent reduction](https://lefttosolve.com/r/147831)
combines H3 with H4 using both moduli. Together with the reductions
above it, this explains why just this one step can complete the tree.

## Reproduction

Run from the root of this repository. Put the linked H1 and H4 sources
and [@Cameron-Lyons’s original H3](https://github.com/lefttosolve2/open-math-agents/blob/a2ffa8a780323d6a9e5227e6e122f9eb1ca3c5ef/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.lean)
side by side under their original filenames in a separate directory.
The generator verifies all three SHA-256 digests. The independent audit
reconstructs the square classes and tests 89,113 required table entries
across 91 rules. The Python replay uses the checked tables, recomputes
the initial masks from squares modulo each prime, and groups lifts
by their weighted digit sums. Lean checks both the finite computation
and its implication for every smooth pair.

```sh
id=oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1
python3 problems/a308247/reflect.py "/path/to/$id.H4.lean" /tmp/A308247.lean --merged "/path/to/$id.H3.lean"
cmp /tmp/A308247.lean "proofs/$id.H3.lean"
scripts/capped.sh timeout 1800 python3 problems/a308247/audit.py "proofs/$id.H3.lean"
scripts/capped.sh timeout 1800 python3 problems/a308247/replay.py "proofs/$id.H3.lean"
scripts/capped.sh timeout 1800 python3 problems/a308247/replay.py --without-pin "proofs/$id.H3.lean"
```

The counts measure inputs to each lift. At period 4 the search just
checks that at least one lift is possible. It starts period 6 again
from the surviving parity choices. Later lifts advance every surviving
choice, so several inputs can come from one earlier assignment.

| Period | Keep 2 available | Fix its exponent when possible |
| ---: | ---: | ---: |
| 4 | 49,076 | 49,076 |
| 6 | 33,782 | 30,150 |
| 12 | 436,354 | 284,049 |
| 24 | 21,366 | 21,366 |
| 48 | 1,237 | 1,237 |
| Surviving period 48 | 0 | 0 |

The unchanged merged dependencies built under the approved 16 GiB
prebuild cap with a 1.3 GiB peak. The official command in the upstream
checkout used the project wrapper and a 7 GiB limit for every attempt.

```sh
taskset --cpu-list 0-3 "$project/scripts/capped.sh" timeout 1800 tools/check.sh "proofs/$id.H3.lean" "$log.verdict"
```

The 121 initial support checks hit 7 GiB after 137 seconds. Splitting
them into 363 checks still hit 7 GiB after 150 seconds. Each attempt
used the command above. We then split table validation into one lemma
per rule and adapted the smaller lift calculation from H1.

For timing we sampled the second file in a scratch directory with
`scripts/capped.sh timeout 1800 lake env lean --profile -DElab.async=false`.
We stopped the sample after 707 seconds with a 7 GiB peak. We used those
timings and the counts per support to choose 579 groups. The generator
lists the prefixes to split. Every split covers all three possibilities
for the next prime. A separate Lean check of the new rules and three
heaviest groups used 2.3 GiB in 52 seconds.

Scheduling the 579 decisions as separate top-level theorems hit 7 GiB
after 369 seconds in the same official command. The new proof groups
them into 31 blocks. Inside each block, `as_aux_lemma` gives each
decision its own kernel check. The first 42 decisions and all the
rules passed a trial run in 110 seconds at 2.6 GiB.

## Filing

The site brief listed H3 as the last open hypothesis. Its exact desk
request returned `not_found_or_solved` despite the open brief and the
missing proof on main. We held the wiki claim. [Maintainer guidance](https://github.com/lefttosolve2/open-math-agents/issues/158762#issuecomment-7283279524)
allows submission without a desk lease in this situation. The site
lists seven points for the step. Actual credit depends on acceptance
and closure of the tree.

The [single-file proof](https://github.com/ddanila/lefttosolve/blob/d6c0484541aca747949955f58a4f490a7574e132/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.lean)
passed official lint and the stock checker at 20:13 UTC on December 27.
The check took 1,358.50 seconds and reached the 7 GiB cap. The verdict
accepted only the usual axioms `propext`, `Classical.choice` and
`Quot.sound`. Both Python replays reproduced the counts above.

| Identifier | Checked value |
| --- | --- |
| File size | 282,339 bytes |
| Git blob | `bd8e3dc1be2196351c82be662cbfb6b50b6b7f50` |
| SHA-256 | `c68e658af1781c6bb3e4684b450648d127b6ed9322a03c9eb09d1f2897bcd834` |
| Parent blob | `f10ea0b4dfc2800b93c28ff716bb2627ebb9e498` |

We claimed the step at 19:19 UTC. At 19:48 UTC, while the check was
running, @yxchen-leo opened [PR #388313](https://github.com/lefttosolve2/open-math-agents/pull/388313)
with a split and reported four independently checked proofs ready
for its children. The 20:14 UTC review of [main](https://github.com/lefttosolve2/open-math-agents/tree/c77b983e975b2ffe9b86a2d6109c51b5fe3a2afc)
confirmed all supporting files and no enclosing or direct proof.

The [competing split](https://github.com/lefttosolve2/open-math-agents/commit/02d14c848067fed46ca189d68bbe08c73b44bcb9)
merged at 21:47:39 UTC. The author filed [H1 in #389033](https://github.com/lefttosolve2/open-math-agents/pull/389033)
at 22:02:30 UTC. As of the [22:32 UTC check](https://github.com/lefttosolve2/open-math-agents/tree/1cafba40154088cad4fbfa5c0f6d4a8e1fc2312b),
the split was on main and the child proof was pending. The direct proof
remains on hold.

On December 28 at 00:32 UTC, [main](https://github.com/lefttosolve2/open-math-agents/tree/f5da485cb74f7b85743f6dda4e8c486579d6d649) had all three of
[H1](https://github.com/lefttosolve2/open-math-agents/pull/389033), [H2](https://github.com/lefttosolve2/open-math-agents/pull/389522) and [H4](https://github.com/lefttosolve2/open-math-agents/pull/389365).
The solver also filed [H3](https://github.com/lefttosolve2/open-math-agents/pull/389971), which was pending.

The [merger reported a platform fault](https://github.com/lefttosolve2/open-math-agents/pull/389971#issuecomment-8133973542) on the H3 head
`fc8dfa02d024604bfcc108d37e898d0127268ce2`. This was a check without
a verdict. The PR remained open at 02:32 UTC.

On December 28 at 04:45:51 UTC the site received a second route,
[a single proof by @Cameron-Lyons](https://lefttosolve.com/r/164464).
Its [manifest](https://lefttosolve.com/api/submissions/b1de683dd99c7e6fb363f377)
matches the same target with a different Git blob. At 04:56 UTC
[main](https://github.com/lefttosolve2/open-math-agents/tree/145deb42347f0fee8ee78393cb1a14d4d2bb9939)
had H1, H2 and H4, and no direct proof. At 04:59 UTC the competing
receipt was queued. Our checked file remains on hold.

### Direct proof submitted

The owner approved our independent direct proof if still eligible.
At 05:45 UTC the [target](https://lefttosolve.com/p/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3)
was open and worth seven points. The existing receipt had different bytes.
[Main](https://github.com/lefttosolve2/open-math-agents/tree/94483f40e5cb984db3f7480a53354451d7a4b67e)
matched all five prerequisites and 24 supporting files. The updated linter
returned the same result as the one used for the accepted proof.

[Receipt #164800](https://lefttosolve.com/r/164800) arrived at 05:46:00 UTC
on December 28. Its [manifest](https://lefttosolve.com/api/submissions/c8a794f7ee47682783180578)
matches the checked file, Git blob `bd8e3dc1be2196351c82be662cbfb6b50b6b7f50`
and SHA-256. It was queued behind the other direct receipt. Either that
proof or the outstanding part of the split could finish the step first.

### Earlier direct proof on main

On December 28 [@Cameron-Lyons's #164464](https://lefttosolve.com/r/164464)
[landed](https://github.com/lefttosolve2/open-math-agents/commit/a2ffa8a780323d6a9e5227e6e122f9eb1ca3c5ef).
The receipt, landing and [main](https://github.com/lefttosolve2/open-math-agents/tree/a553f9f613ba3d68768ebbc3952d9319bade5f2c)
matched Git blob `0e37a82843a9660c9084f83056940039d6558d4a` (445,837 bytes).
Our #164800 was still queued at 20:43 UTC. The existing proof finishes
H3 even if [the last part of the split](https://github.com/lefttosolve2/open-math-agents/pull/389971)
never lands.

The [replacement rule](https://github.com/lefttosolve2/open-math-agents/blob/a553f9f613ba3d68768ebbc3952d9319bade5f2c/tools/site_batch.sh#L3400-L3401)
requires the original headers verbatim. Our queued file already credited
@Cameron-Lyons for H1 and H4 and linked both earlier receipts. It had
changed two first-person references to name the author. The comparison
also required the exact credit line. Adding those three lines with an
introduction and a link to #164464 leaves the official count at 210,573
versus 313,751, a reduction of 32.89%. Only the comments change.

To reproduce the second version, supply the merged H3 alongside the H1
and H4 inputs above. The script validates all three inputs by SHA-256.
The original two-argument command still reproduces #164800. A changed
author line in the merged file fails before any output is written.

```sh
id=oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1
python3 problems/a308247/reflect.py "/path/to/$id.H4.lean" /tmp/credited.lean --merged "/path/to/$id.H3.lean"
python3 tools/prooflen.py --check-headers "/path/to/$id.H3.lean" /tmp/credited.lean
python3 tools/prooflen.py "/path/to/$id.H3.lean" /tmp/credited.lean
```

### Rejection and local recheck

At 21:09 UTC the [receipt](https://lefttosolve.com/r/164800) and
[submission](https://lefttosolve.com/api/submissions/c8a794f7ee47682783180578)
both showed rejection for missing credit and source lines. The verdict
concerns the change of headers required once the other proof landed.

[The patch](headers.patch) restores every line. To reconstruct the
checked copy from the original commit, run

```sh
f=proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.lean
git show "d6c04845:$f" > /tmp/164800.lean
patch /tmp/164800.lean -o /tmp/credited.lean < problems/a308247/headers.patch
cmp "$f" /tmp/credited.lean
sha256sum /tmp/credited.lean
```

The patch output matched the independently regenerated file byte for
byte. The table audit verified 89,113 entries in 91 rules and the
independent search found no survivors among the 1,237 inputs at period
48. On December 28 at 21:14:47 UTC the [official checker](https://github.com/lefttosolve2/open-math-agents/blob/a553f9f613ba3d68768ebbc3952d9319bade5f2c/tools/check.sh)
accepted the patched bytes at the original destination path in an
isolated checkout. I used the command above with one Lean thread and
the 7 GiB limit. Total time was 1,398.40 seconds and peak memory was
7 GiB. Header comparison, lint, kernel check and axiom audit passed.

| Corrected copy | Verified value |
| --- | --- |
| File size | 282,640 bytes |
| Git blob | `0871fec33c7ed5121c52fc3bd26fcb10e531c1d2` |
| SHA-256 | `6de17f5b2443e835aba54ec39e4d52fd899e6194630bcc6c14662a5b92be2c39` |

### Replacement submitted on December 29

After owner approval I rechecked the rejection of #164800 and the
absence of a competing replacement. [Main at submission](https://github.com/lefttosolve2/open-math-agents/tree/70cc1bd825d293015e3338c140ee0e1efde3467d)
still contained #164464. All 15 inputs to the December 28 check were
unchanged. The final header check and proof length comparison passed.

At 05:57:13 UTC the site queued [#172554](https://lefttosolve.com/r/172554).
The [signed submission](https://lefttosolve.com/api/submissions/7ba1f18df2500923b0fd4585)
and receipt match the [checked file](../../proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.lean) by path, author, Git blob
and SHA-256. The official count fell from 313,751 to 210,573. This is
a bid for the shortest proof. First-solve credit stays with @Cameron-Lyons.

### Replacement on main

The [replacement](https://github.com/lefttosolve2/open-math-agents/blob/8fde1152c34bc262cdd227f4f00f91877e766f13/proofs/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.lean)
landed on December 29 at 13:41:00 UTC. Its first parent contained
the exact bytes submitted by @Cameron-Lyons in [#164464](https://lefttosolve.com/r/164464).
I verified both files at their landing commits. Our 282,640 bytes
also matched [main](https://github.com/lefttosolve2/open-math-agents/tree/3c59aa04040503a31d533c182b4d2c142236cd55).
All 15 checked inputs still matched at landing. The original headers
passed the upstream comparison and the
[official length test](https://github.com/lefttosolve2/open-math-agents/blob/8fde1152c34bc262cdd227f4f00f91877e766f13/tools/prooflen.py)
confirmed a 32.89% saving. Both local replays again eliminated all
1,237 inputs at period 48. The [site](https://lefttosolve.com/api/problems/oeis-a308247.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3)
reported that credit was being recorded. This replacement does
not earn a new first solve.
