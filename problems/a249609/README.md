# Column 24 of Pascal’s triangle

[The Lean proof](../../proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.lean)
handles all 22 representatives in [H1](https://github.com/lefttosolve2/open-math-agents/blob/beed875e93493a527fb560ec3fb4aa568646a158/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.lean#L2709-L2713).
For each listed j, set r = 135545 + 30618000j. The binary expansion of
the binomial coefficient in row 2ʳ and column 24 has an even number of ones.
The parent reduction already covered 632 classes. Together these results
handle 654 out of 693 classes on this progression. The remaining 39
classes and the full [A249609 conjecture](https://oeis.org/A249609) are open here.

## The calculation

Let D = 147926426347074375. Since 24! = 2²²D, dividing the product of
the 24 consecutive integers ending at 2ʳ by D gives the binomial
coefficient shifted left by 22 places. This preserves the number of ones.

Expand the product as a polynomial in 2ʳ. Borrow from the next coefficient
whenever the current one is negative. Each radix digit has a suffix of
90 bits. The other r − 90 bits are all zeros or all ones. This permits
ordinary long division by D without materializing the full product.

The Lean file uses [@Cameron-Lyons’s verifier](https://github.com/lefttosolve2/open-math-agents/blob/beed875e93493a527fb560ec3fb4aa568646a158/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.lean#L176-L250).
It computes remainders by modular powers and tests binary parity in
windows of at most 2²⁶ bits. When a run is longer than the period
10,609,137,000 it can use the complementary run up to twice that period.
Every one of the 2,765 window parities is checked by the kernel.

## Independent calculation

[check24.cpp](check24.cpp) multiplies the linear factors symbolically.
It then streams the original bits from left to right in chunks of
at most 2¹⁸ bits, counting the ones in each full quotient directly.
When the proof uses the complementary run it also divides the additional
bits and verifies that the remainder returns to its starting value.

With GMP and a C++17 compiler, run these commands from the repository root.

```sh
set -eo pipefail
tmpdir=$(mktemp -d)
g++ -O3 -std=c++17 -fopenmp problems/a249609/check24.cpp -lgmpxx -lgmp -o "$tmpdir/check24"
scripts/capped.sh "$tmpdir/check24" |
  python3 problems/a249609/compare_windows.py proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.lean
```

[The comparison](compare_windows.py) checks every index, exponent,
remaining width and parity against the Lean file. The 22 counts sum to
2,751,111,925,402. The smallest is 70,379,560,352 at j = 200 and the
largest is 179,818,193,018 at j = 511. Each count is even.

## Verification and submission

The official lint and one-thread checker accepted the 130,081-byte proof
in 829.59 seconds at a 2.9 GiB peak. All eight ancestor files and the
checker inputs matched [upstream main](https://github.com/lefttosolve2/open-math-agents/tree/efafa907b27e3fc0e8da6c1b5a67f732664b1b86).
After checking the Git blob and SHA-256, I confirmed that
[receipt #154302](https://lefttosolve.com/r/154302) was queued.

## Second progression

[The second Lean proof](../../proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean)
checks the 24 representatives in [the other H1 statement](https://github.com/lefttosolve2/open-math-agents/blob/5efa4e1d792138e18bda8ee0614559fd4e23ad45/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean#L2985-L2988).
Here r = 25990745 + 30618000j. The parent covers 598 of the 693 classes
using columns 21 through 24. Its periodicity argument lifts the 24 new
column-24 checks to whole classes, bringing the total to 622. The
remaining 71 classes form the unbounded H2 statement.

Use the same executable as above with the second offset.

```sh
scripts/capped.sh "$tmpdir/check24" 25990745 |
  python3 problems/a249609/compare_windows.py proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean
```

All 2,856 windows agree. The 24 counts are even and sum to
3,031,674,455,908. They range from 63,639,944,338 at j = 180 to
181,875,974,062 at j = 516.

The official lint and one-thread checker accepted the 136,364-byte proof
in 837.60 seconds at a 3 GiB peak. All eight dependencies matched
[upstream main](https://github.com/lefttosolve2/open-math-agents/tree/5d65bfe8e55ca526f10f4cefcfd194d4b78bac8a).
During the parent build, @mjkang-estrella submitted [receipt #154313](https://lefttosolve.com/r/154313)
for this statement. I recorded the independent result in desk note
3226443 and held our proof without submitting it.

## December 27 merge check

[Receipt #154302](https://lefttosolve.com/r/154302) landed in
[c0dcfb340600](https://github.com/lefttosolve2/open-math-agents/commit/c0dcfb34060074b212e4aab8e7bdd03d4a2954dd). The [file on main](https://github.com/lefttosolve2/open-math-agents/blob/5c74620e8f8e4a8bd4cbd509f9bcab562ab0f867/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1.R1.H1.lean)
matched the checked Git blob `759a8379c0755cb97df091f05fe16b9b61d2691b` at 12:47 UTC.

## Second progression on main

[Receipt #154313](https://lefttosolve.com/r/154313) for @mjkang-estrella
landed in [9f783f7ca064](https://github.com/lefttosolve2/open-math-agents/commit/9f783f7ca064fb132527392ab3ce9dace650d1fe).
[Main at 14:49 UTC on December 27](https://github.com/lefttosolve2/open-math-agents/blob/8f7a98f567b59861f34540e0adb76e557b2ee518/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean)
matched its receipt and both hashes. Their proof covers the same 24
representatives as our independent file. The upstream proof length tool
counts 129,460 characters for theirs and 110,498 for ours, a difference
of 18,962 characters (14.65%). This branch is solved by their file.

At 16:31 UTC on December 27 the [merged file](https://github.com/lefttosolve2/open-math-agents/blob/d1d9ebdc88171c479195115052817c51c0eac193/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean)
still matched #154313. The official length comparison returned
`shorter 110498 129460`. The checked bytes and all eight dependencies
were unchanged. With no competing entry pending, the owner authorized
the replacement. The site queued [receipt #158912](https://lefttosolve.com/r/158912)
for our independent proof. Its path, Git blob and SHA-256 matched.
Replacing the file would leave the number of solved cases unchanged.

### Attribution repair

The site rejected [#158912](https://lefttosolve.com/r/158912) because
the file lacked three source lines from the existing proof. The
[shorter-proof rules](https://lefttosolve.com/join.txt) require their
preservation. We restored all three, credited @mjkang-estrella for the
earlier proof and left the Lean argument unchanged.

On December 28 the 136,977-byte file passed both comparisons against
[the existing proof](https://github.com/lefttosolve2/open-math-agents/blob/acac935214c28021723bd362ff76b7835d0fcf13/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean).
The upstream command `python3 tools/prooflen.py --check-headers OLD NEW`
reported no missing lines, and the difference remained 18,962 counted
characters. Lint and the official checker passed in 862.97 seconds with
a 3 GiB peak. All 2,856 windows still matched the independent computation.

We rechecked the eight dependencies, current checker, desk, live receipts
and 169 matching PRs including batches. No other replacement was pending.
At 04:53:54 UTC the site queued [#164500](https://lefttosolve.com/r/164500).
The account, path, Git blob `56237e6de877ea9d59eb752cf2b8cf33a464b9a7`
and SHA-256 matched the checked file. A replacement can earn a length
record. The original solver retains first-solve credit.

The [corrected proof](https://github.com/lefttosolve2/open-math-agents/blob/fc4b33aa1ca9d506f704384161ae8c806f01eca5/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.lean) [landed](https://github.com/lefttosolve2/open-math-agents/commit/fc4b33aa1ca9d506f704384161ae8c806f01eca5) on December 28 at 08:10:37 UTC.
The parent commit contained the original Git blob
`23f2b52239ac7b1cd82eba72161b741d58cfa406`. The [site record](https://lefttosolve.com/api/problems/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1)
still credited @mjkang-estrella with the first solve at 09:26 UTC.
The [shorter-proof rules](https://lefttosolve.com/join.txt) give the replacement the length record.
