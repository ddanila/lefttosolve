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
