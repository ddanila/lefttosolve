# A357449 and record jumps

For [A357449](https://oeis.org/A357449), let M be the maximum after n
positive terms and let B be its binary length. The history starts with
the initial zero. At each step with current maximum P, the next term
is the least unused positive x for which the binary expansion of P+x
does not occur as a substring of the history.

## The maximum is O(n log n)

Consider each integer x with M/2 < x ≤ M that was skipped when the
maximum first reached or passed x. Just before that jump, P < x,
so x was unused. The larger value chosen by the greedy rule proves
that P+x already occurred as a binary substring.

These sums are distinct because the pre-jump maximum P is nondecreasing
as a function of x. Each sum is strictly between M/2 and 2M, so its
binary length can only be B−1, B or B+1. For a fixed length, each
starting position in the final history yields at most one word.
A positive word cannot start at the initial zero, leaving at most
nB possible positions. Allowing also the at most n integers taken
exactly at a jump gives

    ceil(M/2) ≤ n + 3nB.

In particular M ≤ 8nB. Since 2^(B−1) ≤ M and B ≤ 2^(B/2) for
B ≥ 4, we get B ≤ 2 log₂(16n), which holds for smaller B too.
Thus M ≤ 16n log₂(16n).

## A sufficient event for filling a gap

If the least unused positive integer g satisfies P+g = 2^d, it is
chosen immediately. All previous positive terms are below 2^d and
start with 1, so a run of d zeros after a 1 cannot occur inside a
term or across a boundary. This also handles the first term directly.
For a permanently missing least gap g, the record sequence must
therefore avoid all sufficiently large values 2^d−g. The growth
bound alone does not force any of these records.

## Numerical check

Run from the repository root with

```sh
g++ -std=c++17 -O3 -Wall -Wextra problems/a357449/scan.cpp -o /tmp/a357449
scripts/capped.sh /tmp/a357449 5000000
```

The scanner stores every positive binary substring of length at most
25 by enumerating the set bits of each rolling suffix as possible
starts. It tests 64 candidates together against the used terms and
the substring table shifted by P. It exits with failure if the answer
would exceed the table. The first 76 positive terms matched the
[OEIS table](https://oeis.org/A357449/b357449.txt), and a direct
string implementation agreed on the first 3,000.

| Positive terms | Maximum | Least missing | Record jumps |
| ---: | ---: | ---: | ---: |
| 100,000 | 113,322 | 14,341 | 3,363 |
| 1,000,000 | 1,055,156 | 737,580 | 21,418 |
| 5,000,000 | 5,005,399 | 4,884,733 | 102,792 |

The sufficient event with g > 1 fired only twice. The scan establishes
finite coverage and leaves the full permutation claim open.
