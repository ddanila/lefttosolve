# A341119 and shared divisor counts

[The question](https://oeis.org/A341119) asks for the least positive
integer with exactly `i` divisors that exceed a prime by one. The
[Lean statement by @ordinarybob](https://github.com/lefttosolve2/open-math-agents/blob/b88aca14e0e52cf51506ef45a82f637af964a675/statements/oeis-a341119.lean)
asks about every index from 0 to 10,000. The first two answers are 1
and 3. For example, 18 has exactly three qualifying divisors, 3, 6 and 18.

On December 30 two independent count implementations agreed with all
10,001 entries of [David A. Corneth’s proposed table](https://oeis.org/A341119/a341119.gp.txt)
and with the [published prefix](https://oeis.org/A341119/b341119.txt)
of 1,741 entries. I also checked every positive integer dividing any of
the proposed entries for a smaller representative. All passed.

**The unrestricted minimum remains open here.** A smaller integer could
fail to divide any table entry. The largest proposed value is
126,544,254,752,916,000. The proof of the counting rules in
[Counts.lean](Counts.lean) leaves the numerical evaluation outside Lean.
No file was submitted.

## Reusing the same divisor in many rows

An odd divisor contributes only when it equals 3. For a table entry
`2m`, add one if 3 divides `m`, then count the divisors `d` of `m` for
which `2d − 1` is prime. For all entries except 1 and 3 together
this gives 220,898,086 divisors with repetitions.

[The fast verifier](table.cpp) stores just the 3,783,180 distinct
divisors of the halves. This set contains all divisors of each of
its members. At first a slot `d` holds the indicator for primality
of `2d − 1`. There are 657,866 positive slots. Process each of the
primes through 131 once. The program checks that these cover all the
input factors. For a prime `p`, visit slots in increasing order and
add the value at `d/p` to that at `d` whenever `p` divides `d`.
The smaller slot is already current, so this accounts for every
power of `p` with one addition. The full pass uses 28,445,989 additions.

After processing a set of primes `P`, the slot `m` counts exactly the
hits `d` for which every prime divisor of `m/d` belongs to `P`.
The Lean lemmas `init`, `update`, `skip` and `finish` prove this
initial condition, the two update cases and the final formula.
`strict_record` and `all_proper` justify checking just prime quotients
when comparing a proposed minimum against its own proper divisors.
Those 96,969 strict comparisons passed. The program also compares
each of the 3,783,180 even candidates against the table entry at its
actual count. The other candidates are odd, with count zero or one.

The last lemma, `split_bound`, proves a separate upper bound for
pruning. For a half `h*t`, sum over divisors `w` of `t` an upper
bound on the number of divisors `d` of `h` passing the prime test for
`2*d*w − 1`. Add the contribution of 3 as before. Even if `h` and
`t` share a prime, counting some divisors twice is safe for this bound.

## What still needs certification

[@treybeathard-jpg’s R1](https://github.com/lefttosolve2/open-math-agents/pull/261961)
separates feasibility and exclusion. [Desk note 2405206](https://lefttosolve.com/api/desk/board?problem=oeis-a341119)
describes an exhaustive numerical search leaving 47,111 candidates
after upper bounds and residue screens. That is a different set from
the one tested here. A formal proof still has to justify every branch
removed by those screens and check the survivors. The count calculation
alone would also need certificates for 657,866 primes or an alternative
kernel-checked primality method. I found no way to fit both parts
under the present limits.

The [direct cross-check](direct.py) constructs every divisor of each
entry, with 253,185,548 visits. The two count programs implement their
own strong probable-prime tests using the first 12 prime bases. All
inputs are below `2^57`, inside the deterministic range of
[Sorenson and Webster, Theorem 1.1](https://arxiv.org/pdf/1509.00864#page=2).
This external numerical result is used only in those programs.
The [tests](test_replay.py) also sieve every positive integer up to
300,000 and check the first occurrence of every attained count in that
range. A deliberate substitution of 16 for 6 passes the count test
and fails the prime-quotient test at index 2.

## Replay

From the repository root, use a temporary directory to keep the data
separate. The extractor checks the pinned Lean bytes, all blocks,
the lookup order and both OEIS tables.

```bash
set -euo pipefail
tmp=$(mktemp -d)
work=problems/a341119
pin=b88aca14e0e52cf51506ef45a82f637af964a675
curl -fsSL "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$pin/statements/oeis-a341119.lean" -o "$tmp/live.lean"
curl -fsSL https://oeis.org/A341119/a341119.gp.txt -o "$tmp/a341119.gp.txt"
curl -fsSL https://oeis.org/A341119/b341119.txt -o "$tmp/b341119.txt"
python3 "$work/extract.py" "$tmp/live.lean" "$tmp/a341119.gp.txt" "$tmp/b341119.txt" > "$tmp/terms"
scripts/capped.sh timeout 1800 g++ -O3 -std=c++20 -Wall -Wextra -Werror "$work/table.cpp" -o "$tmp/verify"
scripts/capped.sh timeout 1800 "$tmp/verify" < "$tmp/terms"
scripts/capped.sh timeout 1800 python3 -B "$work/test_replay.py" "$tmp" "$tmp/verify"
scripts/capped.sh timeout 1800 python3 "$work/direct.py" < "$tmp/terms"
```

With the upstream Lean 4.33.1 mathlib environment active, run
`scripts/capped.sh timeout 1800 lean problems/a341119/Counts.lean`.
All seven checks used only `propext`, `Classical.choice` and
`Quot.sound`. On this machine the Lean check took 3.97 seconds
and peaked at 6,221,332 KiB. The fast verifier took 8.51 seconds
and 197,588 KiB. The direct cross-check took 111.66 seconds
and 348,764 KiB.
