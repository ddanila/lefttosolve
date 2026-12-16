# A399521 — forcing a prime power by a translated square

Write T(x,y) for the square-avoiding mex array and a(y) for its least eventual row period, as in [OEIS A399521](https://oeis.org/A399521). The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a399521.lean) asks whether a(n) divides a(n+1) for every n ≥ 64.

## A sufficient four-cell test

Let y = n+1 and M be the least common multiple of a(0), …, a(n). For a prime p dividing a(n), put h = M/p. Look for arbitrarily large x and a side 1 ≤ d ≤ y such that

    T(x,y) = T(x−d,y) = T(x+h,y−d) = T(x+h−d,y−d).

This forces the entire p-part of M to divide B = a(y). Indeed, if the p-adic valuation of B were smaller than that of M, then gcd(B,M) would divide h. There would be a positive multiple t of B congruent to h modulo M. Choose the witness so far out that x−y is in the periodic tails of all rows through y. Translating the first pair by t leaves its colors unchanged. Translating the second pair by t−h also preserves its colors by lower-row periodicity. The result is a monochromatic square of side d ending at (x+t,y), which the mex rule excludes.

Thus a witness for every prime dividing a(n) proves the desired divisibility. The witnesses can use different sides and colors. Their lower row y−d must itself have the full p-part of M, since otherwise h is a period there and the four original cells already give a forbidden square after undoing the shift. In particular, if row n first attains this p-adic valuation, only side 1 can work.

## Finite verification

Run the following from the repository root.

```sh
curl -fsSL https://oeis.org/A399521/b399521.txt -o .oma/a399521.txt
g++ -O3 -Wall -Wextra problems/a399521/shifts.cpp -o .oma/a399521
scripts/capped.sh /usr/bin/time -v .oma/a399521 < .oma/a399521.txt
```

The program treats the published periods as candidates. It computes the recurrence directly until a block of y entries repeats after L = lcm(M, candidate) in the periodic region of the lower rows. The [OEIS certification lemma](https://oeis.org/A399521) then gives repetition forever by induction, since every side is at most y. Row zero is constant. Comparing a whole L-block verifies the candidate shift and rules out the candidate divided by each of its prime factors. This proves minimality because the least period of a periodic tail divides every period.

Each output line gives n, p, x, d and the common color. The certificate repeats at x+kL for every nonnegative k. For example the transition from row 127 to 128 has M = 245760 and witnesses

| p | x | d | color |
|---|---|---|---|
| 2 | 1935244 | 3 | 1 |
| 3 | 1935242 | 3 | 1 |
| 5 | 1935245 | 10 | 1 |

The run verified all periods through row 130 and found all 153 required witnesses for 64 ≤ n ≤ 129. The test at n = 63 found no witness, consistent with the drop from 2048 to 128. Runtime was 13.11 seconds with peak memory 1,538,784 KiB. An independent check of the reported sides confirmed that each lower row carries the full required prime power.

The remaining problem is to prove that these pairs occur indefinitely for every required n and p, or to force divisibility by another argument when a pair is absent. The finite computation gives no uniform existence proof.
