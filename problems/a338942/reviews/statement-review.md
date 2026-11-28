# Source-to-statement self-review

Reviewed against the archived OEIS entry and platform brief, 2026-11-28.
This is the author's semantic review, not an independent reviewer report.

| Source meaning | Lean representation |
| --- | --- |
| Distinct positive terms starting at 1 | `a 0 = 1`, successor positivity and inequality with every prior term |
| a(n) appears in 3*a(n+1) | `Contains (a n) (3*a (n+1))`; direction is preserved |
| Decimal contiguous substring | `(p*10^(d+1)+a)*10^s+r`, with `10^d ≤ a < 10^(d+1)` and `r < 10^s` |
| Usual representation, no leading zeroes | The digit-width bounds exclude zero and leading-zero needles; `p=0` allows an empty leading part |
| Zeroes in the ending digits | The fixed suffix width `s` allows zero padding; `s=0` forces `r=0` |
| Lexicographically earliest | Each successor is the least unused positive valid candidate |
| Conjecture for OEIS n ≥ 222 | Zero-based index n ≥ 221, with `a n = 100*a (n-16)` |
| Infinite sequence exists | Explicit existential conjunct, proved by construction |

Existence is not assumed: the theorem constructs a greedy sequence and asserts
the recurrence for every sequence satisfying the rule. The definitions contain
neither a finite term table nor the conjectured recurrence. The cutoff makes
natural subtraction safe. Greedy minimality plus existence gives the
lexicographically earliest infinite sequence by the first differing index.

Executable cross-checks compare arithmetic substring semantics with ordinary
string containment on 98,901 positive pairs. Lean sample witnesses include
empty leading/trailing parts and zero-padded ending digits. These supplement,
but do not replace, the semantic review above.

The header's first ten terms match the archived OEIS table. Sequence authors
and OEIS CC BY-SA 4.0 attribution are included. The stated cutoff is sharp:
OEIS a(221) = 1650, while 100*a(205) = 1600. The PR draft
explains the arithmetic encoding and distinguishes the finite string-search
cross-check from a formal equivalence theorem.
