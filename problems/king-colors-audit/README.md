# A233164–A233167 audit

Audited 2026-11-28. Recommendation: do not select this family as untouched
platform work. All four currently return `not_found` from the problem-detail
API, and individual catalog searches return zero items. Individual all-state
PR searches in `lefttosolve2/open-math-agents` also returned no results.
This is absence from the catalog, not an available unformalized task.

| Sequence | Width | Prior-work finding |
| --- | --- | --- |
| A233164 | 4 | Exact literal-count Lean theorem found, including closed form, recurrence and GF. Skip. |
| A233165 | 5 | No exact-ID proof located. Same normalization and edge-difference argument as the existing width-six proof. Low novelty; not currently listed. |
| A233166 | 6 | Exact literal-count Lean theorem found on the repository's current branch. Skip. |
| A233167 | 7 | No exact-ID proof located. Same argument extends to this width. Low novelty; not currently listed. |

## Pinned prior work and limits

- [A233164 Lean source](https://github.com/the-omega-institute/trureturing/blob/4a7117cee792c7d5598d7f4770577d557fb45137/D5/S3/Combinatorics/TraceAvoidingArrays/HardinA233164KingStrip.lean):
  `result` proves the complete conjunction for a literal filtered array count.
  The accompanying [dossier](https://the-omega-institute.github.io/trureturing-mdbook/Problems/hardin233164.html)
  reports an unfinished registration audit. That is a qualification on their
  registration process; this audit does not treat it as a discovered Lean gap.
- [A233166 Lean source](https://github.com/the-omega-institute/trureturing/blob/bbc12482a005129661b9fbed57abe537efc6cc3e/D5/S3/Combinatorics/TraceAvoidingArrays/HardinA233166KingStrip.lean):
  November 20 commit. `result : claim` includes the one-row value, GF,
  all-height formula and recurrence. It proves the signed-lift counting
  bridge and uses XOR edge differences for the four-colour count.
- Both files were read, not built. Their transitive dependencies and axiom
  closures were not independently certified. No third-party Lean files are
  copied into this repository. This is sufficient evidence against treating
  the results as untouched, not a platform acceptance verdict.
- The earlier documentation snapshot omits the width-six file. Checking the
  current source directory was necessary. No width-five or width-seven
  endpoint was found in that directory or exact-ID web searches; this is
  not an exhaustive absence claim.
- Chang and Shrock's [2000 paper](https://arxiv.org/html/cond-mat/0005236v1)
  supplies related labelled strip chromatic polynomials. It does not by
  itself settle the literal first-occurrence normalization. We do not use
  it as evidence of a published exact theorem for widths five and seven.

## Shared mathematical argument

The following is our audit derivation, consistent with the existing width-six
proof, not a claim of a new published theorem. Let n >= 2 and w >= 2.
Map each colour to its complementary pair: {0,7}, {1,6}, {2,5}, {3,4}.
The adjacency condition becomes proper four-colouring of the king grid.
Every 2-by-2 square uses all four pair labels.

Identify those labels with the two-bit XOR group. In a four-coloured square,
opposite edge differences are equal, since the XOR of all four labels is zero.
Thus each horizontal difference depends only on its column boundary, and
each vertical difference only on its row boundary. All are nonzero, and every
horizontal difference differs from every vertical difference. Conversely,
these conditions, with the top-left label, uniquely reconstruct a proper
colouring, including both diagonal exclusions.

There are three nonzero differences. Consequently either all horizontal
differences are equal, or all vertical differences are equal. Counting their
union, including the four choices of top-left label, gives

    L(n,w) = 4 * (3*2^(n-1) + 3*2^(w-1) - 6)
           = 6 * (2^n + 2^w - 4).

All four pairs occur. Permuting their names acts freely, so there are L/24
canonical pair patterns. In each, the first occurrence of a pair must be its
low colour (0,1,2,3 in discovery order); the remaining nw-4 occurrences
have independent binary choices. These are exactly the literal precedence
conditions in OEIS, not an additional quotient. Hence

    a_w(n) = 2^(nw-6) * (2^n + 2^w - 4),  n >= 2.

For w=4,5,6,7 this is precisely each conjectured formula. Its two geometric
rates are b=2^w and 2b, giving

    a_w(n) = 3b*a_w(n-1) - 2b^2*a_w(n-2),  n >= 4.

With a(0)=0, the generating function numerator is

    a(1)*x + (a(2)-3b*a(1))*x^2
           + (a(3)-3b*a(2)+2b^2*a(1))*x^3,

over (1-b*x)(1-2b*x). The one-row cases must be counted separately:
11, 48, 236, 1248. Not all pairs need occur in one row, so blindly dividing
every labelled count by 384 would be wrong there. Boundaries are free,
not periodic; no surjectivity is imposed in the literal definition.

## Reproducible checks

Run `python3 problems/king-colors-audit/check.py` from the repository root.
The standard-library script directly counts literal single rows, counts
four-colour king strips via compatible rows for heights 2–12, and compares
the formulas and recurrences with all 210 b-file terms for each width.
Results are in `reviews/check.json`. These finite checks support the
derivation but are not a Lean proof or a proof of novelty.

OEIS text and b-files are archived under `sources/`, attributed to R. H.
Hardin and Colin Barker through the entries, under OEIS's CC BY-SA 4.0 terms.
Platform detail/search responses are also retained. No lease, statement,
proof submission or watcher was created.
