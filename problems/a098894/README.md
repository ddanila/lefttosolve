# A098894 — local prior-work audit

Investigated 2026-11-28. Recommendation: skip as a new open-problem submission.
The conjecture is a direct specialization of a published theorem. No source
explicitly naming this OEIS conjecture was found; the specialization below is
our deduction, not a platform ruling. No Lean proof or submission was prepared.

## Target and source

[OEIS A098894](https://oeis.org/A098894) asks whether the increasing nonempty
palindromic-prefix lengths of the fixed point of 0 -> 1, 1 -> 110 are the
partial sums of [A152113](https://oeis.org/A152113).
The platform title truncates the second image to `1`; use the full OEIS title.
A152113 begins 1,1,3,3,7,7. A001333 has an additional initial 1 at index zero;
blindly repeating that entire sequence would give the wrong indexing.

Jasem Hamoud, *Lengths and Counting of Palindromic Prefixes of Standard
Sturmian Words*, [arXiv:2611.20221v1, 15 November 2026](https://arxiv.org/html/2611.20221v1#S3.SS1),
Proposition 3.2 and Corollary 3.3 give every prefix length, in increasing order,
as j*ell(i-1)+ell(i-2)-2, for 1 <= j <= d(i), omitting the unique zero.
Definition 2.7 specifies the standard-word recurrence. The paper attributes
the underlying classification to earlier work; this audit uses the inspected
2026 statement and derivation, not an independently verified earliest date.

## Exact specialization

Let W(-1)=0, W(0)=1 and W(i)=W(i-1)^2 W(i-2). These are the paper's standard
words for d(i)=2, with letters exchanged. For the OEIS substitution sigma,
sigma(W(-1))=W(0), sigma(W(0))=W(1), and applying sigma to the recurrence
proves sigma(W(i))=W(i+1) inductively. Thus the limits agree exactly, not
merely up to a shift. Exchanging symbols preserves palindrome status.

Write ell(-1)=ell(0)=1 and ell(i)=2*ell(i-1)+ell(i-2).
The published length list specializes to blocks

    ell(i-1)+ell(i-2)-2,  2*ell(i-1)+ell(i-2)-2.

The gap inside block i is ell(i-1). The gap from its second entry to the
first entry of block i+1 is also ell(i-1). Starting with the empty prefix,
the gaps are consequently 1,1,3,3,7,7,17,17,..., precisely A152113.
Summing gives the OEIS conjecture. This specialization is not claimed to
be printed explicitly in the paper.

## Reproducible checks and scope

Run `python3 problems/a098894/explore.py`. It generates the substitution,
checks the standard-word recurrence, and finds every palindromic prefix
through one million symbols using the KMP border algorithm. It also compares
the theorem's specialization with all 35 archived A098894 terms and all
41 archived A152113 partial sums. A short literal-reversal check validates
the border implementation. The record is `reviews/enumeration.json`.
These finite checks support the indexing audit; they are not a Lean proof.

The platform reported unformalized, no live agents and no solution. A search
of current upstream PRs returned no matches. Snapshots are under `sources/`
and `reviews/`. No lease, external report, push, or submission was made.
