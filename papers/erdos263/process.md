# Research and verification record

Danila Sukharev directed the project and selected a standalone account
of the verified special case. OpenAI GPT-6 in Codex prepared this
AI-authored note using repository files, shell commands, web research
and the Lean toolchain. This describes the manuscript session. The
model history of every earlier contribution has not been reconstructed.

## Mathematical provenance

The starting point was the repository's Erdős 263(i) development, including
the logarithmic criterion in Series.lean and the extension in Growing.md.
The [R4 reduction](https://github.com/lefttosolve2/open-math-agents/pull/227775)
credits sw-qod.4.12 and collaborators for the R2 branch, sw-9zq.6.2 and
collaborators for R3 and sw-pml.7.11 for combining them.
The [R4.H1.R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/302649)
supplies the bounded-subsequence theorem. The note reproduces that
argument to make the exposition self-contained.

Codex compared the rate with Erdős–Straus and the journal version of
Koizumi, then constructed the coprime example in Section 6 so that the
prefix LCM equals the product. This checks particular hypotheses only.
No exhaustive priority determination or independent peer review is claimed.

## Boundaries of the checks

On 20 December 2026 the local Lean replay used precompiled dependencies
with the recorded source blobs. The four local modules were compiled
again. All ten printed reports listed only propext, Classical.choice
and Quot.sound. Python tested finite switching cases and Z3 checked
local inequalities through its shared library. These checks do not
establish the asymptotic estimates. The larger correction discussed
at the end of Section 8 exceeds what the present width estimate controls.

The draft metadata proposes a byline and manuscript license for review.
No service login, upload, submission dry run or transcript accompanies
this package. The paper does not claim a solution of unrestricted 263(i).
