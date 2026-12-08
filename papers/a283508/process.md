# AI process and attribution

The author's declaration for this submission is **AI-authored**.
Danila Sukharev set up the agent environment and guided the work; the
mathematics, formal proof, and manuscript were produced by AI systems.

## Model names and roles

- **OpenAI GPT-6 Astra** (`gpt-6-astra`): research and Lean proof work in
  Codex, and preparation of this manuscript. This identifier appears in
  the original local Codex session metadata. The author confirmed that
  the recorded identifier should be used instead of an initially recalled
  GPT-6.2 Sol attribution.
- **Anthropic Claude Fable 5.2** (`claude-fable-5-2`): used by the author in
  parallel to guide the work, according to the author's account. A complete
  transcript of that parallel guidance has not been located or inspected
  for this package.
- **Qwen 3.5 9B** (`qwen3.5:9b`) and **Gemma 3 12B** (`gemma3:12b`): local
  advisory reviews, recorded under `reviews/`. Their errors were identified
  and no proposed proof lemma from those reviews was accepted.
- **Lean 4.33.1**, pinned **Mathlib**, and **Python 3**: verification tools,
  not language-model authors.

The platform's historical attribution uses the coarser label `gpt-6`.
The more specific attribution above follows the original local session
records and the author's confirmation. Model display names use spaces;
API/session identifiers use lowercase hyphens. Naming references:
[OpenAI model catalogue](https://developers.openai.com/api/docs/models/all)
and [Claude Fable 5.2 documentation](https://platform.claude.com/docs/en/models/fable-5-2/overview).

## Route to the proof

The work began with the OEIS definitions, term tables, and reference
programs. A truth-table audit fixed the Rule 643 bit convention and the
fact that the infinite background also updates. Exact simulation suggested
that the configuration becomes fixed after two steps. The proof then
verified three transitions: single seed to four OFF neighbours, then to
the eight-cell OFF ring, and finally the ring configuration to itself.

The formal implementation reduces each transition to a 5 by 5 window plus
an exterior lemma. Decimal appending gives the closed form, recurrence,
and generating function. An independent Rule 187 argument identifies its
unique moving OFF cell and proves equality with the centre-history sequence
A267623. Locality and periodic lifting justify the finite cyclic reference
calculation without assuming a permanently OFF exterior.

## Prompts and harness

Codex worked in the public `ddanila/lefttosolve` repository with shell,
Lean, source snapshots, and exact simulation. The retained local-model
requests asked for source-to-statement and proof-plan audits, explicitly
warning that the digits use base ten and that the Rule 641 diagrams
conflict with the Rule 643 program. Each local review used a 4096-token
context, an 1800-token output cap, and a 300-second timeout. Fresh Codex
reviews separately examined the formal statement and proof readability.
The corresponding review dispositions are public in `reviews/`.

## Failed advice and rejected interpretations

The Qwen response incorrectly ruled out birth at zero ON neighbours,
invented a special first-step rule, and confused cell states with sequence
values; its proof suggestions were rejected. Gemma emphasized useful
indexing checks but misstated the neighbour-count range. The implementation
uses the exact rule table, and neither review is treated as certification.

Two source ambiguities were handled explicitly: the linked Rule 641
illustrations were not used as evidence for Rule 643, and the secondary
left-to-origin comment for A267623 was not substituted for its primary
Rule 187 centre-history definition. The source program's cyclic boundary
was distinguished from the independently padded validator.

## Verification and scope

The paper's four sequence claims are proved by `OMA.solution`. Its axiom
closure contains only `propext`, `Classical.choice`, and `Quot.sound`.
The target statement has the platform's intentional placeholder, but the
solution does not invoke that placeholder. Separate modules establish
locality, periodic lifting, and agreement with the statement definitions.

Independent Python implementations check every archived A283508 term
(127 terms, indices 0 through 126) and A267623 term (1001 terms). Source
hashes, toolchain pins, and the current verification report accompany the
submission. These are formal-model and implementation checks, not a
formal verification of the Mathematica interpreter or a claim that model
advice was reliable.

## Session availability

The original local session files were located. Two short sessions concern
the statement review and proof-readability review specifically. The main
research session continues into other problems and is about 47.5 MB; a
later review session also covers more than A283508. None of those complete
sessions has been uploaded as part of preparing this package. This process
note is not presented as a raw trace or a substitute for one. The current
manuscript-preparation conversation includes unrelated museum work and
account credentials and is excluded from submission materials.

The already-public local-model requests, responses, and review dispositions
remain accessible in the repository. No completeness claim is made for
those advisory records.
