# A045999 binary run-length audit

The platform entry points to a formula in Worrick, Lewis and Shrader,
*A possible formula for the length of BGR sequences*, Graph Theory Notes
of New York XXXVI (1999), p. 25. The accessible OEIS entries reproduce
the rule and data, while the exact conjectured formula still needs the
paper. Exact-title and author searches did not recover the text.
[Run-length rule and bibliography](https://oeis.org/A045998)
[Length data](https://oeis.org/A045999/b045999.txt)

GitHub PR title searches across all states found no matches for
A045998, A045999 or A048522. A045999 was unformalized with zero
live agents and no reported solution. The five settled-elsewhere
registries last inspected at platform commit
`c8e58da45046111fb74d8160ba4790095ee8414e` had no matching IDs
or title term. A bounded local Lean search found no matching proof.

The state is a word. For each maximal run, emit its length modulo two
and its bit. Keep leading zeros for the next iteration. This yields
`01` at index 2, so the length is two even though A045998 displays
the integer 1 there. Download the linked b-file and run `python3 problems/a045999/check.py b045999.txt` to
compare the simulation with all 72 OEIS lengths. It also checks the
observed identity `length(2^p)=3·2^(p−2)+2` for p=4 through 12.
The identity is a local observation. Publication of a statement
requires identifying the referenced conjecture's actual formula.

## Exact growth rule and a candidate digit formula

Every output word is a concatenation of two-bit blocks
`p₁b₁ p₂b₂ … pₘbₘ`, where the `bᵢ` bits alternate.
Between successive `bᵢ` positions there is exactly one
transition, irrespective of the intervening parity bit.
The first pair contributes one additional transition
exactly when its bits differ. Thus the word has
`m + [p₁ ≠ b₁]` runs. Taking another step emits two bits
per run. Consequently every length increment after the
first word is either zero or two, determined exactly
by whether the current word's first two bits differ.
In particular a single step never decreases the length.

The simulator finds the following candidate formula
for an increment at index `n=4m+r≥8`.
It is two precisely if `r∈{0,1}`, `m≠2`, and the binary
expansion of `m+1` does not start with `111`. Otherwise
it is zero. The exceptional paused blocks consist of
`m=2` and intervals `[7·2^j−1,8·2^j−2]` for `j≥0`.
The checker compares every increment through index 8192,
and still matches all 72 published lengths. The
power-of-two formula follows from the candidate rule by
counting the paused blocks: below `m=2^q`, there are
`2^(q−2)` pauses among blocks starting at `m≥2`.

This is an independently inferred digit formula. Proving it
requires controlling the leading two bits under iteration.
The 1999 paper is indexed in the
[Google Books volume record](https://books.google.com/books?id=uP3xAAAAMAAJ),
but its conjectured formula remains unverified against the source.
