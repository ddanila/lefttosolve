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
