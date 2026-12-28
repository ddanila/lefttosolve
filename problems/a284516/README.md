# A284516 admissible continuation

The [statement in PR #149826](https://github.com/lefttosolve2/open-math-agents/pull/149826)
asks for an earliest injective sequence of positive integers starting at 1,
with legal concatenated digits, that contains every intrinsically possible
term. The [OEIS entry](https://oeis.org/A284516/internal) gives examples of
locally consistent choices that prevent any continuation.

## Size review on December 28

The statement PR was still open. The measurements below used a
512 KiB limit. Under the [current checker limit](../../RUNBOOK.md#submission-limits)
a proof can use 1,894,400 bytes. The kernel still needs to verify
the concrete reset certificate.

## A legal infinite sequence exists

Repeat the digit block `1213200300` from the start. In each block the two
1s are at distance 2, the two 2s at distance 3, and the two 3s at distance 4.
Occurrences across adjacent blocks have larger distances. Each zero has an
adjacent zero. All these witnesses lie within the same block, including
at the beginning of the one-sided stream.

Split the first block into `1 | 2 | 13 | 200300`. Following that block,
take one whole block as the next term, two whole blocks as the next, then
three, and continue. All terms are positive and distinct, since their
decimal lengths increase after the two distinct single-digit terms.

## The earliest sequence exists and begins 1, 2, 13

Recursively choose the least next term among prefixes admitting an
infinite admissible continuation. The construction above initializes this
recursion. Its limit is admissible. Positivity and distinctness hold
on each finite prefix. The nearest-copy constraint at digit position
`i` concerns only positions at distance at most 10, so it holds whenever
a chosen prefix covers the whole test window. The least extendible
choice at each boundary gives the earliest sequence.

The witness stream shows that `1,2,13` has an admissible continuation.
The second term cannot be 1 again. After `1,2` the next digit must be 1,
since the initial 1 needs a partner at distance 2. Thus no unused
single-digit term can follow. A third term of 10 would leave an
isolated zero, because the 2 at position 1 needs a partner at position 4
using zero-based positions. A third term of 11 would put adjacent 1s
together, and 12 would place 2s at distance 2. The least extendible
third term is therefore 13.

The construction guarantees an earliest sequence. Showing it chooses
every intrinsically possible integer still requires a coverage argument.

## The proposed statement admits words that cannot be whole terms

In PR #149826, `PossibleTerm` only asks for the decimal word to occur in
a legal stream. The periodic witness above contains `20` at zero-based
position 4. But `20` cannot be a term of any admissible sequence. Its
last digit would be a zero with a nonzero digit on the left and a
nonzero digit on the right, since the next positive term starts with a
nonzero digit. A zero needs another zero at distance 1. This gives a
counterexample to the proposed Lean statement.

A precise repair is to require that the occurrence in `PossibleTerm`
be followed by a nonzero digit. Necessity follows from the term
boundary. For sufficiency, take a legal witness stream with that
boundary. Prepend sufficiently many copies of `1213200300` and at least
ten zeros, then keep the entire witness stream. The zeros separate the
two streams' nonzero digits beyond the radius of the nearest-copy
rule. They form a legal zero run. Start the sequence with `1`, make
the digits up to the beginning of the target word one long second
term starting with `2`, and take the target word as the third term.
If the target is 1, it already occurs as the initial term. Otherwise
choose the prepended prefix long enough that the second term is
different from the target.

The suffix starts with a nonzero digit. If it has only finitely many
nonzero digits, keep at least ten trailing zeros after the last and
restart the periodic block. With infinitely many nonzero digits
available, split at nonzero positions sufficiently far apart that
the remaining term lengths strictly increase and exceed all three
initial lengths. This preserves legality and injectivity. Thus the
repaired local criterion characterizes terms possible in some
admissible sequence. Coverage by the earliest sequence remains open.

The published b-file through index 10,001 contains no term ending in
a single zero preceded by a nonzero digit.

The [statement patch](statement-correction.patch) applies with
`git apply --unidiff-zero` to the statement in PR #149826 at head
`f6aa14a14ff2256faaa61c62ffcc3dce5a1fbc9d`. The original file's
Git blob is `14caf57089ee5ae41f777f13a1c76f7072a49a44`.
Lean 4.33.1 elaborated the patched statement and checked the local
obstruction: a zero between two nonzero digits contradicts
`LegalDigits`. The coverage theorem keeps its proof placeholder.

## Extendibility can be tested using digit context alone

For a finite prefix of distinct positive terms starting at 1, an
admissible continuation exists exactly when its concatenated digits
have a legal infinite continuation whose first new digit is nonzero.
The forward implication follows from the next term boundary. For the
reverse implication, if the continuation is eventually all zeros,
keep at least ten zeros after the last nonzero digit and append the
periodic block above. The first new digit is preserved. Now split
the continuation at nonzero digits sufficiently far apart that the
new term lengths strictly increase and exceed the longest used term.
This gives a fresh positive term at every step.

This yields a finite decision procedure for the digit part of each
greedy choice. While digits are appended, keep the last 20 digits,
with a left-boundary marker for the initial short windows. When a
window of radius 10 is complete, test its center for the required
nearest-copy distance. Once the candidate term has been read, the
first outgoing digit must be nonzero. From there an infinite legal
continuation exists exactly when the context graph can reach a
directed cycle. The used-term set is needed to reject candidates that
have already occurred, but it does not enter the continuation test.

A boundary after at least ten zeros admits every unused term with
a one-sided legal witness starting at its first digit and followed
by a nonzero digit. Splicing leaves no previous nonzero digits
within ten positions of the witness. The one-sided hypothesis is
needed because removing a general witness's left context could
remove a required copy. If these boundaries recur
infinitely, each such term must eventually be chosen, since only
finitely many smaller unused terms can preempt it.

In the published b-file through index 10,001, the longest trailing zero
run at a term boundary has length five, reached at index 8,617 by
600000. It gives no evidence that the ten-zero boundary recurs.

## Exact prefix verification

Run `python3 check_prefix.py b284516.txt` with the
[OEIS b-file](https://oeis.org/A284516/b284516.txt). The checker
reproduces all 10,001 published terms, including 1000 at index 353
and 314136 at index 2713. It visits candidates by decimal length
and digit order, skipping every number with a shared illegal
prefix. A depth-first search checks whether the surviving digit
contexts can reach a cycle. On 100 sampled contexts, the ordered
candidate lists matched exhaustive integer enumeration through
1,000. An independent checker that rescanned full digit prefixes
also agreed on 1,000 sampled digit transitions.

## Possible terms that the published prefix has not selected

The periodic witness gives whole-term occurrences of `200300`,
`213200`, and `300121` starting at positions 4, 1, and 7 respectively
in the repeated block. Each word ends immediately before a nonzero
digit. None appears in the verified 10,001-term prefix.

For each unused target, the checker can test its compatibility at a
boundary by appending its digits to the current context and checking
for an admissible continuation. Results for indices 2 through 10,001:

| Target | Locally legal at the boundary | Admits a continuation | First preemption |
| --- | ---: | ---: | --- |
| 200300 | 191 | 170 | Index 4 chose 24 |
| 213200 | 335 | 311 | Index 2 chose 2 |
| 300121 | 133 | 110 | Index 18 chose 21 |

Every compatible boundary that passes over an unused target consumes
a distinct smaller term. Thus a target that remains unused can have
only finitely many compatible boundaries. In particular every term
admitted by a context that occurs infinitely often at term boundaries
will occur. The three examples are already compatible in many
contexts, so their absence within the published prefix comes from
smaller choices rather than a complete lack of compatible boundaries.

## Exact extension through index 20,000

Run `python3 check_prefix.py b284516.txt --extend-to 20000`. The
checker verifies the supplied prefix, then prints additional terms
as index and value pairs. It searches below `10^18` at each step
and reports an error if the range contains no candidate. Every
returned minimum is exact since all smaller candidates are checked.

Two previously unselected examples occur in the extension:
`213200` at index 11,831 and `200300` at index 19,168.
`300121` is still absent through index 20,000. The last generated
term is `946300`. The output for indices 10,002 through 20,000,
formatted as index, one space, term, and newline, has SHA-256
`6ad8e24689964a91222012b1dcac7ba7f4dc626b565f386aed114c5b62c90355`.

Extending the same search to index 40,000 found `300121` at index
34,831. The last generated term is `932005`. The output for indices
20,001 through 40,000 has SHA-256
`128d8f1f94d8385d5fbc2769980826ca9585ca250dc655e12ceb2f981a00278f`.
Thus all three possible terms singled out in the published-prefix
audit have now appeared.

## Recurrence is closed under reachable term boundaries

Call a digit context recurrent if it occurs at infinitely many term
boundaries of the earliest sequence. At least one full 20-digit
context is recurrent by finiteness. Fix one such context `A`.
The digits between two visits give a nonempty return path from
`A` to itself starting with a nonzero digit.

Suppose a legal digit path leads from `A` to a context `B` that
admits a legal infinite continuation beginning with a nonzero
digit. Repeat the return path arbitrarily many times, then take
the path to `B`. This yields infinitely many distinct candidate
terms admitted at `A`. Every one eventually occurs because `A`
recurs and only finitely many smaller terms can preempt any fixed
candidate. For candidates of length at least 20, the last 20
digits determine the resulting context `B` wherever the
candidate is selected. Therefore `B` is recurrent as well.

It now suffices to show that some recurrent context can reach the
all-zero context. The latter admits a nonzero continuation via
the periodic witness above. For any possible target, start its
legal witness stream there and stop just before the target.
This reaches a context admitting the target as a term. The
recurrence argument makes that context recurrent, so the target
eventually occurs.

A bounded graph search found a path to the all-zero context from
every boundary in the exact 40,000-term prefix. The search used
`successors` from the checker, explored zero edges first, and
reused previously verified paths. It used a 10,000-visited-state
cap per boundary and reached a known path in every case. The
finite run leaves open whether the same reachability holds for a
context that recurs infinitely.

## A smaller state for the reset search

For each digit `d`, retain only its most recent occurrence if its
distance to the next position is at most `d+1`. Record that distance
and whether the occurrence still needs a right-hand copy. An earlier
occurrence of the same digit cannot carry a pending obligation:
either the most recent copy met its deadline or the deadline
would already have failed. A discarded occurrence is too far
away to constrain any new digit.

A digit is forced when its pending deadline reaches the next
position. Otherwise a digit can be appended provided its previous
copy is absent or exactly `d+1` positions away. In the exact-distance
case the new digit already has a partner. In the absent case it
creates a new deadline. Ages of all other retained digits advance
by one and expire beyond their maximum distance. This state
preserves the full set of legal transitions.

All 400,000 single-digit transitions at the first 40,000 term
boundaries agreed with the 20-digit checker, including rejected
transitions. The 39,998 distinct suffix contexts collapsed to
38,587 states. Completing only the currently pending nonzero
copies and filling all other positions with zeros gave a direct
reset at 20,989 of the 40,000 boundaries. The remaining cases
require a different path, so this direct construction does not
by itself prove universal reset reachability.

## Exhaustive reset check and coverage of the corrected domain

Every context on the earliest sequence is reachable from the all-zero
context. Prepending twenty zeros to its legal digit stream preserves
legality: the first digit is 1, all prepended zeros have an adjacent
zero, and the added zeros cannot affect the distance test of a
nonzero digit. A zero in the original stream has distance at least
two from the prepended zeros.

The [complete graph verifier](check_reset.cpp) starts at the all-zero
context and enumerates every reachable compressed state and every
legal edge. A reverse traversal marks exactly the states that can
return to all zeros. The complement is closed under successors,
so repeatedly removing sinks leaves precisely the states in that
complement that can reach a directed cycle.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror check_reset.cpp -o check_reset
./check_reset
```

The check completed with 7,828,624 reachable states and 14,643,537
edges. Of these, 2,703,421 states can return to all zeros and the
other 5,125,203 were removed as dead ends. There are zero reachable
states with infinite continuations that cannot reset. The verifier
returns failure if its state cap is hit or any such state remains.
The capped run took 5.69 seconds and peaked at 565,716 KiB RSS.

In particular, a recurrent context of the earliest sequence can
reset. Closure under reachable boundaries then proves that every
possible whole term, in the corrected sense above, occurs in the
earliest sequence. This is a computer-assisted proof using the
exhaustive C++ check. The Lean kernel has checked the statement
repair and the isolated-zero obstruction. The graph check and
recurrence argument still need a Lean proof for platform submission,
and PR #149826 still contains the original word-only domain.

## Bounded reset criterion for certification

The reverse traversal gives shortest reset distances. Sink removal
gives the maximum length of a legal path from each dead state, by
taking one plus the largest successor value, with zero at a sink.
The largest shortest reset is **25 digits**, and the largest dead
path has **9 edges**. Thus a sufficient finite theorem for the Lean
development is that every state reachable from all zeros with a
legal ten-digit continuation has a reset path of length at most
25. A recurrent context automatically supplies the ten digits.
This avoids representing infinite continuation in the finite
certificate.

The capped verifier with both measurements took 5.82 seconds and
peaked at 596,760 KiB RSS. The C++ result sizes the certification
task. It does not measure kernel time or establish that a Lean
checker fits the platform limits.

## Certificate size measurements

Running `check_reset --measure-diagrams` builds reduced ordered
binary decision diagrams for the reachable-state set. Grouping
each digit's age with its pending bit and testing larger digits
first gives **35,715 internal nodes**. Testing the smaller digits
first takes 120,114 nodes. Keeping all pending bits together in
the original packed order takes 414,923.

For the smallest diagram, a node needs six bits for its tested
bit and sixteen bits for each child identifier. A five-byte
encoding therefore takes 178,575 bytes before text encoding.
This is small enough to investigate a single-file reachable-set
certificate. Separate diagrams for the returning and dead
partitions take 206,170 and 215,709 nodes in that same order, so
embedding both as plain fixed-width tables would exceed the
checker file limit. A symbolic Lean check of the bounded reset
criterion is still needed.

## Symbolic verification without partition tables

Run `check_reset --symbolic` to verify the bounded reset criterion
with a layered decision diagram whose variables are whole digit
fields. The starting reachable set uses 5,110 rows, each with at
most 21 child identifiers. Two bytes per child suffice for the
starting diagram, giving an upper bound of 214,620 bytes before
text encoding.

For a fixed appended digit, each input field either rejects the
transition or independently determines its output field. The
verifier computes a predecessor diagram by substituting those
field maps, then takes the union over the ten appended digits.
It checks that the starting diagram contains all zeros and that
no state it contains has an edge outside it. Ten predecessor
rounds compute states with a legal ten-digit path. Twenty-five
rounds from all zeros compute states that can reset within that
bound. The final set difference is empty.

The symbolic C++ run passed, producing 707,567 diagram nodes
across the intermediate operations. Only the starting diagram
would need to be embedded as certificate data. A Lean
implementation and its resource measurements are still pending.

## Certificate export and replay

```sh
./check_reset --export-certificate reachable.bin
./check_reset --check-certificate reachable.bin
```

The first command builds the graph and writes the starting layered
diagram. The second runs the symbolic check from that file without
reconstructing the graph. The binary format uses little-endian
16-bit words. Each of the ten layers, in increasing digit order,
starts with its row count. A row for digit `d` has `2d+3` children.
Child zero means the empty set, and positive children index
the preceding layer, except at the bottom where 1 is the true
terminal. One final word gives the root at layer 9.

The generated file is 128,830 bytes and has SHA-256
`367a0bc2b6d458975f056f05c64579d11a4d419e977ed1a644eab3979f2fbf88`.
It would occupy 171,776 bytes in Base64 before surrounding Lean
source. The replay passed in 4.34 seconds at 158,044 KiB RSS.
The reader rejected both a truncated file and a file with trailing
data. The C++ replay leaves the kernel implementation outstanding.

[ResetCriterion.lean](ResetCriterion.lean) verifies the logical step
after the finite set inclusion is certified. It identifies the
ten predecessor rounds with paths of length ten, shows that each
state in the reset set has a path within the corresponding bound,
and lifts the inclusion to every position of an infinite legal
walk. Lean 4.33.1 checked the file with no placeholders. The axioms
reported for the final theorem were `propext` and `Quot.sound`.
This file assumes the finite set inclusion. Certifying that
inclusion from the diagram and connecting the walk to the decimal
statement remain outstanding.

[DiagramPreimage.lean](DiagramPreimage.lean) checks the semantics
of predecessor substitution for a fixed choice of appended digit.
At each layer a field map either rejects the move or selects a child
of the target diagram. Lean proves that the resulting diagram accepts
exactly those input states whose componentwise move produces an
accepted target. Lean 4.33.1 checked the proof with no placeholders.
The axioms reported were `propext` and `Quot.sound`. This is the tree
semantics of the operation. The shared-node representation and the
concrete field maps still need a checked correspondence.

The same Lean file now proves that pointwise Boolean combination
implements the diagram set operations. It also proves that the
union of predecessor diagrams for a list of choices accepts a
state exactly when some choice leads to an accepted target.
Lean 4.33.1 checked these theorems with only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

The Lean file also reads the exported certificate's ten layers and
proves that direct row lookup agrees with expanding the shared
diagram into a tree. A local Lean evaluation decoded the actual
5,110-row certificate with root 1 and rejected both truncation and
trailing bytes. Lean 4.33.1 checked the lookup equivalence using
only `propext`, `Classical.choice`, and `Quot.sound`. The decoder
evaluation checks the binary format. It does not certify the
finite set inclusion in the kernel.

The Lean model now defines the ten concrete digit choices, including
cooldown, pending deadlines, expiration, and pairing. A local
evaluation compared all 1,200 field transitions against the rules
used by the C++ verifier. It also checked that the decoded
certificate accepts the all-zero context. These checks cover the
field encoding. Showing that the model exactly tracks a legal
decimal stream and checking the full diagram inclusion in the
kernel remain separate tasks.

The Lean file now contains an executable symbolic replay, including
memoized predecessor substitution and set operations on shared rows.
It elaborates with Lean 4.33.1. Local smoke tests rejected both an
empty file and a well-formed singleton containing only the all-zero
state, which fails closure. The full replay passed in 17.86 seconds with 216,744 KiB peak RSS when compiled to a native executable with Lean 4.33.1. The slower interpreter runs were stopped after the compiled replay passed.
The executable still needs a proof that its shared operations implement
the tree semantics, and a kernel-checked evaluation of the result.

To reproduce the compiled replay, copy `DiagramPreimage.lean` to
`Replay.lean` and append this driver:

```lean
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected certificate path")
  let bytes ← IO.FS.readBinFile path
  unless DiagramPreimage.Replay.check bytes do
    throw (IO.userError "symbolic replay failed")
  IO.println "Lean replay passed"
```

With Lean 4.33.1 and the exported certificate, run:

```sh
lean --c=Replay.c Replay.lean
leanc -O3 -o Replay Replay.c
./Replay reachable.bin
```

The replay uses only `Std` at build time. Its success is an executable
test of the Lean implementation. Kernel certification remains a
separate requirement.

[GreedyRecurrence.lean](GreedyRecurrence.lean) checks the global
coverage argument independently of the certificate representation.
An infinite sequence of boundaries in a finite context space has
a recurrent context. A fixed eligible value must occur if its
context recurs, and infinitely many eligible values with a common
destination make that destination recurrent. The final theorem
chains those facts through the reset context to every target.
Lean 4.33.1 checked the file with no placeholders and reported
only the standard axioms. The concrete hypotheses about decimal
words and their destinations still need to be discharged.

[DecimalPumping.lean](DecimalPumping.lean) checks the loop construction.
Given a nonzero-leading decimal word that returns to the source
context and a tail reaching a destination, repeating the loop before
the tail gives infinitely many distinct numeric values, all reaching
that destination. The theorem allows any minimum decimal length.
Lean 4.33.1 checked the result with only the standard axioms.
What remains on this side is relating the concrete stream contexts
and continuation predicate to the generic digit-step function.

The same Lean file now proves the destination independence needed
by the recurrence argument. Whenever a word of at least the context
window size is accepted, the resulting context is its own last
digits, regardless of earlier digits. The loop construction thus
supplies infinitely many values that reach a chosen destination
from the source and end there at any other context that accepts
them. Lean 4.33.1 checked this for any window size and any local
validity test. The decimal legality test itself remains to be
connected to the compressed certificate fields.

[LocalDigits.lean](LocalDigits.lean) connects the statement's
`IsLeast` nearest-copy rule to the local transition test. It proves
that the infinite rule is equivalent to checking each newly read
digit for too-close copies and verifying every deadline that falls
at that position. A second theorem shows that the current digit and
the twenty preceding positions suffice when earlier digits are
decimal. Lean 4.33.1 checked both theorems with no placeholders.
The correspondence between this local predicate and the packed
digit-field transitions remains to be verified.

The local legality file now proves that, after a legal prefix, the
check can use only the latest relevant copy of each digit. Any
earlier copy whose deadline falls now must be the latest one:
otherwise its successor copy would have violated the minimum
distance. The equivalent test checks the selected digit's age
and requires a left partner for every unselected digit due now.
Lean 4.33.1 checked the equivalence with only the standard axioms.
The next correspondence is that the packed field updates preserve
those ages and partner flags as the stream advances.

The age update now has a Lean proof. Appending a digit sets that
digit's age to one. Each other age increments while the copy remains
within its deadline window and drops to zero when it expires. On a
legal append, the new copy has a left partner exactly when its previous
copy was due. Lean 4.33.1 checked these facts with only the standard
axioms. The packed transition still needs to be shown to implement
these updates.

[DiagramPreimage.lean](DiagramPreimage.lean) now proves the packed
field's selected and unselected cases in terms of an explicit age and
pending flag. The unselected case rejects an expiring copy whose flag
is still pending, preserves the flag for a retained copy, and clears an
expired paired copy. The local digit model also proves that retaining
a copy preserves its left-partner status, and that a selected copy
gets a left partner exactly when the previous copy was due. Lean
4.33.1 checked these lemmas with only the standard axioms. The next
step is to lift this correspondence to a whole context and connect
the resulting transition to the certificate replay.

The layered tuple now has a pointwise move theorem. A whole-context
move returns a specified tuple exactly when each field returns its
specified value. For the ten decimal fields, the move succeeds
exactly when the selected digit clears its cooldown and no
unselected due copy still needs a partner. Lean 4.33.1 checked
both results with only the standard axioms.

[PackedPrefix.lean](PackedPrefix.lean) connects the whole packed move
to the stream. At a checked prefix, a decimal append succeeds exactly
when its local nearest-copy check holds. When it succeeds, it returns
the packed context of the extended prefix. Both theorems were checked
with Lean 4.33.1 and only the standard axioms. The file imports
`DiagramPreimage` and `LocalDigits`; build their Lean object files and
put them on Lean's module search path before checking it.

The executable replay now has Lean proofs for its union,
intersection, and difference shortcuts, including the terminal
layer. It also proves that reference zero always denotes the empty
set and that retaining the child pointers of all old valid references
preserves their meaning when the tables grow. Lean 4.33.1 checked
these lemmas with only the standard axioms. The interning operation
and memoized recursion still need to be shown to preserve these
table invariants.

The row interner now has a checked execution equation. It leaves
every existing row intact and, for a nonzero row, returns a positive
reference that reads back the requested row whenever index hits are
sound. Lean 4.33.1 checked these theorems with only the standard
axioms. The index invariant still needs proofs for initialization
and preservation before it can support the memoized recursion.

Interning preserves sound index lookups. A hit on a newly inserted
key points to the appended row, and hits on old keys still point
to their original rows. It also preserves the number of layers
and leaves the memo table unchanged. Lean 4.33.1 checked these
facts with only standard axioms. Index initialization and the
soundness of memoized recursion remain to be verified.

The initial row index is now built by a fold over valid row positions
in ascending order. Lean proves every lookup hit points to a row
with the matching contents. Together with the interning invariant,
this establishes index soundness from initialization through each
insertion. The native Lean replay passed on the full certificate
in 15.51 seconds with 217,196 KiB peak RSS. The soundness proof
for memoized diagram operations remains open.

Interning now has a pointwise child lookup theorem, including for
all-zero rows represented by reference zero. It also preserves
child lookups at every old valid reference, keeps those references
in bounds, and returns an in-bounds reference at the updated
layer. Lean 4.33.1 checked these facts with only standard axioms.

Interning preserves closure under child lookup when every pointer in
the input row is valid at the preceding layer. It also preserves
the evaluation of old references and evaluates the new reference
by selecting the input row's child in the original tables. Lean
4.33.1 checked these results with only the standard axioms.

The memo invariant now tracks valid input and output references
and the meaning of each cached result. Lean proves an empty memo
satisfies this invariant, inserting a correct result preserves it,
and interning preserves cached meanings for both set operations
and digit predecessors. These proofs use only standard axioms.
The recursive operations still need to establish the invariant
for each newly computed result.

The row-building invariant now tracks each accumulated child's
validity and meaning. Lean proves that an append preserves the
earlier children even when its recursive call grows the tables,
and that interning a complete row gives the prescribed parent
evaluation. Both results use only standard axioms. The executable
loops still need to be shown to maintain this invariant.

Both executable diagram operations now use the same ascending
child loop. Lean proves that if each child step preserves the
store invariant and returns a valid child with the prescribed
meaning, the loop produces a complete matching row and preserves
the store invariant. The updated compiled replay passed on the
full certificate in 11.88 seconds with 217,540 KiB peak RSS.
The recursive proofs still need to discharge the child-step
hypothesis for each operation.

For union, intersection, and difference, Lean now verifies the child
loop under the induction hypothesis for the preceding depth. It
proves that each lookup still finds the original operand's child
even after previous calls have grown the tables. The completed
row implements the two operands' pointwise operation. The proof
uses only standard axioms. The full recursion still needs to
join this loop proof with the shortcut, memo, and interning cases.

The recursive set operations and their top-level `apply` entry
point now have Lean soundness theorems. They preserve the store
invariants and old references and return a valid result with the
pointwise meaning of union, intersection, or difference. The
proof covers shortcuts, memo hits, and fresh rows. The compiled
certificate replay passed after the change in 11.75 seconds with
217,640 KiB peak RSS. The digit-predecessor recursion remains to
be proved.

The recursive digit-predecessor operation now has a Lean soundness
theorem. It returns a valid diagram accepting exactly the states
whose selected digit move succeeds and enters the input diagram.
The proof covers rejected fields, memo hits, and fresh rows, and
preserves the store invariants and earlier references. The full
compiled replay passed in 12.10 seconds with 217,892 KiB peak RSS.
The union across digits and the outer verifier still need proofs.

The predecessor union is now proved sound for any list of chosen
digits, including the executable pass over all ten. Its result
accepts exactly when some selected move reaches the target,
and it preserves old references and the store invariants. The
compiled replay passed in 11.93 seconds with 217,604 KiB peak RSS.
An earlier capped elaboration of the same proof with a million
heartbeats was killed (exit 137, peak RSS unavailable). Making
the recursive operations locally irreducible avoided the eager
unfolding and let the proof pass at the default heartbeat limit.
The outer verifier still needs a soundness proof.

The verifier builds its two initial diagrams with a common recursive
constructor. Lean proves the universal diagram accepts every packed
context and the reset diagram accepts exactly the all-zero-stream
context. Both constructions preserve valid references and the store
invariants. The full compiled replay passed in 12.27 seconds with
215,672 KiB peak RSS. The closure and bounded-reachability tests
still need to be connected to the reset criterion.

The verifier now exposes the initial membership and closure checks
as one operation. Lean proves the component implications: a zero
difference implies inclusion, a zero intersection excludes common
members, and a move into a target is accepted by its predecessor
diagram. The compiled replay passed in 12.09 seconds with 215,936
KiB peak RSS. The combined soundness theorem for these two checks
hit the kernel heartbeat limit and still needs verification.

Lean now proves the semantic conclusions of the first two checks.
An empty reset difference puts the reset context in the reachable
diagram. An empty intersection with predecessors of the complement
makes the reachable diagram closed under every legal digit move.
These proofs use only standard axioms and take the soundness of the
individual diagram results as hypotheses. Connecting them to the
concrete verifier run still requires a checked composition proof.

Both bounded loops now use the same domain-restricted predecessor
operation. Lean proves its Boolean specification is equivalent to
domain membership and a legal move into the target, and proves
that sound predecessor and intersection results compose to that
specification. The full compiled replay passed in 12.30 seconds
with 215,892 KiB peak RSS. The concrete wrapper soundness and the
initial verifier composition still hit kernel heartbeat limits.

Both composition proofs now pass in Lean. Generalizing each
intermediate execution result before composing its soundness theorem
keeps the kernel from unfolding the recursive diagram operations.
Passing the initial executable checks establishes reset membership,
closure under legal moves, and a valid singleton reset reference.
The executable predecessor step also has its pointwise soundness
theorem. The full Lean file checked in 7.04 seconds with 913,756 KiB
peak RSS and only standard axioms for both theorems. The remaining
outer proof is the bounded iteration and final inclusion test.

The two bounded passes now share a verified iteration. The live
pass takes domain-restricted predecessors exactly ten times. The
reset pass takes a predecessor union twenty-five times, keeping
states already in the reset set. Lean proves every level matches
the corresponding inductive predicate and preserves the store
invariants. The full compiled replay passed in 12.00 seconds
with 217,760 KiB peak RSS. The full verifier proof still needs
to combine these results with the final difference check.

The outer verifier now has a Lean soundness theorem. Given a valid
root and an initialized store satisfying the diagram invariants,
a successful run implies reset membership, closure under digit
moves, and inclusion of the ten-step live set in the twenty-five-step
reset set. Lean checked the theorem with only standard axioms.
The full compiled replay passed in 11.97 seconds with 217,840 KiB
peak RSS. The top-level byte checker still needs a proof that a
successful decode supplies the required store invariants.

The top-level byte checker now has a Lean soundness theorem.
After decoding it checks the layer count, root bound, and child
bounds directly on the tables. Acceptance then implies the
reset criterion for the decoded root. Lean checked the theorem
with only standard axioms. The compiled checker accepted the
full certificate in 11.89 seconds with 218,040 KiB peak RSS and
rejected both truncated and trailing-byte inputs. Kernel evaluation
of the concrete certificate and the final link to greedy coverage
remain to be checked.

[CertificateReset.lean](CertificateReset.lean) connects the byte
checker to the general reset criterion. If the checker accepts,
every position on an infinite legal walk from the reset context has
a word of at most twenty-five decimal digits that returns it there.
Lean 4.33.1 checked the result with only standard axioms. The module
imports `DiagramPreimage` and `ResetCriterion`; build their object
files and add them to Lean's module search path before checking it.

[StreamReset.lean](StreamReset.lean) connects the bounded reset theorem
to legal decimal streams. Ten trailing zeros force the packed reset
context at a boundary. If the certificate is accepted, every later
boundary on that legal stream admits a packed reset word of at most
twenty-five digits. Lean checked the result with only standard axioms.
The module imports `CertificateReset` and `PackedPrefix`.

Prepending at least two zeros preserves the nearest-copy rule for
any legal stream. Every added zero has an adjacent zero and every
original witness shifts by the padding length. The certificate
theorem therefore applies at every boundary of the stream with
ten leading zeros, including its original starting boundary.
Lean checked both statements with only standard axioms.

For any finite segment appended to a checked prefix, the packed
automaton accepts exactly when all local checks of the extended
prefix pass. Lean also verifies that the accepted result is the
packed context at the new boundary. These two segment lemmas use
only standard axioms.

The packed context at a boundary depends only on the prefix before
that boundary. Lean proves that agreement on the prefix preserves
the latest-copy age and pending flag of each digit. This lets a
candidate continuation or reset word replace later digits while
keeping the same starting context.

An accepted packed word can now be spliced into any checked prefix.
The extended prefix passes every local check and realizes the
automaton's output context. When the word reaches reset, the all-zero
tail remains legal forever, giving an infinite nearest-copy witness.
Lean checked both splicing results with only standard axioms.

Every finite segment after a reset boundary on an infinite legal
stream can be followed by a reset word of at most twenty-five digits,
assuming certificate acceptance. Lean proves that the segment can
also be copied into any checked prefix with the same packed context,
preserving the preceding digits and giving a legal infinite tail.

Lean now verifies the paths used for pumping. From reset, reading
a legal witness prefix reaches its packed context. Assuming
certificate acceptance, a boundary on another legal stream can
reach that context via reset in at most twenty-five digits plus
the witness prefix length. Two equal contexts on a legal stream
give a nonzero-leading loop when the intervening segment begins
with a nonzero digit. At reset, `2002000` is an explicit such loop.

[PackedPumping.lean](PackedPumping.lean) connects decimal pumping
to the concrete packed moves. It gives infinitely many distinct
values of any minimum length from reset to any padded legal witness
boundary. Assuming certificate acceptance, it also gives infinitely
many such values from a repeated term-boundary context to reset.
Lean checked these results with only standard axioms. The next
coverage step is to show that a sufficiently long word has the same
destination from every context that accepts it.

The packed context depends only on the last twenty available
digits, even at boundaries in streams of different lengths.
Consequently, a word of at least twenty digits that is accepted
at two checked prefixes reaches exactly the same packed context
at both. Lean verified the suffix and destination theorems
with only standard axioms.

The long-word destination theorem now applies directly to the
decimal digits of a numeric term. A successful numeric run
determines a word over the packed alphabet. If the term occurs
in a checked stream, it ends at the same context as any other
checked prefix accepting those digits, provided its length is
at least twenty. Lean also verifies finiteness of the packed
context type for the recurrence argument.

The splicing proof now preserves a nonzero digit immediately after
the inserted word, as required for a whole term. At reset, the
explicit loop supplies that next digit. At a legal witness boundary
with a nonzero next digit, the witness supplies that digit and the
certificate provides a route back to reset afterward. Lean checked
both constructions with only standard axioms.

[TermTail.lean](TermTail.lean) verifies the splitting of a decimal
tail with arbitrarily late nonzero digits. Starting at a nonzero
digit, it chooses nonzero cut positions so that the resulting
positive terms are distinct and all their lengths exceed any
specified bound. Lean checks that their decimal expansions recover
the exact stream intervals. The remaining continuation step is
to restart the explicit loop after a finite route to reset, supplying
the arbitrarily late nonzero digits required here.

Repeating `2002000` after a reset boundary preserves all preceding
digits and yields a legal stream with arbitrarily late nonzero
digits. The whole-word constructions now use that periodic tail,
so their continuations satisfy the nonzero-position hypothesis
in the distinct-term splitting theorem. Lean verified both the
periodic extension and the strengthened whole-word results.

[AdmissibleTail.lean](AdmissibleTail.lean) connects digit continuations
to admissible term sequences. A finite prefix of distinct positive
terms starting at one can be completed whenever its legal digit
witness has a nonzero next digit and arbitrarily late nonzero
digits. The new terms can all be longer than every prefix term,
and their boundaries recover the original digit witness. Lean
checked the completion theorem with only standard axioms.

Lean proves that removing a leading zero block preserves legality
when the first retained digit is nonzero. It also verifies candidate
replacement at any term boundary after the initial one. An unused
positive candidate with a compatible legal witness, a nonzero
following digit, and arbitrarily late nonzero digits extends to an
admissible sequence agreeing with the earlier terms.

The packed candidate replacement theorem now connects finite
automaton runs directly to admissible term sequences. If the
candidate's decimal word is accepted and its destination has a
nonzero-leading route to reset, a fresh positive candidate can
replace the next term after the initial one. The proof removes the
ten zero padding digits and preserves all earlier terms. Lean
checked the theorem with only standard axioms.

[PackedCoverage.lean](PackedCoverage.lean) connects the earliest
sequence's lexicographic condition to the packed greedy rule after
the initial term. It proves that each actual term follows its
recorded run and that infinitely many long accepted values with a
nonzero-leading route from their common destination yield the
`ManyTerms` hypothesis used for recurrence. Lean checked these
bridges with only standard axioms.

The corrected-domain coverage theorem now passes in Lean,
conditional on certificate acceptance and an earliest admissible
sequence. Repeated term boundaries supply infinitely many candidates
that reach reset. Pumping at reset then makes each possible term's
witness boundary recur, where the greedy rule forces the term to
appear. The initial value one is covered directly. The remaining
proof obligations are existence of an earliest admissible sequence
and kernel evaluation of the concrete certificate.

Lean now proves that at least one admissible sequence exists.
The explicit digit seed `121320030000` runs from reset back
to reset. Repeating the reset loop afterward provides infinitely
many nonzero cut positions. Removing the leading padding and
splitting after the initial term one gives the required witness.
The next existence step is the limit of least extendible choices.

The earliest admissible sequence now exists by a checked
least-choice construction. Every finite chosen prefix has an
admissible extension. Positivity, injectivity, and the local digit
checks therefore hold for the limit, whose digit stream is obtained
from the concatenation boundaries. The theorem
`PackedCoverage.corrected_main_of_check` now proves the full
corrected conclusion conditional only on certificate acceptance.
Lean checked it with only standard axioms.

The conditional proof also checks as a single Lean file using the
definitions from the corrected statement. In dependency order,
concatenate DiagramPreimage, ResetCriterion, LocalDigits, PackedPrefix,
CertificateReset, StreamReset, DecimalPumping, PackedPumping, TermTail,
AdmissibleTail, GreedyRecurrence, and PackedCoverage. Remove their import
lines and DiagramPreimage's local natural-number notation. Prepend
imports for `Mathlib.Data.Nat.Dist`, `Mathlib.Data.Nat.Digits.Lemmas`,
`Mathlib.Data.Set.Finite.Lattice`, `Mathlib.Tactic.ByContra`,
`Mathlib.Tactic.Convert`, `Mathlib.Tactic.IntervalCases`, and `Std`,
then open the `BigOperators` scope. The 218,862-byte assembly
checked in 11.31 seconds with 2,305,780 KiB peak RSS and only standard
axioms. This measurement excludes the certificate payload and its
acceptance proof.

The first kernel evaluation experiments lifted the binary certificate
to a Latin-1 character string and rebuilt the byte array by folding
over it. The evaluated byte count was 128,830. Lean's `decide +kernel`
could not reduce the check, and `cbv` exhausted two million reduction
steps after 24.05 seconds and 2,065,432 KiB peak RSS. The same setup
also exhausted the step budget when checking only the reconstructed
array's size, before any diagram replay. This identifies the input
representation as the first obstacle in that experiment.

The checker and coverage proof now accept decoded diagram tables
directly. The byte checker uses the same table checker after decoding,
and both entry points have Lean soundness theorems with only standard
axioms. Exporting the concrete tables as arrays in chunks of at most
64 rows produced 221,304 bytes of Lean source. Lean proved their
outer size by reflexivity. Full table checking with `cbv` exhausted
two million steps in 46.64 seconds with 2,711,480 KiB peak RSS.
Checking only the child bounds exhausted the same budget in 46.17
seconds with 2,705,660 KiB peak RSS. The remaining bottleneck can
therefore be investigated without the binary decoder or the replay.

The child-bound checker now scans stored arrays directly. Lean
verified the new traversal, including valid references to rows
with absent fields, which evaluate to zero. On the concrete
payload, a 64-row chunk from the largest layer checked with
`cbv` and only standard axioms. The monolithic child-bound scan
still exhausted two million steps in 48.93 seconds at 2,709,844
KiB peak RSS. An isolated full replay attempt timed out during
elaboration in 29.93 seconds at 1,624,820 KiB peak RSS. This
motivates checking the child bounds in independent chunks.

The child bounds for the entire concrete certificate now have a
kernel proof. For each chunk, the list form of the scan reduces by
reflexivity. The array/list correspondence and append theorem combine
the chunks into the ten layer checks. To regenerate the checked
253,001-byte file, run `python3 export_lean_tables.py reachable.bin >
CertificateTables.lean` from this directory, then check it with
`DiagramPreimage.olean` on Lean's module path. The generated module
checked in 20.95 seconds with 1,700,332 KiB peak RSS, using only
`propext` and `Quot.sound`. The separate initial replay still
exhausted two million `cbv` steps in 49.38 seconds and 2,708,116
KiB peak RSS, so the executable replay remains the open obligation.

Lean now proves a direct inclusion criterion for diagram references:
a relation preserved by paired child lookups and respecting terminal
acceptance suffices. The field-map version also checks closure under
a chosen digit, and empty source children can be skipped. An external
enumeration found between 5,272 and 10,896 pairs per chosen digit and
20,899 distinct pairs across all choices for the reachable diagram.
The enumeration reached only `(1, 1)` at depth zero. This measures a
possible certificate for closure, which has yet to be checked in Lean.

The concrete reset path likewise visits reference one at each depth.
Direct Lean reduction of its array lookups hit the recursion or
heartbeat limit on the larger layers, so reset membership still
needs a checked lookup proof.

The exporter now also proves reset membership for the concrete
certificate. It checks each of the ten child lookups separately.
For the larger layers, the array append lookup theorem reduces
the first-row lookup to the first 64-row chunk. The 264,312-byte
generated file checked both child bounds and reset membership in
25.72 seconds with 1,867,372 KiB peak RSS, using only standard
axioms. The concrete closure and bounded reset inclusion still
need kernel proofs.

The direct simulation criterion now has a Boolean checker for
individual pairs and layers. Lean proves that passing the layer
checks implies inclusion under the selected digit, provided
positive membership lookups are backed by the listed pairs.
The proof permits separate checks per layer and an indexed
membership test. It uses only standard axioms. The concrete
pair certificates still need a compact pair index and a
kernel-checked run.

The pair checker now has a verified indexed implementation.
Each source reference indexes a list of target references, and a
positive lookup is equivalent to membership in the enumerated layer.
On the concrete closure relation, each list has at most 16 targets.
The ten digit traversals share 42 distinct indexes out of 110.
Even with that sharing, direct Lean array literals would take about
192 KB for the index data alone, so the existing single-file assembly
needs a more compact representation or a partitioned proof.

Sharing individual target lists reduces the pair-index literals
only from about 192 KB to 189 KB. The verifier now has a proved
alternative that generates the pairs directly, one layer at a time,
discarding empty source children and duplicate pairs. It requires
no embedded pair-index data. Lean verified that acceptance of all
ten scans implies closure under every digit move. The compiled
scans all passed on the concrete certificate in 3.34 seconds with
13,792 KiB peak RSS. A separate kernel-reduction run for digit nine
is in progress.

The pair scan now sorts each layer lexicographically and drops adjacent
duplicates. Lean proves that the new operation preserves membership,
which preserves the closure check's soundness theorem. The compiled
checker passed all ten digit scans in 0.14 seconds with 13,888 KiB peak
RSS, down from 3.34 seconds. The earlier quadratic scan exhausted two
million kernel reduction steps for digit nine in 47.98 seconds at
2,947,936 KiB peak RSS. The same kernel experiment with sorted pairs
is in progress.

The sorted monolithic scan for digit nine still exhausted two
million kernel reduction steps in 48.03 seconds at 2,934,824 KiB
peak RSS. Lean now proves that one scan step depends only on the
selected layer and that verified step equations compose into a
complete scan. Isolating the top layer gave a checked concrete
step for digit nine, from `[(1, 1)]` to `[(1, 12), (11, 2)]`.
The assembly including the table and reset-path proofs checked
in 23.12 seconds at 1,890,592 KiB peak RSS. The larger middle
layers remain to be checked.

For digit nine, Lean also verified the isolated steps at layers
eight and seven, with 2 and 34 input pairs respectively. The
layer-five attempt, with 1,272 input pairs, exceeded the recursion
limit for the literal output list and two million reduction steps
for the scan. The mixed run took 61.54 seconds and 3,209,700 KiB
peak RSS. Lean now proves that a fragment can use only the table
rows named by its input pairs and that checked fragments combine
when their children all belong to the certified layer below.

Lean now verifies a concrete middle-layer fragment for digit nine.
At layer five, source and target references `(8, 2)` generate
eleven child pairs. The proof checks the two row lookups using
array-append lemmas and then reduces the pair calculation on
those rows alone. The assembly with the table and reset-path
proofs checked in 25.33 seconds with 1,949,040 KiB peak RSS and
only standard axioms. The full layer needs a way to share those
lookup proofs across all input pairs.

Chunked row lookup now has a Lean proof of equivalence to lookup
in the concatenated layer. The pair scan can load its two rows
from chunks and use the same local transition semantics. Lean
verified lookup of row index 1,900 by reflexivity and checked a
concrete digit-nine fragment of 16 input pairs yielding 92 child
pairs. The assembly with the table and reset-path proofs checked
in 25.36 seconds with 1,955,424 KiB peak RSS. The full closure
proof still needs a compact way to certify all fragments.

The recursive chunked scan now has a proved equivalence to the
ordinary table scan. Lean's executable evaluation accepted all ten
digits on the concrete chunks. The kernel run for digit nine still
exhausted two million reduction steps, in 94.41 seconds and
4,444,888 KiB peak RSS. Whole-scan reduction therefore remains
too expensive with this representation.
A representative layer-five fragment with 128 input pairs and 555
child pairs passed the kernel check. The assembly including table
bounds and reset membership took 42.67 seconds at 2,922,820 KiB
peak RSS.

Lean now proves a second reset criterion using rank functions.
Every edge from a dead state must stay dead and decrease its rank.
With all dead ranks below 10, a path of length 10 must start in a
winning state. Each winning state either is the zero context or has
a legal edge to a winning state of lower rank. Bounding those ranks
by 25 gives the required reset word and feeds the same corrected
coverage theorem. The rank criterion and the coverage bridge checked
with only `propext`, `Classical.choice`, and `Quot.sound`.

The exhaustive checker measures two direct encodings of the ranks
with `--measure-diagrams`. Sharing rows across the 36 exact-rank
buckets used 109,154 nodes. Sharing rows across the winning flag and
five rank bits used 138,762 nodes. These counts cover the rank data
alone, before adding diagram closure or edge checks. The capped run
took 19.45 seconds at 735,848 KiB peak RSS. The full graph again gave
a maximum shortest reset of 25 and a maximum dead path of 9. The
concrete rank functions and their transition conditions still need
a compact certificate that Lean can check.

The same measurement now builds one diagram whose terminals carry both
the winning flag and the rank. It checks every reachable context against
the graph's original rank. An exact diagram needs 162,258 nodes. Ignoring
off-domain fields allows constant subtrees to disappear, leaving 147,470
nodes. Greedily merging rows that agree wherever both specify a child
brings this to 83,784 nodes. The capped run took 23.21 seconds and peaked
at 881,232 KiB RSS.

The merged diagram alone needs 1,328,807 bytes with a varint mask and
digit per row followed by varint child references. A scratch export
compressed to 947,828 bytes with gzip and 737,796 with xz. Both exceeded
the former 512 KiB proof limit. As base64 they require 1,263,772 and
983,728 bytes respectively. Both payloads alone now fit. A proof still
needs a verified decoder, domain checks and transition checks.
The existing reachable-set certificate continued to pass the compiled symbolic reset check.

The compiled symbolic replay now restricts each single-digit preimage
during traversal, reusing a memo table indexed by source and target
rows. This avoids constructing unrestricted preimages that would be
discarded by intersection. After verifying closure, and after each
subsequent round, it keeps only the rows reachable from the domain,
live, and reset roots. The replay on the existing certificate passed
with a peak of 220,710 rows and 39,945 rows at the end, in 5.10 seconds
and 69,816 KiB peak RSS. The original replay retained 707,567 rows
before the final inclusion. The certificate bytes and the Lean replay
are unchanged. Porting these operations to Lean requires proving that
row renumbering preserves evaluation and that the restricted preimage
has the same semantics as pulling back and intersecting.

Lean now checks the semantic rules for both operations.
`Tables.eval_reindexed` proves that a partial renumbering preserves
evaluation at retained roots when it preserves terminals and commutes
with child lookups. It uses no axioms. `Tables.eval_restricted_pull`
proves the meaning of the fused preimage from local memo-entry
conditions and depends only on propositional extensionality. The
executable Lean replay still needs to construct the compacted
tables and establish those local conditions.

The Lean row-renumbering check now accepts an array of partial maps
and checks every retained source row against its proposed compact
row. It also checks that every child of a retained row has a mapping.
`Tables.checkRemap_sound` turns acceptance into equality of evaluation
at any retained root, assuming the original table's child references
are in bounds. Kernel examples accepted a map that drops and
renumbers rows, rejected an altered child, and rejected a retained
row with a dropped child. The full compact reset replay has yet to
supply and check the maps at each round.

`Tables.compact` now generates a table and partial renumbering by
copying exactly the rows reachable from the supplied roots. It visits
children first and copies shared references only once. The existing
remap checker accepted the generated maps in compiled Lean evaluation
for the full 5,110-row certificate and for a depth-nine subroot with
2,049 retained rows. Lean's kernel also accepted a depth-three
subroot with ten retained rows when given the three relevant layers
alone, in 1.31 seconds and 868,756 KiB peak RSS. The same subroot
check with the full table literal ran out of heartbeats after 39.60
seconds. Small kernel checks also covered a repeated shared root
and the empty reference. Full replay still needs to connect this
compaction to the restricted predecessor computation.

The Lean trial replay now traverses single-digit preimages with the
domain and target references together, sharing the existing store and
row interner. After closure and after each round, it generates a compact
table, checks the partial renumbering, and carries the three remapped
roots into the next round. A kernel check compared the single-digit
result with the separate pull and intersection on every field of a
one-layer test table for all ten digits. The established soundness
theorem still applies to the original replay. Using the trial replay in
the coverage proof requires a soundness proof for its memoized
traversal and the composition of its compacted rounds.

`Replay.compactRound_sound` now verifies the handoff between compact
rounds. For valid domain, live, and reset roots in a closed source
table, an accepted compaction preserves the evaluation of all three
roots, returns references within the new bounds, and rebuilds a store
with valid child references and a fresh memo. Lean checked the theorem
with only `propext`, `Classical.choice`, and `Quot.sound`. The
memoized restricted predecessor and the full round composition
still need soundness proofs.

`Replay.pullRestricted_sound` verifies the fused traversal for one
digit, including terminal cases, zero shortcuts, memo hits, and
newly interned rows. Its result has the meaning of the source domain
intersected with the selected digit's preimage. The theorem preserves
the bounds and semantics of cached entries as the tables grow.
Lean checked it with only `propext`, `Classical.choice`, and
`Quot.sound`. The union across digits and the loop over compacted
rounds remain to be verified.

`Replay.preRestricted_sound` now verifies the union across all ten
digits, including the memo resets between operations. The computed
diagram accepts precisely the domain states with a legal digit move
into the target set. `Replay.closed_of_restricted_escape` then proves
that an empty restricted preimage of the domain complement implies
closure under every legal move. Lean checked both theorems with only
`propext`, `Classical.choice`, and `Quot.sound`.

The earlier interpreted Lean replay completed all 25 rounds on the
existing certificate and accepted, ending with 39,945 rows. It took
542.86 seconds and peaked at 1,698,308 KiB RSS. This run predates the
extra bounds guard on each rebuilt store. It measures executable
evaluation and does not discharge the concrete kernel check.

`Replay.restrictedRound_sound` verifies one complete compacted round.
The domain is preserved, the live set either advances exactly one digit
or stays fixed, and the reset set expands by one legal digit. The theorem
also carries forward the new store and its three root bounds. Lean
checked the result using only `propext`, `Classical.choice`, and
`Quot.sound`. The round still needs to be composed into the full
certificate theorem.

`Replay.restrictedRounds_sound` now composes the checked compacted
rounds. It advances the live horizon once per true entry in the schedule
and expands the reset set once per entry. The concrete schedule has ten
live advances and 25 reset expansions. `Replay.restrictedRounds_inclusion`
then turns an empty final difference into the required bounded reset
inclusion, given the correctly initialized roots. Lean checked it with
only `propext`, `Classical.choice`, and `Quot.sound`. The start
checks still need to be joined to this theorem, followed by kernel
checking the concrete certificate.

`Replay.verifyRestrictedStart_sound` now verifies the compact replay's
initialization. An accepted start supplies the zero-context diagram,
proves that the original domain contains zero and is closed under
each digit move, and bounds the references passed to compaction.
The final theorem joining that start to the rounds is still being
checked. A first kernel evaluation of the complete executable
replay on the concrete diagram hit a heartbeat limit in 31.24 seconds
at 1,611,744 KiB peak RSS.

`Replay.verifyRestricted_sound` now connects initialization to the
compacted rounds and proves the full reset property from acceptance.
`PackedCoverage.corrected_main_of_restricted_tables` connects it to the
corrected greedy coverage theorem. The 295,517-byte combined Lean
source, excluding the concrete table and acceptance proof, checked
with only `propext`, `Classical.choice`, and `Quot.sound`. The current
direct table literal adds about 221 KB. Kernel evaluation of its
acceptance remains the concrete proof obligation.

Isolating the kernel evaluation showed that strict `cbv` exhausts
two million steps even when asked only for the size of the initial
store's row index. It also exceeds that budget when asked only to
build the universe seed, before any predecessor computation. The
indexed probes ran in 99.96 seconds at 2,716,152 KiB peak RSS.

A scratch variant initialized each layer's index to an empty hash
map. Lean proved it satisfies the existing index invariant, which
allows omitted entries. The index size then reduced by reflexivity,
but both universe seeding and initialization still exhausted the
same reduction budget. The unindexed probes ran in 72.49 seconds
at 2,711,968 KiB peak RSS. The cost is therefore present before
closure even after removing the initial hash construction. A replay
proof needs to bypass evaluation on the full table at these stages,
for example by supplying the seed and checking its rows directly.

The universe seed can now be supplied by appending one row per layer.
Lean proves that each appended row points to the preceding universe
reference for every field. Induction proves that the new root accepts
every context, and `appendUniverse_grow` shows that old references
and child lookups are preserved. Instantiating the theorem with the
concrete 5,110-row certificate checked without evaluating the interner.
The next step is to use the supplied universe in the initialization
check and isolate the concrete closure obligation.

`Replay.suppliedClosure` now uses the explicit universe in the
closure check. Lean proves that appending those rows preserves valid
child bounds and that acceptance implies closure of the original
domain under every legal move. On the concrete certificate, compiled
Lean evaluation returned true. The kernel run exhausted two million
reduction steps in 48.12 seconds at 2,711,952 KiB peak RSS. Supplying
the seed bypasses interning it, but the full-table complement and
preimage computation still need a cheaper kernel certificate.

The compact replay, corrected coverage theorem, concrete table, and
its child-bound and reset-membership proofs can now be assembled in
one file with `python3 problems/a284516/assemble_restricted.py CERTIFICATE`.
The assembly excludes the older checker and independent experiments.
On the existing certificate it generated 508,935 bytes, leaving
15,353 bytes under the former 512 KiB limit. Lean checked the combined file,
and the conditional coverage theorem still uses only the standard
axioms. The concrete replay acceptance theorem is still missing.

The assembler and table exporter now accept `--packed`. In each
64-row chunk, a row is represented by its edits to either the previous
row or an all-zero row. A bit mask locates the edits, and their values
use the preceding layer's reference count as the radix bound. Lean's
decoder reproduced the original 128,830-byte binary certificate
byte for byte. The generated assembly is 425,384 bytes, 83,551 bytes
smaller than the dense version, and checked in 46.41 seconds at
3,339,792 KiB peak RSS, including child bounds and reset membership.
This leaves 98,904 bytes for the concrete acceptance proof.

Removing the unused unrestricted predecessor implementation and its
proofs reduces the packed assembly to 412,281 bytes. Lean checked it
in 46.04 seconds at 3,205,236 KiB peak RSS.

`pack_closure_indexes.py` generates the 110 per-digit, per-depth
closure indexes with their shared entries. On the concrete diagram it
emits 82,161 bytes of JSON using one stream of varint literals and
back-references, or 101,463 bytes with independently decodable
256-slot blocks. Both forms round-tripped all 110 indexes. The existing
Lean pair-index checking definitions and proofs occupy about 8,150
bytes. One stream leaves more space for decoding and proofs, while
the blocks offer smaller kernel reductions. Neither measurement
includes a kernel check of the reconstructed indexes or the reset
inclusion.

`PackedClosureIndexes.decode` reconstructs the compressed pair
indexes in Lean. The evaluated 42 distinct indexes matched the
generator slot for slot, which covers all 110 scheduled references
through their shared IDs. Kernel examples decoded the concrete
two-slot root index and rejected invalid alphabet and copy entries.
The largest 256-slot block, encoded in 2,924 characters, exceeded
the recursion limit even when checking only its decoded size.
The pair checker can validate reconstructed indexes directly, but
large-block kernel decoding and verification remain open.

`PackedClosureIndexes.decodeIntegers` bypasses string conversion by
reading the same compressed bytes from fixed-size natural-number
chunks. The kernel checked exact equality of every slot in the
largest 64-slot block in 14.54 seconds at 1,412,568 KiB peak RSS.
The largest 256-slot block still exceeded the recursion limit.
Hexadecimal integer literals for the full shared stream take 138,616
bytes with 32-byte chunks and explicit lengths, above the 112,007
bytes available in the trimmed assembly even before the checker.
The equivalent unchunked byte stream has an ideal byte-Huffman
size of 92,966 hex characters before decoder and framing overhead.

`pack_closure_indexes.py --prefix` adds a shared Huffman tree to the
integer encoding. The full shared stream occupies 98,314 bytes of
Lean chunk literals plus a 640-byte serialized tree. The 64-slot
independently compressed layout remains larger than the available
space. Lean decoded the full shared stream to the exact 42 distinct
indexes, and the kernel proved exact equality for the largest
independent 64-slot block in 17.61 seconds at 1,523,208 KiB peak RSS.
The shared stream leaves only a small source margin once the pair
checker is included. Kernel decoding of that stream and semantic
verification of the closure remain open.

The packed index checker now verifies the root pair, terminal pairs,
and child obligations at all ten depths for each digit. Its soundness
theorem applies to any decoded indexes, so the decoder and generator
can remain untrusted. Compiled Lean accepted the complete concrete
schedule and rejected a missing root index.

Passing `--packed --closure-indexes` to the assembler emits the
concrete closure check and its conditional theorem alongside the
table and coverage proof. That assembly is 522,269 bytes and checked
in 51.43 seconds at 3,339,080 KiB peak RSS. The closure theorem uses
only `propext` and `Quot.sound`. The output still needs a kernel proof
of the concrete Boolean result and a kernel proof of reset inclusion.

The monolithic kernel check of the assembled closure certificate
exhausted two million reduction steps in 73.13 seconds at
3,678,240 KiB peak RSS. The closure checker now has a proved
chunk-wise alternative. It checks each contiguous group of source
slots at its own offset and can look up target membership directly
in the lower layer's chunks. `checkDigit_of_chunks` combines these
checks into acceptance of a digit's full index. The kernel accepted
the concrete top-layer obligations for all ten digits using the
isolated top row and lower index fragments, in 0.93 seconds at
819,704 KiB peak RSS. The middle layers and a complete chunked
certificate within the source budget remain open.

`PackedClosureIndexes.checkSlotsWith_eq` proves that a fragment can
read from a local lookup if that lookup agrees with the full table
on the source and target references named by the fragment. For digit
nine at layer five, kernel runs verified local fragments of 16, 32,
and 64 source slots. The 64-slot fragment contained 111 pairs and
used 151 diagram rows and 268 lower-index slots. Binary search in
the sorted local data let all three checks finish in 12.75 seconds
at 1,402,812 KiB peak RSS. The concrete local lookups were generated
from the table and indexes. Proving all their agreements with the
full data and packaging the remaining fragments are still required.

`RowBlock.lookup` records each row block's size separately so a
lookup can skip blocks without loading their rows. Lean proves
agreement with the full table from the block lengths and the
equation joining the blocks into the layer. The concrete instance
covers every reference and field of layer five, using its 31 blocks
and 1,939 original rows. It checked in 19.64 seconds at 1,629,160 KiB
peak RSS. The kernel run that used these blocks directly for the
middle-layer fragment checks was terminated without a result.
The faster sparse lookup from the preceding experiment still needs
concrete agreement proofs, as do the lower-index lookups.

The sparse row lookup for the 64-slot middle-layer fragment now has
concrete agreement proofs for all 151 named diagram rows. A local
check compares only the requested slots in one original block,
and `RowBlock.checkAgreement_sound` transports the result to the
joined layer. The fragment uses 21 original blocks. The combined
Lean run checked all 21 transfers through the actual layer-five
table in 32.68 seconds at 1,893,284 KiB peak RSS. The separate
agreement for the 268 lower-index slots remains to be verified.

The same 64-slot middle-layer fragment now has concrete agreement
proofs for all 268 lower-index lookups. The kernel checked the
referenced target lists in 11 of the 22 lower blocks and transferred
membership to the joined index, in 6.97 seconds at 930,632 KiB peak
RSS. `checkSlotsWith_lower_congr` shows that agreement is needed only
for nonzero children reached by legal field moves from nonempty
source slots. The fragment still needs the glue identifying its
actual queries with these checked row and lower-index slots.

`checkSlots_from_local` joins the fragment check with the row and
lower-index agreements. It checks that every named row is covered
and that every nonzero child reached by a legal field move lies in
the certified lower slots. The complete concrete instance for the
64 slots starting at source 408, digit nine and layer five, now
proves `checkSlots` against the original diagram and joined lower
index. It checked in 67.65 seconds at 2,922,332 KiB peak RSS with
only standard axioms. The scratch assembly contains both full and
sparse data. Sharing those data across fragments within the source
and runtime limits remains open.

Across the 851 nonempty 64-slot fragments, the generator found
89,974 row uses but only 5,114 distinct layer/reference pairs
(including zero references), and 120,178 lower-slot uses but only
18,239 distinct index/slot pairs. Copying complete lower target
lists across fragments would store 294,144 target entries. Keeping
only targets actually queried reduces that to 194,812.

`checkSlots_from_local_subset` now allows this reduction. An accepted
fragment transfers if every positive local hit is valid in the full
index. Missing hits fail the fragment check, so a separate lower
coverage scan is unnecessary. `checkLowerSubset_sound` verifies
positive hits by block. The representative 64-slot fragment passed
the kernel check with 529 local targets instead of 799, in 8.81
seconds at 1,096,848 KiB RSS. Packing and checking all fragments
with shared row and index proofs remains open.

`checkCachedSlots` now reads source and target rows from a shared
cache and fails if a required row is missing. Its soundness theorem
uses only the positive-hit invariants for the row and lower caches,
so each invariant can serve multiple fragments without separate
row-coverage scans. Lean also verifies that a positive binary-search
hit names an actual cached entry. The 64-slot middle fragment
passed using this checker in 8.81 seconds at 1,122,080 KiB peak RSS,
the same time as the preceding local checker. The improvement is
the removal of separate coverage proofs. Building and certifying
shared caches across the full schedule remains open.

`fixedRead` indexes a block directly by quotient and remainder,
with one layout proof per layer. The earlier blocks must be full
and the last may be short. `checkFixedSlots_sound` uses that layout
to validate both diagram rows and lower-index hits without copying
sparse data. For layer five, Lean checked the 31 row blocks and
22 lower-index blocks, then verified the concrete 16-slot fragment
in 27.68 seconds at 1,715,932 KiB peak RSS. Executable Lean also
accepted the 64-slot fragment using the same blocks. A larger
kernel run is in progress.

The 64-slot fixed-block kernel run completed in 30.48 seconds at
1,851,208 KiB peak RSS. `checkCachedChunks_sound` now combines
consecutive source fragments against one pair of shared lookups.
Lean checked four consecutive fragments at layer five for digit
nine, covering 256 source slots and 263 pairs, and transferred the
result to the original table and joined lower index. The combined
run took 36.81 seconds at 2,287,908 KiB peak RSS and used only
`propext` and `Quot.sound`. Executable Lean also accepted all 100
digit/layer combinations using the fixed-block checker. The full
kernel schedule still needs independently loadable packed indexes.

The `--dictionary` encoder shares repeated target lists across all
42 distinct indexes. Each index block is independently loadable
and refers to fixed-width dictionary blocks or carries inline delta
lists. The full Lean round trip reproduced every index. The kernel
decoded the largest 64-slot index block with the shared dictionary
in 20.56 seconds at 1,512,640 KiB peak RSS. The smallest full block
checked in 1.69 seconds at 843,852 KiB RSS.

The generated dictionary and index literals occupy 111,293 bytes
before the tree, checker, and layout proofs. That is smaller than
the independently compressed prefix blocks, but the complete
assembly still exceeds the source limit in this format.

The exporter now shares the array-to-list bounds proof across
chunks. This reduces the packed assembly without closure indexes
from 412,281 to 395,395 bytes while preserving every child-bound
and reset-membership proof. The assembler's `--packed
--closure-dictionary` mode also factors the decoder out of the
individual block literals. The resulting 519,181-byte assembly
fits under 512 KiB with 5,107 bytes to spare. Lean checked it in
63.86 seconds at 3,248,256 KiB peak RSS, and executable evaluation
accepted the decoded closure schedule. The full Boolean result still
needs kernel verification, as does bounded reset inclusion.

The dictionary assembler emits a named declaration for each of the
42 distinct indexes. A proof can select that declaration by
reflexivity before reducing a block, without expanding the whole
schedule. The generated source is 521,682 bytes. In that actual
assembly, the kernel selected index 5, decoded block 9 and proved
it has 64 slots. The single-threaded run took 117.08 seconds at
3,079,524 KiB peak RSS, including all table proofs. The same
block-size check without names also passed in 118.27 seconds.
These runs verify block selection and decoding in the assembled
file. They do not yet check the block's outgoing transitions there.

The dictionary assembly now exposes a selective block reader.
The kernel checked the outgoing transitions of the top block for
digit nine, using the packed diagram and the independently decoded
lower block. That probe occupies 523,343 bytes including its test
and checked in 55.41 seconds at 3,260,396 KiB peak RSS. The same
approach is being tested on 16 slots of a middle-layer block.

The direct middle-layer kernel probe passed for the first 16 slots
of block six, digit nine at layer five. The 24 pairs read ten lower
blocks. The packed-file check took 142.85 seconds at 6,159,536 KiB
peak RSS. Lean now also proves that prefetching selected blocks
preserves each positive lookup. A run with those ten lower blocks
prefetched is in progress. Shorter generated index names leave
room for the prefetch probe under the source limit.

Prefetching the ten lower blocks did not improve the packed
middle-layer probe. It took 147.80 seconds at 8,158,048 KiB RSS,
compared with 142.85 seconds at 6,159,536 KiB for direct lookup.

`ResetBoxes.lean` verifies an alternative to replaying all 25 reset
levels. A fixed reset word's preimage is a product of independent
field constraints. A cover of the live set by such products,
with each word at most 25 digits, implies `ResetWords` and hence
the existing coverage conclusion. Lean checked the implication
using only `propext` and `Quot.sound`. The new compiled
`--measure-reset-words` mode found 59,435 lexicographically first
shortest words for the 2,703,421 resettable contexts, and their
products were all distinct. A compact cover or a proof of product
subsumption is still needed. The compiled symbolic verifier
continued to accept the original certificate.

Coordinate-wise subsumption reduces the 59,435 shortest-word
products to 49,709 maximal products. Lean proves that replacing a
word by one with a containing product preserves the cover, and
checks the field-wise containment rule with only `propext` and
`Quot.sound`. The compiled check intersected all maximal products
with the reachable domain and verified that their union covers the
10-step live set. The combined diagram retained 39,945 rows, the
same count as the compact reset replay. This run took 22.59 seconds
at 678,108 KiB peak RSS. The product cover remains too large to
submit directly and its concrete inclusion still needs a Lean proof.

The maximal products' reset words share a suffix tree with
57,409 nonempty nodes. A traversal token records how many levels
to pop, which digit to prepend, and whether to retain the word.
The complete token stream takes 58,125 varint bytes before text
encoding. The measurement including the live-set coverage check
took 22.61 seconds at 683,860 KiB peak RSS. Lean now decodes the
token representation and proves that every accepted word has
length at most 25. Kernel examples verified a stack pop and
rejected both a pop beyond the stack and a word longer than 25.
The full encoded witness and its concrete live-set inclusion
are still unchecked in the kernel.

The compiled verifier can export the complete suffix-tree witness
with `--export-reset-words FILE`. The binary file is 58,126 bytes,
including the flag for the empty word. `export_reset_words.py`
renders it as a 77,778-byte Lean module using base64 varints.
Executable Lean reconstructed all 49,709 words, each at most
25 digits, and matched an independent decoder and field-mask
calculation for every word. That round trip took 42.03 seconds
at 6,723,628 KiB peak RSS. The kernel accepted the first 128
tokens and verified their retained-word count. Full kernel
decoding and the live-set inclusion remain open.

The exporter now supports `--chunk-tokens 128`. It writes 449
independently loadable chunks with the suffix stack at each
boundary. Lean proves every word emitted from an arbitrary
checkpoint is at most 25 digits. The 101,622-byte chunked module
reproduced all 49,709 words in order in 8.58 seconds at
6,743,884 KiB peak RSS. The kernel selected chunk 447 directly
from the module and verified its 97-word count and first word.
That check took 11.10 seconds and peaked at 7,318,936 KiB,
just under 7 GiB. The live-set inclusion still needs a proof
that uses the decoded chunks without reducing the full list at once.

Partitioning the reachable diagram by its highest fields gave
4,423 distinct continuation cases after three fields, with 404
candidate words in the median nonempty case. After five fields
there were 221,625 cases. Explicit prefix partitioning therefore
duplicates a large share of the word cover.

A smaller union comes from merging products that agree in every
field except one. Lean proves that replacing the two masks on
that coordinate by their union preserves the accepted set. The
kernel checked a concrete merge for two reset words at coordinate
nine. Iterating this transformation in the compiled verifier
reduced the 49,709 maximal products to 19,490, and the resulting
union still covered the 10-step live set. The run took 19.30 seconds
at 675,304 KiB peak RSS. The verifier now records 30,219 merges
in suffix-tree leaf order. Encoding their coordinates and backward
references takes 193,385 varint bytes. Lean proves that every box
accepted by the replay checker is covered by the original word boxes.
The full merge sequence and final inclusion still need kernel checks.

Run `check_reset --export-reset-words WORDS MERGES` under
`scripts/capped.sh` to export both files after the native cover check
passes. The merge stream contains unsigned varint triples in replay
order. The first value is the coordinate, followed by two positive
distances from the next assigned index to the input boxes. The initial
indices follow the retained suffix-tree words, with the empty word first
if retained. The 193,385-byte merge file has SHA-256
`77a135e116d1efd93cbfb291717ab80fb343e885af3c5b0a1722015ede61473c`.

`python3 export_reset_words.py MERGES --merge-start 49709` renders
the trace as a Lean module with 237 separately named chunks, each
containing up to 128 complete triples. `decodeMergeSteps` checks the
coordinate and both backward distances before converting them to
absolute indices. The generated module is 270,368 bytes. A kernel
test decoded the final chunk to 11 steps in 4.77 seconds at
6,793,108 KiB peak RSS. Reducing through the full array to select
that chunk was stopped after 82 seconds, so the test used its
named definition directly.

Replay now materializes the ten rows of each word box and each
merged box. Lean proves that these rows agree with the original
predicate on every field read by the verifier, so each stored
box still has a reset-word witness. The kernel replayed the first
four exported steps on their five input words, with references
remapped to the restricted array. It returned nine boxes in
5.57 seconds at 6,755,060 KiB peak RSS.

The kernel also replayed the first 128 exported steps on their
220 input words using the same index remapping. With
`cbv.maxSteps = 2000000`, it returned 348 boxes in 64.42 seconds
under the 7 GiB cgroup cap. Process peak RSS was 9,185,636 KiB,
which includes shared mappings. At that batch rate, processing
237 batches would take about four hours. The full trace needs a
faster check to fit the 30-minute limit.

Precomputing all 1,200 digit field images left the same benchmark
at 64.54 seconds and was discarded. Materializing only the same
220 input words, with no merge steps, took 8.43 seconds. Most of
the cost in this test is therefore in replay after initialization.

Keeping the rows directly in the replay array allows the checker
to compare entire unchanged rows and compute only the merged row.
Lean proves that the row update agrees with the product union
on all ten fields. The same 128-step kernel benchmark took
51.64 seconds under the 7 GiB cgroup cap, about 20% faster than
the field-by-field implementation. The full trace still needs
a larger speedup to fit the checker.

Packing each row into a natural-number bit mask preserved the
merge semantics in Lean, but the same 128-step benchmark was
still running after 104 seconds under the 7 GiB cap. That trial
was stopped and discarded. Direct reflexivity also failed on
the benchmark with the Boolean rows.

`resetWords_of_merge_cover` connects the replay result to the
bounded reset criterion. It takes closure of the domain and
coverage of its 10-step live set by the replayed boxes as inputs.
Those concrete checks are still required.

`replayMergeChunk` decodes backward references from the size of
the preceding checkpoint. Its soundness theorem carries witnesses
from an already verified checkpoint to the next one.
`resetWords_of_witness_cover` accepts this witness guarantee, so
the final inclusion proof can use the result of separately checked
chunks. Lean replayed the first four exported merges split into
two chunks on their five input words, with remapped references,
and returned nine boxes.

The generator now emits `MergeChunk` values directly, with lazy
varint decoding. `MergeChunk.run` checks the claimed starting index
against the checkpoint size before replay. The 284,132-byte module
compiled under the cap, and Lean checked a base64-encoded merge
end to end, rejection of a wrong checkpoint size, and decoding
of the final exported chunk.

An optional third output, `check_reset --export-reset-words WORDS MERGES COVER`,
records the 19,490 retained cover boxes as absolute replay indices.
The native run again verified live-set coverage and reproduced the
word and merge streams byte for byte. The cover stream is 57,594
bytes of unsigned varints with SHA-256
`b2a73f8503f7617bf713b03fc54086cc4b3b7475481233ff319befe520a1cab7`.
Lean's `selectBoxes` rejects out-of-range indices, and its membership
theorem lets the chosen boxes inherit the witnesses of the replay array.

`checkDiagramCover` checks inclusion by following each populated
diagram edge and filtering the candidate boxes by that edge's field.
Lean proves that each accepted diagram state then has a covering box.
Kernel examples accepted a diagram covered by two boxes and rejected
one with an uncovered live edge. This direct traversal is a baseline
for inclusion. It skips empty children before filtering, which
Lean proves sound using the empty-reference semantics. An
instrumented native traversal covered all 2,703,421 live leaves
and still performed 194,625,939 field membership tests. The
complete native verifier with the extra traversal took 21.04
seconds at 676,320 KiB peak RSS. The full Lean runtime is
unmeasured, but the operation count calls for sharing repeated
subproblems before attempting the platform check.

Lean proves that dropping already read coordinates preserves
whether any candidate box covers the remaining state. In a native
trial, memoizing by diagram reference and the deduplicated set of
projected boxes gave 456,945 distinct subproblems, 1,054,594 cache
hits and 82,821,585 field tests. The distinct subproblems still
contained 15,758,570 candidate IDs in total. Testing whether one box
contains every field value in a subtree saved about one million
field tests but added nearly 16 million mask tests. Neither trial
yet gives a compact concrete inclusion certificate.

The native restricted union and the 10-step live diagram both
have root 2 after compaction in the same interned table. The
domain has root 1. This gives another route that avoids a
separate inclusion traversal: verify the live diagram and the
restricted union construction, then compare their root indices
in a shared table. The native equality does not certify the
union's construction in Lean.

Lean now checks each restricted diagram against its domain and
box, including that an excluded field points to the empty
reference. Kernel examples accepted a correctly restricted
diagram and rejected retaining an excluded edge. In the native
benchmark, combining restricted roots in pairs reduced nontrivial
union pair checks from 6,537,013 to 2,774,673. Keeping every
intermediate row before compaction used 2,258,262 rows, so this
construction still needs a smaller certificate.

Keeping one memo across the balanced construction in the
original order reduced the count to 2,352,305 distinct union
pairs. Sorting boxes by highest fields first increased that
count to 3,364,755 and used 2,933,781 rows. Both runs recovered
the live root. Lean's `checkUnionRow` verifies one output row
from checked child unions and handles empty or identical inputs
with the existing diagram shortcuts. Kernel examples accepted a
correct row and rejected one missing an edge. A complete packed
table of these checks is still needed.

`checkUnionLayer` verifies every supplied union entry at one
depth using an index of verified triples from the layer below.
Terminal and empty or identical child unions do not need entries
in the index. A two-layer kernel example accepted the verified
child triple and rejected the same parent with that triple missing.
A hash-set lookup hit the default kernel heartbeat limit on the
example. The checked implementation uses an ordered set.

`checkUnionLayers` builds each lower-layer index from triples
it has already checked, so its soundness theorem needs only the
diagram table, the certificate, and a passing check. Lean
verified a two-layer example and rejected a missing layer and
an incorrect child union. The full certificate still needs
packing and a concrete run within the platform limits.

The full native union trace is too large to embed as explicit
rows and triples. Sorting triples by their input pair and
varint-encoding the input deltas produced 15,137,460 bytes.
The intermediate rows took another 54,211,858 varint bytes.
Even using XZ and base64 as a size probe, the pair and row
streams were 11,304,216 and 21,047,656 bytes respectively,
over 17 times the 1,850 KiB limit combined. This rules out
ordinary compression of this explicit trace. A viable route
must derive most of the data inside the checker or avoid
the intermediate union rows altogether.

`--measure-reset-policy` measures a deterministic next digit
on the 2,703,421 resettable contexts. It checks every diagram
label against the original graph and uses the same field
encoding as the domain diagram. Storing both the digit and the
distance to reset takes 894,707 sparse bytes after compatible
rows are merged. Storing only the digit takes 349,307 bytes
across 24,197 nodes. This latter format omits ranks and lets
labels outside the live set vary, so a separate bounded
termination check on the verified live set is still needed.
The capped measurement of both variants took 10.17 seconds
at 682,148 KiB peak RSS.

`CertificateReset.policySucceeds` follows a digit policy up to a
fuel bound and rejects absent or illegal choices. Lean proves
that a successful run supplies a legal reset word of length at
most the fuel. `resetWords_of_policy` then turns success on the
10-step live set of a closed domain into the reset property used
by the coverage proof. Kernel tests checked an immediate reset,
a one-step reset, and rejection on missing choice, exhausted
fuel, and an illegal move. The concrete policy diagram and its
whole-live-set termination check remain to be verified.

The native digit-only policy check now executes the merged
diagram's choices from every resettable context. It checks each
chosen edge for legality and stops only at the zero context.
All 2,703,421 starts succeeded after 36,943,501 moves in total,
with a maximum of 25 moves. The capped run took 11.73 seconds
at 681,936 KiB peak RSS. The same concrete termination claim
still needs a Lean check.

`--export-reset-policy FILE` writes the digit-only merged diagram
after the exhaustive native check. Three unsigned varints give
the terminal bound, root, and row count. Each row starts with a
field mask and its digit in the low four bits, followed by its
nonzero child references in field order. An independent decoder
checked that all 24,197 rows are reachable and every internal
edge decreases the digit. It found 269 references to later
rows, so file order cannot serve as the termination measure.
The file is 349,314 bytes with SHA-256
`a6c612dab01653e062f72dd60a3841aad2c199a6a07b301c40f0e9254dc692cc`.
An XZ and base64 size probe gave 273,932 bytes. Lean decoding and
verification remain open.

`CertificateReset.decodePolicy` reads this sparse format after
varint decoding. It checks row widths, reference bounds, and
the exact token count. Kernel examples reconstructed a sparse
row and rejected truncated data, an out-of-range child, and a
mask wider than its field. Executable Lean decoded the complete
export to root 24,208 and 24,197 rows in 4.28 seconds. The
466,181-byte probe includes base64 data and imports. Full
kernel decoding, evaluation, and live-set termination are open.

`PolicyDiagram.labelFrom` evaluates decoded rows by descending
field depth. It handles skipped fields and forward references,
and rejects a row whose digit is above the remaining depth.
Kernel examples accepted a diagram with a valid forward
reference and rejected a cycle. On the full export, executable
Lean read terminal 1 at the zero context and chose digit 0 for
the context with field nine set to 10 and all other fields at
their reset values. That choice reset the sampled context in
one move. This checks the decoding and evaluation interface on
the real data. Termination on the full live set remains open.

`checkDiagramStates` traverses an accepted diagram without
materializing a list of contexts. Lean proves that its Boolean
result implies success of the predicate on every accepted
state. `resetWords_of_policyDiagram` uses that result for the
25-move policy, provided the diagram contains the 10-step
live set of a verified closed domain. Kernel examples checked
an accepted diagram and rejected a failing live branch.

A native symbolic trial split the live diagram by the chosen
digit, then ran 25 rounds of restricted preimages and unions
from the zero context. It recovered the live root exactly.
The trial retained 346,307 rows before compaction and used
420,220 policy-selection pairs, 3,458,380 preimage pairs and
2,210,847 union pairs. The capped run took 17.70 seconds at
733,988 KiB peak RSS, including the independent per-state
policy run. For Lean, this measures the cost of deriving the
reset set symbolically as an alternative to visiting each path.

Lean now proves the backward replay's recurrence. Each level
is the preceding level union the states whose chosen legal
move enters that level. Membership after a given number of
rounds implies that the bounded forward policy succeeds.
This connects the symbolic construction to the existing reset
word theorem. It leaves the concrete symbolic computation to
be verified.

The full executable Lean traversal passed on the native
10-step live diagram, root 2. That diagram file was 978,464
bytes with SHA-256
`11c0148cea95e508d89589f4986674d107f2bbbce07921c86312068be031937a`.
The capped Lean run took 557.23 seconds at 6,650,536 KiB peak
RSS. The native live diagram was an input to this run, so
the result does not verify its inclusion of all live states
or certify the Boolean result in the kernel.

A native trial processing states in increasing reset distance
used one cached-distance transition per nonzero context:
2,703,420 transitions, compared with 36,943,501 moves for
independent simulations. Lean proves that `policyDistanceStep`
can reuse a verified successor distance, and that success
persists when the fuel bound increases. The kernel checked a
valid cache hit and rejection of a missing entry. The concrete
cache and its traversal order are still to be verified.

`cachedPolicyRun` now computes and records distances on demand.
The cache uses an injective key made from all ten fields, so a
lookup cannot share a distance between different states. Lean
proves that a returned distance is within the fuel bound, that
the policy succeeds at that distance, and that every entry in
the updated cache remains verified. Kernel tests checked an
initial run, a repeat using its cache, and insufficient fuel.
The live-diagram traversal still needs to thread this cache.

`foldDiagramStates` now threads the verified cache through every
accepted state. Lean proves that `checkCachedPolicy` passing implies
the 25-move bound on every diagram member. Kernel tests accepted
a two-state diagram under a valid policy and rejected a policy with
a missing choice. Executable Lean passed on the same full live
diagram in 236.14 seconds, compared with 557.23 seconds without
caching. The run stayed under the 7 GiB cgroup cap. Its process
RSS peaked at 7,622,572 KiB, including shared mappings. Full kernel
verification and proof that the supplied diagram contains all
10-step live states remain open.

`buildLiveDiagram` reuses the verified restricted round engine
for ten live rounds with an empty reset root. Lean proves that
the resulting live root accepts exactly the 10-step live set of
the original domain. This gives the policy verifier a way to
derive its live input from the domain certificate. The concrete
derivation still needs to pass within the platform limits.

`checkDerivedPolicy` builds the live diagram and checks the
cached policy on that result. Its soundness theorem derives
`ResetWords` from acceptance, the verified domain table, zero
membership, and domain closure. The checker no longer needs a
separately supplied live diagram. Executable Lean accepted the
zero-only domain in a smoke test. The complete concrete check
and its kernel reduction remain open.

Executable Lean derived all ten live levels in 183.58 seconds
at 6,697,788 KiB peak RSS. The resulting table matched the
native table row for row and had the same live root 2. That
run started with domain root 1 in the shared native table.

Packaging the policy remains a separate constraint. The
packed domain source is 163,788 bytes and base64 policy data
takes 465,752 bytes. Renumbering policy nodes by increasing
field depth reduced the existing Lean LZ format to 405,476
text bytes, still over budget alongside the packed domain,
before any checker code. XZ compresses the reordered data to
241,736 base64 bytes, but the checker has no XZ decoder.

The original restricted-proof assembler excludes the alternative
policy declarations and the standalone base64 varint decoder.
The dictionary assembly is 521,203 bytes and Lean checks it in
49.36 seconds. This restores the compilable assembly without
claiming a kernel result for its concrete certificate.

Exactly 883,313 resettable states have more than one legal
shortest reset move. Choosing a common move for the largest
possible subtree increased the merged policy to 380,653
sparse bytes when breaking ties by the smallest digit, and
577,695 when breaking them by the largest.

Keeping the original choices but reading the smallest digit
fields first was more effective. After compatible row merges
the policy had 12,263 nodes and 181,747 sparse bytes, down from
24,197 nodes and 349,307 bytes. The native verifier checked
all 2,703,421 starts under this ordering, with the same maximum
of 25 moves. This ordering needs a corresponding Lean
evaluator and has not yet been packaged.

The combined executable Lean check built the live diagram from
the original reachable-domain file and accepted the original
policy in 438.21 seconds under the 7 GiB cgroup cap. Process RSS
peaked at 7,624,656 KiB including shared mappings. This is an
executable result for the policy and live construction. Domain
closure and the concrete Boolean result still need kernel checks.

Lean's policy evaluator now also supports smallest-field-first
diagrams. The kernel accepted examples of both orders and
rejected a cycle and a mismatch between the diagram and the
selected order. Executable Lean decoded the 181,752-byte
ascending export and confirmed that it reset a sampled nonzero
context in one move. Its SHA-256 is
`f0fd92250a0dbe4d74f80202df44d29f6eed9fc59020b6ab1155aaec5067e268`.

`--export-reset-policy-ascending FILE` reproduces this export
after checking every native run. Pass `smallestFirst := true`
when decoding it in Lean. The default exporter reproduced its
original output byte for byte. The smaller export takes
242,336 bytes as raw base64, or 217,980 bytes using the existing
Lean LZ encoding. Together with the packed domain, the LZ
version leaves 1,512,632 bytes for checkers and proofs under the
1,850 KiB limit.

`python3 export_reset_policy.py FILE` renders the ascending
export as a 218,266-byte Lean module using the existing
back-reference decoder. Executable Lean recovered all 108,217
varint tokens exactly, decoded the expected table, and reset the
sample context in one move. Kernel examples verified literal
decoding and rejection of an invalid backward reference. The
older restricted assembly remains byte-for-byte unchanged.

A single-file assembly joining the packed domain, dictionary
closure checker, policy, and corrected coverage theorem
compiled in 51.07 seconds. Its final theorem was conditional
on the two concrete Boolean checks. At 767,606 bytes, the
assembly is 243,318 bytes over the submission limit.

A smaller policy can use a default digit and store only
overrides. The best native trial chose the smallest legal
digit already present in the context, or the smallest legal
digit if none was present. A separate override diagram
supplied a shortest reset move on the 313,337 contexts where
that default did not reduce the reset distance. The merged
ascending diagram used 9,276 rows and 141,579 sparse bytes.
This measures the override labels against the native ranks.
Lean has yet to check this policy or its concrete result.

The full executable check for the ascending policy without
overrides passed in 447.82 seconds at 7,618,404 KiB process
RSS under the 7 GiB cgroup cap.

The Lean evaluator now also supports the default-move policy.
Kernel tests checked the default, an explicit override, and
the original meaning of terminal 1 for policies without a
default. The native override trial reset all 2,703,421 starts
within 25 moves, and executable Lean decoded the 166,439-byte
packed module and reset a sampled default-move context. The
full Lean check of the override variant remains open.

The override certificate is reproducible with
`check_reset --export-reset-policy-overrides FILE` and
`python3 export_reset_policy.py FILE --with-default`.
The native exporter reran all 2,703,421 starts and reproduced
the scratch binary byte for byte. The non-override ascending
export also reproduced its previous binary. The override file's
SHA-256 is
`cc432721dc9ca7d2848a683fdd858f8519c8c00cc72e9f6f9f40074ae8e9c862`.

The monolithic compressed override decoder hit Lean's recursion
limit at depth setting 8,192 in a kernel probe. The exporter now
accepts `--chunk-rows` to compress and decode separately named
blocks while preserving global child references. A 64-row-block
assembly reproduced every row of the monolithic policy in
executable Lean. With blocks of 16 rows, the module is 208,471
bytes and the kernel decoded its final 12-row block in 6.09
seconds under the memory cap. The full kernel reduction remains
open.

The Lean default move now reads the context fields directly.
One due pending copy forces its digit. Two conflict. With no
forced digit, the evaluator takes the least due paired digit
or the least absent digit. The policy checker still validates
the chosen move with the semantic transition function. Kernel
tests covered a forced digit, conflicting obligations, and
selection of the least legal active digit.

The initial executable Lean override check passed in 574.00
seconds under the memory cap. It used the earlier default
move implementation and derived the live set from the
original domain.

`checkPolicyTables` now also checks domain closure by
computing the escape set and testing that it is empty.
Its soundness theorem derives `ResetWords` from the single
Boolean result. Executable Lean rejected the zero-only
domain because a legal move leaves it. Computing closure
avoids embedding the dictionary of closure obligations.

A standalone probe compressed the original 128,830-byte
domain file to 81,932 base64 bytes with the Lean LZ codec.
Together with the packed override policy and a theorem
conditional on the new check, the file was 498,297 bytes,
25,991 below the submission limit. Lean compiled it in 19.89
seconds and executable decoding recovered the expected
domain dimensions. Its corrected coverage theorem used only
`propext`, `Classical.choice`, and `Quot.sound`. The concrete
Boolean result still needs kernel verification.

`python3 assemble_policy.py DOMAIN POLICY` reproduces the
standalone file from the native reachable-domain and override
exports. The generated file is 498,149 bytes and compiled under
the cap in 20.93 seconds. Appending a direct kernel reduction
of its final Boolean check failed at the recursion depth
setting of 8,192. The conditional theorem remains verified.

The full executable check, including the computed closure test,
passed in 479.89 seconds under the cap. The direct-field default
move brought the earlier policy-only run from 574.00 seconds
to 474.50 seconds. Both runs started from the original domain.

`assemble_policy.py --domain-words 4096 --policy-rows 256`
generates a 521,100-byte assembly with each data block
independently addressable. Lean compiled it in 20.71 seconds
and executable decoding recovered both expected table shapes.
A kernel check of its first compressed domain block still hit
the recursion limit at 8,192. The block size that fits the file
is therefore still too large for this direct kernel decoder.

`--domain-ops 256 --policy-rows 256` preserves compression
history across the 112 independently encoded domain blocks.
The assembly is 520,937 bytes. Concatenating the decoded base64
packets reproduced the original compression stream byte for
byte, and executable Lean decoded the expected domain shape.
Kernel examples accepted a copy using an incoming prefix and
rejected the same copy without that prefix. The first two real
blocks passed the earlier recursion-depth failure but exhausted
the two-million-step reduction budget.

Replacing nonoverlapping copies with array slices still reached
the same two-million-step limit on those two blocks. That trial
was discarded. Neither the higher-budget `cbv` run nor the
kernel-only `decide` run returned a proof. The blocker is the
concrete reduction, with a verified conditional theorem and
an executable check already in place.

`assemble_policy.py --domain-rows 32` uses fixed-width child
references and a per-row mask for changes from zero or from
the preceding row. It generates a 499,381-byte assembly without
LZ decoding for the domain. Executable Lean reconstructed every
native row and the root exactly. A kernel probe decoded the
first 32 rows of layer five in 46.51 seconds, including the
assembly's elaboration, under the memory cap. The full domain,
policy, and closure Boolean still need a kernel check.

`assemble_policy.py --domain-rows 32 --policy-bit-rows 32`
uses fixed-width blocks for both tables. Policy rows are
numbered by descending field so each child fits in the width
needed for the preceding fields. The standalone file is
517,853 bytes. Executable Lean matched all 9,276 rows and
root 9,287 against an independent renumbering of the native
export. A kernel probe decoded the first 32 rows of field
nine in 36.00 seconds, including file elaboration and the
executable comparison, at 6,318,276 KiB peak RSS. The first
32 rows of field eight did not finish in a 180-second kernel
probe. The concrete coverage check remains open.

Passing the same field-eight payload as a hexadecimal `Nat`
literal let the kernel decode the block in 20.47 seconds,
including file elaboration, at 2,291,408 KiB peak RSS. This
isolates base64 conversion as the immediate bottleneck for
that block. The platform linter also forbids string literals.
Across both tables, replacing all 460 payloads with hex
literals adds about 118 KB, projecting a 636 KB assembly
before decoder cleanup. A numeric submission needs smaller
payloads or a smaller theorem body before the complete
checker can be tried in a lintable file.

`export_reset_policy.py --delta-rows 32 --with-default`
renumbers nodes by descending field, sorts rows by their
remapped children, and encodes each child as a repeat, zero,
a fixed-width value, or a signed difference from the preceding
row. The generated decoder matched root 9,287 and all 9,276
rows in Lean against a separate remapping of the previous
round-trip output. A kernel check of the first 32 rows of
field eight passed in the same 23.63-second run, including
elaboration and the executable comparison, at 2,252,068 KiB
peak RSS.

A scratch assembly with both tables as numeric literals,
unused declarations removed, and local irreducibility
attributes replaced by targeted proof steps compiled at
513,271 bytes before the probes. The corrected coverage
theorem still takes the concrete Boolean result as a
hypothesis. The conditional assembly has yet to be packaged
and run through the official submission checker.

Appending `example : A284516PolicyAssembly.check = true := by decide +kernel`
with recursion depth 8,192 and no heartbeat cap exceeded the
7 GiB checker memory cap. The capped `lean PolicyDeltaKernel.lean`
scope reported an OOM kill after 42.72 seconds at a 7 GiB peak.
The next kernel check needs to split the Boolean into smaller
proof obligations so it does not reduce the entire checker
in one expression.

The numeric domain decoder's `isSome` check passed in the
kernel in 22.15 seconds at 2,115,056 KiB peak RSS. The separate
`closedCheck` row-bound scan (`lean PolicyDeltaRowsKernel.lean`)
was OOM-killed after 43.19 seconds at the 7 GiB cap.

`boundRows` caps each decoded reference at the preceding
layer's maximum, so its general Lean proof discharges every
row bound without a concrete scan. An independent scan of the
native file confirmed that the cap leaves every reference in
this domain unchanged. `policyTables_of_checks` accepts that
proof and separates domain closure from policy success. The
bounded numeric assembly fits in 516,341 bytes and its
kernel checks for the layer count and root bound pass.

A separate kernel `decide` on closure got stuck with the
hash-map store. Even a single insert and lookup got stuck
with a custom transparent hash. The same array and triple
lookups both reduced with `Std.TreeMap`, and the corresponding
store and its soundness proofs compiled in a scratch module.
The tree-map closure probe (`lean PolicyDeltaTreeClosureKernel.lean`
with `decide +kernel`, recursion depth 8,192 and no heartbeat cap)
then reached the 7 GiB limit and was OOM-killed after 43.10 seconds.
A store replacement alone therefore leaves the concrete closure
check over budget. The main checker keeps the existing store.

`policyTables_of_scans` now connects ten digit-specific
simulations to the reset-policy soundness theorem. It needs
only the initial state's membership and the policy check in
addition to the simulations and structural table bounds.
A scan over the full decoded numeric tables still reached the
7 GiB cap in the combined initial-state and digit-nine probe
(`lean NumericDigitClosure.lean`, 22.21 seconds).

`assemble_policy.py --domain-rows 32 --domain-hex --policy-delta-rows 32`
reproduces both numeric payloads. Its unpruned conditional
assembly compiles at 543,917 bytes in 20.06 seconds. The
hexadecimal domain decoder exposes the ten layers separately.
Using only the relevant layer in each proof, Lean checked all
ten zero-state child lookups and their composition in 2.56
seconds. It checked the first three digit-nine simulation
layers in 12.69 seconds. The largest of those frontier steps
needed a scratch `cbv.maxSteps` allowance above the default.
The remaining layers and concrete policy check are open.

Sized chunk lookups use verified row counts to skip other
blocks without decoding them. On the same eight digit-nine
pairs at layer six, they reduced the check from 24.60 seconds
and 2,681,772 KiB peak RSS to 10.20 seconds and 1,560,600 KiB.
A separate 32-pair check passed in 21.07 seconds. These probes
used a two-million-step scratch `cbv` allowance.

Splitting the entire digit-nine layer-six frontier into ten
fragments checked the output equations for all 298 input
pairs in 65.63 seconds at 3,607,624 KiB peak RSS. An independent
union of the outputs matched the next frontier's 1,272 pairs.
`Tables.mem_nextPairs_flatten` proves that these fragment
results cover exactly the children of the concatenated input.
The literal examples add 32,015 source bytes on that layer
alone, so the complete assembly still needs a more compact
way to express and check the frontiers.

Lean generated and merged all ten layer-six fragments using
separate subterm reductions. It verified that the computed
frontier has 1,272 pairs in 116.48 seconds at 6,322,492 KiB peak
RSS. The local proof adds 4,912 bytes with only the input pairs
embedded. `Tables.mem_nextPairs_of_sized_fragments` proves that
the computed frontier describes exactly the ordinary transition.

The directly indexed four-row decoder checked the 32-pair
fragment in 9.78 seconds at 1,469,488 KiB peak RSS, with a proof
that its lookup agrees with the indexed table. The comparable
32-row sized-chunk check took 21.07 seconds. The command
`assemble_policy.py --domain-rows 4 --domain-indexed --policy-delta-rows 32`
produces a 540,974-byte unpruned conditional assembly. Lean
matched every domain and policy row against the existing exports.
A complete closure proof using the smaller blocks remains open.

`IndexedClosure.lean` checks transitions against numeric target
slots and proves that consecutive checked ranges suffice for
closure. It uses direct indexed row access and skips empty
source slots. The `pack_closure_indexes.py --numeric-slots`
output round-tripped all 110 frontier indexes. On the same
32 digit-nine pairs at layer five, using packed target slots
instead of searching a sorted packed pair list reduced the
check from 17.52 to 3.84 seconds. Executable Lean accepted all
ten digit-nine layers and their terminal condition with the
new checker. The uncompressed numeric slot arrays still need
187,211 bytes with identical indexes shared, before layout
and proof overhead.

The kernel checked all ten packed-slot layer proofs for digit
nine. The wrapper theorem `DigitNine.closed` proves that every
legal digit-nine move preserves membership in the numeric
domain, and its axiom audit reported only `propext`,
`Classical.choice`, and `Quot.sound`. The layer checks took
about 640 seconds in total across separate local files, with
5,572,400 KiB peak RSS. The full run used a scratch reduction
allowance. The optimized empty-slot checker separately passed
all of layer six with the default allowance in 103.85 seconds.
The other nine digits and a combined submission within the
source limit remain open.

`python3 export_indexed_closure.py DOMAIN DIRECTORY` generates
local Lean modules for all ten closure proofs. `--digit` can
select a subset. Build `A284516ClosureData.lean` after the two
library modules `DiagramPreimage` and `IndexedClosure`, then
the numbered `A284516ClosureCheck` modules, then
`A284516ClosureClosed.lean`. Each generated check uses the
default `cbv` allowance and verifies a layer in bounded ranges.

The full generator produces 51 distinct layer checks and 42
frontier indexes. It shares a layer proof when the frontiers
match and the digit has the same selected status at that layer.
Lean checked the sharing theorem and a generated multi-range
proof with the default allowance. Executable Lean accepted all
100 layer checks and all ten terminal checks in 6.52 seconds.
The generated local closure modules total 348,911 bytes,
including the domain, before the library modules and policy.
The full kernel run and submission packaging remain open.

The first all-digit kernel batch exposed dense ranges that
exhaust the default `cbv` allowance. Retrying check 4 with
16 slots per block passed under the 7 GiB cap in 206.50
seconds. Check 20 passed in 153.68 seconds when the proof
halved individual ranges that exceeded the allowance. The
exporter now isolates groups of eight blocks and uses that
fallback, preserving the default allowance. A generated
multi-group check compiled with a nonzero starting offset.

An offset-weighted rank-diagram probe reproduced all native
ranks exactly. The live-only diagram used 32,624 nodes and
552,458 sparse bytes. The dead-only diagram used 47,811 nodes
and 975,285 sparse bytes. Both exceed the source budget once
combined with the proof. This representation has no concrete
Lean verification and is outside the current assembly.

The exporter also accepts `--standalone`. It emits the model,
closure data, and generated proofs in one Lean source file
with only a Mathlib import. The all-digit file is 386,917 bytes.
Lean compiled an isolated prefix with the data and two layer
checks. The single-file digit-nine kernel run is in progress.

Removing the recurrence and coverage arguments from the numeric
policy assembly gave a 454,594-byte reset-only file. Lean compiled
its conditional reset theorem in 19.85 seconds. Sharing the
116,237-byte domain in a direct join of these two assemblies
would still leave about 725 KB before further pruning. This estimate
fits the new proof limit before supplying the concrete policy check.

The capped single-file digit-nine check (`lean -o
A284516ClosureStandalone.olean A284516ClosureStandalone.lean`
with 32 slots per part) was OOM-killed after 100.16 seconds
at a 7 GiB cgroup peak. The scope consumed 474.41 CPU seconds
in that interval, so the next run limits Lean to one thread.
The modular digit-nine kernel proof remains checked.

`DeadlineCollision.lean` proves that two pending copies with
one deadline prevent a path long enough to reach that deadline.
Consequently every state of an infinite legal walk passes the
collision check and has a collision-free continuation of every
finite length. Lean also checked that the filtered, cached
policy traversal implies `ResetWords` from domain closure and
initial membership.

The native graph classified 5,114,204 of the 5,125,203 dead
states by an immediate deadline collision. The other 10,999
have collision-free continuation lengths at most three. No
resettable state has a collision. Thus a four-move filter can
replace the ten derived live diagrams. The full executable
Lean check of the new filter and policy is running.

For comparison, retaining only nodes reachable from the native
live root still takes 743,780 bytes in 32-row numeric blocks.
A draft combining the closure certificate and the four-move
policy filter instead measures 582,047 bytes, about 143 KB
smaller than the previous shared-domain projection. It still
exceeds the source cap and needs a concrete kernel policy check.

`export_reset_policy.py --indexed-rows 8 --with-default`
produces numeric policy blocks with direct row lookup. The
indexed reader recovered all 9,276 rows and the root exactly
against the previous export. `chooseIndexed_eq` transfers
row agreement to choice agreement, and the viable-policy
checker can now use a directly indexed choice function.

A native shortest-distance-25 context has ascending fields
`[0, 0, 4, 0, 10, 9, 0, 10, 13, 7]`. The monolithic
kernel reduction of its policy run exhausted the default
step allowance. Separate move proofs composed using
`policySucceeds_of_step` to verify all 25 moves in 30.41
seconds under the memory cap. The all-state policy proof
remains open.

The directly indexed policy with 64 rows per block occupies
160,477 source bytes. Substituting it into the combined
closure and deadline-filter draft reduces the draft to
576,947 bytes before any compression of the closure slots.

The `lean -j1 -o A284516ClosureStandalone.olean
A284516ClosureStandalone.lean` retry of the 32-slot digit-nine
file was OOM-killed after 16 minutes 38.73 seconds at a 7 GiB
cgroup peak. The separate layer modules remain the verified
kernel route for this digit.

The literal-slot modular closure now checks all ten digits. For
layer check 5, splitting its sixteen 128-slot proofs across four
modules reduced the peak of any individual Lean invocation to
4,382,188 KiB RSS. The combined closure theorem reports only
`propext`, `Classical.choice`, and `Quot.sound`.

The exporter's `--packed-slots` mode groups words by target width
and stores each distinct word once. Two bit masks per reference
packet distinguish short and long references. Python and compiled
Lean independently matched all 26,283 decoded words across 42
frontier indexes against the literal export. The reset-only
combined draft measures 507,512 bytes, down from 576,947. Lean
checks its conditional reset theorem with closure supplied as an
input. Kernel verification of the full packed closure and the
concrete policy coverage remains open.

On eight slots of digit nine at layer five, `decide +kernel`
checked the packed representation in 0.95 seconds. The
corresponding `cbv` run hit its three-minute timeout. The
exporter's `--kernel-decide` option applies the faster tactic to
each generated block. The all-digit assembly with that tactic is
498,828 bytes before narrowing the imports.

The four-move policy traversal with the list-key cache timed out
after 22 minutes 30 seconds. The cache now uses one mixed-radix
natural number per context. Lean proves key injectivity by
recovering each field by remainder and the remaining fields by
division. The full traversal with this cache and the indexed
policy reader is running.

The indexed domain reader now stops at the requested row and
converts only that row to an array. Executable Lean matched
all 5,110 domain rows against the binary certificate with
block sizes one and four. The one-row variant of the packed
reset-only assembly with targeted Mathlib imports is 514,951
bytes. Its kernel run is in progress. The earlier full Mathlib
import run was stopped at a 6.9 GiB cgroup peak while the same
four-row proof with targeted imports continued.

The capped `lean -j1 PackedCollisionResetNarrow.lean` run with
four domain rows per packet was OOM-killed after 6 minutes
32.10 seconds at a 7 GiB cgroup peak.
The capped `lean -j1 PackedCollisionResetDirectRow.lean`
one-row variant was also OOM-killed, after 3 minutes 27.77
seconds at a 7 GiB cgroup peak.

On the same dense 64-slot block, the existing target-list
membership check took 20.29 seconds at 6,038,044 KiB RSS.
An equivalent short-circuit scan of the packed word took 20.22
seconds at 6,028,344 KiB RSS. The closure checker keeps its
existing membership test.

The indexed domain exporter now groups its packets into
32-element arrays behind thunks. A lookup forces only the
selected group. The dense 64-slot kernel check fell from
20.29 seconds and 6,038,044 KiB RSS to 10.03 seconds and
3,278,760 KiB RSS. Executable Lean matched every one of the
5,110 domain rows for block sizes one and four. The one-row
reset-only assembly with grouped packets is 517,538 bytes.
Its complete closure check is running. A separate direct
field accessor gave a smaller improvement than grouping and
is outside the exporter.

The packed closure exporter also groups dictionary blocks
into arrays of 16 behind thunks. Compiled Lean matched all
26,283 slot words. On the same dense 64-slot kernel check,
grouping the dictionary reduced 10.03 seconds and 3,278,760
KiB RSS to 4.90 seconds and 1,806,200 KiB RSS. Grouping the
reference packets as well took 4.88 seconds and added 1,792
bytes, so those packets keep their simple array. The
518,287-byte assembly with grouped domain and dictionary
packets is running with an axiom audit after the closure
proof.

The grouped-domain assembly with the old flat slot dictionary
was OOM-killed after 3 minutes 28.40 seconds at 7 GiB. The
first two concrete policy subtree probes also reached the
memory cap, but a follow-up exposed malformed Fin literals
in their prefixes. Those runs do not establish bounds for
a well-typed subtree. With explicit Fin proofs, the indexed
traversal counted all three contexts in the depth-two subtree.
The separate four-move viability check for its nonzero states
was OOM-killed. That capped run, including the preceding
traversal check, took 20.82 seconds at a 7 GiB peak.
The capped `lean -j1 PackedCollisionResetGroupedDictionary.lean`
run was OOM-killed after 3 minutes 34.42 seconds at 7 GiB,
before reaching the axiom audit.
The branch verifier can start at any residual root with a
fixed prefix. Its soundness proof relates direct child
lookups to the original tables, and the child coverage
lemma combines independently checked branches without
sharing caches. Lean kernel-checked the reset-state branch
and audited the two lemmas with standard axioms only.


The branch verifier now rejects immediate deadline collisions,
then tries the cached reset policy. It runs the four-move
viability check only when the policy fails. A successful reset
already supplies the needed conclusion for the state. Lean
verified the depth-two branch with all three contexts in 9.53
seconds in a scope that peaked at 1.8 GiB. The full executable
coverage check with this order is running.
The depth-three subtree's 17 contexts also passed. Lean
proved its coverage against the original domain table in
18.79 seconds at a 3.7 GiB cgroup peak. The resulting
coverage theorem uses only `propext`, `Classical.choice`,
and `Quot.sound`.
The depth-four subtree with 85 contexts reached the 7 GiB
limit after 27.52 seconds in `lean -j1 Branch85.lean`
with the original indexed policy decoder.

The indexed reset policy reader now stops at the requested
row instead of decoding all 64 rows in its packet. Executable
Lean compared every one of the 9,276 rows, its root, and the
first out-of-range lookup with the previous reader. The
64-row export is 160,403 bytes. The full executable coverage
check is also running with the rows decoded once into an
array, so it avoids decoding the same packets on every move.
With the revised decoder, Lean proved coverage of the same
85-context subtree in 18.64 seconds at a 3.4 GiB cgroup
peak. The coverage theorem uses only standard axioms.
The next probe covers the fixed-prefix subtree of 464
contexts.
The depth-five subtree reached the 7 GiB cap in
`lean -j1 Branch464.lean` after 31.04 seconds with the
64-row policy packets.

The indexed policy exporter now groups its packets behind
thunks as well. A grouped 16-row export reproduced every
policy row and the root. The same 85-context kernel check
took 11.05 seconds, compared with 18.64 seconds for the
ungrouped 64-row export. The 464-context run still reached
7 GiB. Substituting the grouped 16-row policy into the
existing reset-only draft gives 524,226 bytes, 62 bytes
below the source limit before adding the remaining proof.

Eleven separate child theorems certify the 464-context
depth-five subtree. The modular proof and a file containing
all eleven child theorems both checked. The single-file run
took 78.15 seconds at a 3.5 GiB cgroup peak, and the composed
coverage theorem uses only standard axioms. Splitting the
calculation across declarations reduced the peak even
within one source file.

The closure exporter now assigns private range theorems
names that include their layer-check identifier. Previously,
different modules reused private names such as `range0`,
which Lean rejects when their sources are joined. The
all-digit export now has distinct private range names.

The closure exporter accepts `--separate-blocks`. Each
kernel calculation gets its own theorem. The generated
joins carry explicit arithmetic equalities between block
boundaries, so Lean can compose the proofs without reducing
the closure checker during elaboration. A kernel smoke
test composed two adjacent dense 128-slot blocks and
reported only `propext` and `Quot.sound`. The combined
reset-only draft with this layout is 516,423 bytes and is
running under the memory cap.

The executable traversal that decoded all policy rows once
timed out after 500 seconds. It had stayed below 1 GiB of
cgroup memory. Predecoding alone leaves the full traversal
too slow for that run.

The separate-block exporter checked all 1,940 slots of
the dense layer check in one Lean file. The 16 checks and
their joins took 111.05 seconds at a 3.7 GiB cgroup peak.

The collision filter now collects pending deadlines in one
pass over the fields. Lean proves that its output list is
exactly the previous filter over all digit indices. Both
versions counted 58,323 collision-free contexts in a
127,952-context subtree. An executable run of all 21
top-level policy branches is in progress and records
completed branches individually.

The compiled Lean verifier accepted all 21 top-level branches
of the reachable domain in 19.29 seconds at 39,128 KiB RSS.
The previous binary certificates supply the domain and policy,
and the generator takes the computational definitions from the
same Lean modules as the proof. Only this executable check has
passed for the full policy.

From this directory, with the two certificate files and Lean's
`lean` and `leanc` on PATH, reproduce the run with:

```sh
python3 assemble_executable_policy.py reachable.bin reset-policy-override-verified.bin > CheckPolicy.lean
../../scripts/capped.sh lean -j1 -c CheckPolicy.c CheckPolicy.lean
leanc -O2 -o CheckPolicy CheckPolicy.c
../../scripts/capped.sh ./CheckPolicy
```

The separate-block standalone closure assembly
`PackedCollisionResetBoundaryJoins.lean` was OOM-killed after
7 minutes 55.55 seconds at the 7 GiB cap. The dense layer
and the modular all-digit closure proof remain checked.

The policy exporter can omit contexts with an overdue digit.
Use `check_reset --export-reset-policy-forced FILE` and pass
`--forced` to `assemble_executable_policy.py` for that file.
Lean proves that taking the overdue digit directly preserves
every successful policy run. The new export omits 1,583,027
contexts and has 9,168 rows. Its binary is 129,151 bytes, down
from 141,584. At 16 rows per packet, the generated policy is
162,553 bytes, down from 166,415. The original exporter still
reproduces its old binary byte for byte.

The C++ verifier checked all 2,703,421 resettable starts and
the compiled Lean verifier accepted all 21 branches in 17.93
seconds. The Lean kernel checked the same 85-context subtree
in 9.14 seconds. Its coverage theorem and the forced-move
preservation theorem use only standard axioms.

The closure exporter accepts `--merge-frontiers`. Below the
selected digit, all choices use the same local field map, so
the certificate can use the union of their pair relations.
The existing checker still verifies the transitions for each
schedule. The merged export uses 28 layer checks and 19
frontier indexes, down from 51 and 42. A separate Python scan
verified 569,840 field transitions across the ten schedules.

With separate 128-slot kernel theorems and one domain row per
packet, the merged standalone closure file is 267,242 bytes
including its axiom audit. The integrated reset-only draft with
the forced policy and initial-state proof is 469,355 bytes.
Kernel runs are in progress. Adding all existing recurrence
modules to that draft would still exceed 512 KiB.

The recurrence reduction has a standalone Lean check.
Starting from the elaborated dependencies of
`PackedCoverage.corrected_main_of_reset_words`, retaining
the needed declarations produced a 108,465-byte file.
It compiled in 9.07 seconds at 2,059,416 KiB RSS and uses
only `propext`, `Classical.choice`, and `Quot.sound`.
This checks the implication from `ResetWords` to existence
and coverage of the earliest sequence with the corrected
term boundary. The reduction can be checked separately
from the concrete reset certificate. The concrete
full-domain kernel policy check remains open.

The merged standalone closure file `CheckMergedClosure.lean`
was OOM-killed after 8 minutes 16.29 seconds at the 7 GiB
cgroup cap. A new run checks the estimated densest layers
first, uses separate 64-slot theorems, and records the last
completed layer so a failure can be localized.

A fixed-width domain codec matched every layer-five field
against the existing decoder. With eight rows per packet it
checked the dense 64-slot probe in 8.91 seconds at 2,856,104
KiB RSS. Its full payload projection is 166,329 bytes before
decoder definitions. The current grouped sparse domain is
134,854 bytes including its decoder and remains the exporter
default.

The integrated `MergedForcedReset.lean` run was OOM-killed
after 8 minutes 32.00 seconds at the 7 GiB cap. The
densest-first closure run has checked its first three
layers and is still running.

A policy decoder experiment stored an independent offset
for each row within an eight-row packet and decoded the
row relative to a shared base. Compiled Lean matched all
9,168 forced-policy rows against the existing decoder.
The 85-context kernel check took 8.43 seconds and the
464-context check took 18.88 seconds, down from 9.14 and
30.09 seconds. The packed-offset variant would bring the
reset-only draft to 525,027 bytes before the remaining
proof, so the exporter keeps its current encoding.

The bounded policy exporter starts with shortest reset paths
and takes a default move whenever rewiring keeps every
affected start within 25 moves. It rejects cycles and tracks
the longest path entering each state. The independent
verifier checks every resulting path. Export it with
`check_reset --export-reset-policy-bounded FILE` and use
`--forced` when assembling the executable check.

The exporter switched 35,659 overrides to default moves.
It accepted all 2,703,421 resettable starts, with longest
run 25. The policy has 6,378 rows, a 90,850-byte binary, and
110,502 bytes of Lean source at 16 rows per packet. The old
forced export reproduces its earlier binary byte for byte.
Compiled Lean passed all 21 branches in 18.35 seconds, and
the kernel checked the same 464-context subtree in 28.94
seconds with standard axioms only.

The smaller policy leaves room for the pruned recurrence
reduction. The 521,895-byte draft includes the merged closure
checks, initial membership, the bounded policy, and the
corrected conclusion. With closure supplied as an input,
Lean checked the full implication from policy acceptance
in 18.32 seconds. The full concrete policy acceptance
still needs a kernel proof.

The densest-first standalone closure run checked all 28
layers in 634.73 seconds at a 5.1 GiB cgroup peak.
`A284516ClosureData.closed` uses only standard axioms.
The exporter now reproduces that ordering with `--dense-first`
alongside `--merge-frontiers --separate-blocks --part-slots 64
--block-rows 1 --packed-slots --standalone`. The output
matched the checked source after removing its progress
writes and axiom audit. The 522,152-byte integrated draft
uses two domain rows per packet to fit the same proof
ordering and the recurrence within 512 KiB. Its kernel
run is in progress with policy acceptance as an input.

Native trials with a reset bound of 32, 40, or 64 switched
only eight additional defaults and increased the sparse
policy size from 90,845 to 91,184 bytes. Omitting every
state with exactly one legal move reproduced the existing
bounded policy byte for byte. The exporter keeps the
25-move bound and the overdue-digit test.

The two-row integrated proof reached the 7 GiB cap after
4 minutes 26.02 seconds. The new 521,610-byte integrated
trial uses one domain row per packet, 96-slot closure
theorems in densest-first order, and 64-row policy packets.
It still supplies policy acceptance as an input.

An additive rank that sums one contribution per digit field
cannot strictly decrease on every edge of the current
bounded policy. A native trace supplied 109 policy edges
with positive integer multiplicities whose input and output
histograms match at each field. Lean checked that exact
balance and the resulting contradiction in 11.08 seconds,
using only standard axioms. The obstruction applies to
this policy's selected edges. A search allowing interactions
between pairs of fields remains in progress.

The finite-continuation filter can now be combined with a
partial reset rank. The checker verifies a single decreasing
policy move at each ranked context and rejects unranked
contexts if they pass the continuation filter. Lean proves
`resetWords_of_viable_ranks` by strong induction on the rank.
The theorem uses only standard axioms. Kernel smoke checks
accepted a reset and a decreasing move and rejected a move
with equal ranks.

On the 464-context subtree, a scratch table of 314 ranks
checked in 27.65 seconds, compared with 28.94 seconds for
cached path replay. This checks local decreases. A compact
rank certificate and its acceptance on the full domain are
still open.

Splitting the reachable diagram wherever a subtree exceeds
464 accepted contexts yields 63,652 nonempty pieces. The
32768-edge pairwise ranking search found fits on the first
two sampled constraint sets, then hit its time limit on the
third. It did not establish a rank on all policy edges.

The 521,610-byte integrated trial with 96-slot checks hit
the 7 GiB limit after 6 minutes 35.36 seconds. The
standalone closure and recurrence proofs remain checked.

Lean now proves a two-band reset criterion. A near context
must reset within a cutoff. A far context must reach a
collision-free near context within the remaining portion
of the 25-move budget. Kernel smoke checks accepted a
transition to a near context and rejected the same move
when its target was labeled far. The soundness theorem
uses only standard axioms.

The native trace was used to try several rank granularities.
Five-move buckets still needed at least 496,736 sparse
bytes when the classification also had to distinguish
dead contexts without a deadline collision. A simpler
near/far split at five moves needed 2,980 rows and just
40,867 binary bytes, or 51,395 bytes of indexed Lean
source. Compiled Lean verified every domain branch with
that classification and the bounded policy in 25.95
seconds. Full kernel verification of the concrete
two-band check remains open.

The two-band kernel trial `lean -j1 Banded464.lean`
reused the 464-context subtree and hit the 7 GiB limit in
32 seconds. The compiled result still covers the full
domain. This kernel trial rules out using that subtree
size for the two-band replay under the current cap.

A capped native run compared two changes to the symbolic replay.
Expanding only the newest reset frontier reduced the sum of
pre-compaction row counts across 25 rounds from 4,267,014 to
2,687,563, but increased the peak from 220,710 to 224,294 rows.
Removing already resettable states from the preimage source also
increased the peak. All variants passed final inclusion.

Compacting after each digit's pull and union, while keeping the
domain, live, reset, and current preimage roots, reduced the peak
to 96,699 rows with the original reset recurrence. The combination
with frontier replay reached 94,620 rows and retained an extra
frontier root. The four per-digit trials all passed inclusion in
44.64 seconds combined at 59,672 KiB peak RSS. The original
recurrence with per-digit compaction preserves the same 39,945-row
final diagram size and needs fewer roots across rounds. The
concrete checks in this comparison ran in C++.

`compactRoots_sound` now verifies compaction with an arbitrary
list of roots. It proves that the compacted store is ready for
set operations and that every successfully remapped valid root
preserves its accepted set. The three-root round uses the same
verified remapping. A Lean kernel smoke check covered four
supplied roots, including a repeated root and the empty root.
The per-digit replay still needs to call this handoff.

`CompactPreimage.lean` verifies one digit of the compacted
predecessor computation. The step unions that digit's
restricted preimage into the accumulated result and checks
the remappings of the domain, target, carried root, and
result. Lean checked the soundness theorem using standard
axioms. A kernel smoke test accepted the zero context after
a pull for digit zero and compaction. The full digit sweep
and concrete domain replay remain open.

Lean now composes the compacted digit steps for any list of
digits. The sweep theorem carries forward each remapped root
and characterizes the result as the initial accumulator union
the specified digits' restricted preimages. It uses standard
axioms only. Kernel smoke checks on the singleton zero domain
accepted the complete sweep and rejected membership after a
sweep containing only digit one.

The first kernel trial used a digit-zero reset pull with the
full reachable-domain table. It exhausted the two-million
`cbv` step limit in 48.10 seconds at 2,677,928 KiB RSS. A retry
raises the reduction step limit to six million under the
same 7 GiB memory cap.

`compactSweepRound_sound` verifies an entire round with
compaction after each digit. The reset sweep starts with the
previous reset set in its accumulator. The live sweep runs
only on the rounds that advance the live set. The theorem
gives the same set semantics as the previous round verifier.
Kernel smoke checks passed on the singleton zero domain with
both live-sweep settings. The theorem uses standard axioms.

The full-domain digit-zero retry exhausted six million
`cbv` steps in 105.11 seconds at 4,742,716 KiB RSS. A
`decide +kernel` trial is measuring the same check without
the `cbv` reduction trace.

The full-domain `lean -j1 DomainDigitZeroKernel.lean`
trial with `decide +kernel` hit the 7 GiB memory cap
after 52 seconds. This rules out that reduction strategy for
the current single-digit check at the full reachable-domain size.

`checkTablesCompactSweep_sound` connects the per-digit
compacted round to the whole 25-round certificate verifier.
The proof shares initialization, closure, level semantics,
and final inclusion with the original verifier. Lean
checked the end-to-end soundness theorem using standard
axioms. The concrete acceptance proof for the reachable
domain is still open.

Compiled Lean accepted the complete existing
`reachable.bin` certificate with `checkTablesCompactSweep`
in 38.90 seconds at 58,784 KiB peak RSS. The full concrete
kernel check remains open.

The capped kernel profiling isolated the initial seed
operation from the first digit pull. With the full literal
table, even seeding and looking up the zero context
exhausted two million `cbv` steps. Starting with an empty
row index gave the same outcome, at 2,680,528 KiB peak
RSS. A separate compaction of just the initial domain
also exhausted the same step count. The first-digit
benchmark therefore includes substantial work before the
predecessor traversal.

A native replay tested compacting after a digit only once
the table exceeded a threshold, while still compacting
at each round boundary. At 60,000 rows, full inclusion
passed with the same 96,699-row peak as unconditional
per-digit compaction. The number of compactions fell from
375 to 155, and the total rows copied fell from 16,513,437
to 8,160,585. These are native measurements on the
existing certificate.

The native compacted replay measured 118 memoized
source-target pairs for the first digit-zero reset pull.
Across the full schedule, live pulls had a median of
18,242 pairs and reset pulls had a median of 11,449.
The largest pull used 64,913 pairs. The small first
pull is useful for measuring table access independently
of the larger late-round checks.

`PullQuery.lean` checks an exact single-digit preimage
using independent source, target, and result row readers.
Its soundness theorem connects the checked query to the
ordinary table semantics. A second theorem relates the
lazy fixed-size block reader to materialized tables.
The kernel checked the digit-zero query against the full
5,110-row source, the singleton reset target, and the
65-row output in 34.67 seconds at 1,981,172 KiB RSS
using a prototype 32-row block reader.
The follow-up check verified the block layouts and the
exact preimage theorem for every context in 34.42 seconds
at 1,892,020 KiB RSS. Its only axioms are `propext` and
`Quot.sound`. This certifies the first digit-zero pull.
The larger late-round queries and the full composition
remain open.

The recursive lazy reader also accepted the round-three
digit-zero reset pull in 47.97 seconds at 2,492,816 KiB
RSS. The query has 669 distinct nonterminal pairs and
37,002 recursive calls without explicit memoization.
A kernel-verified HashSet memo prototype timed out at
120 seconds on this same query and on the round-six query.
The prototype's acceptance-implies-recursive-acceptance
theorem and its singleton smoke checks passed.

`checkPullChildren_checked` and `checkPullBatch_checked`
allow row checks to consume a separately verified index
of lower-layer triples. The result can feed the next
layer without kernel evaluation of the memo-building
computation.
A round-three kernel test checked 20 distinct triples
below the root as one batch, then used the certified
checkpoint in a separate root proof. The composed
query passed in 50.56 seconds at 2,503,076 KiB RSS
using only `propext` and `Quot.sound`.

The native schedule produced 8,444,694 nonterminal pairs.
Of these, 7,469,390 had a nonempty result. Sorting the
pairs per layer and varint-encoding reference deltas
produced a 20,980,052-byte pair stream. With
`xz -T1 -6`, the pair-only stream was 4,011,076 bytes
and the stream including output references was 13,440,936
bytes. Keeping only nonempty results yielded 11,838,964
compressed triple bytes. The explicit layer trace exceeds
the 1,850 KiB proof limit before including any Lean code.

A second row reader uses fixed-width fields packed into
natural-number literals. Lean verifies that the reader
agrees with the materialized table, including padded rows
and out-of-range fields. On the round-three query, the
packed reader reduced the prototype kernel run from
47.97 seconds at 2,492,816 KiB RSS to 26.61 seconds at
1,740,260 KiB. Both exact round-six variants timed out
at 120 seconds.

For a reset lower bound, `checkPullUnderQuery_sound`
allows an output diagram to omit predecessors. It checks
only branches accepted by the supplied output. The
round-six digit-zero output passed this check with the
32-row literal reader in 100.30 seconds at 4,539,016
KiB RSS. The full certificate still needs checked
coverage of the live set.

The round-nineteen digit-zero pull reached 64,913 distinct
nonterminal pairs and produced a 14,534-row output.
Its fixed-width input, target, and output files total
524,752 bytes even after each is compressed with
`xz -T1 -6`. That is already larger than the submission
limit for a single saved pull.
The packed reader and one-sided checker together proved
that every context accepted by the round-six output
belongs to the true preimage. This concrete kernel proof
took 76.36 seconds at 3,338,364 KiB RSS and uses only
the standard axioms.

The coverage proof now accepts unbounded reset reachability.
The pumping arguments use the existence of a reset word and
discard its length. The earlier bounded theorem remains
available through a wrapper. Lean also verifies a descent
criterion where a legal word may increase the potential
before ending at a viable context of strictly smaller
potential. Strong induction supplies the complete reset
word. Both the coverage and descent theorems use only
the standard axioms.

The native graph shows that the potential ordered by the
number of pending nonzero obligations, their remaining
time, and the residual ages admits local descent on every
returning context other than reset. The numbers still
without a descent after one through six moves were
276,820, 11,961, 812, 26, 4, and 0. The search restricted
both endpoints to the exact returning set, and required
no stored policy or rank table. Compiled Lean is checking
the candidate with the four-step viability test.

The 10,999 nonreturning contexts without an immediate
deadline collision form a 3,081-row diagram in the
original field order. Its raw certificate is 85,356
bytes. A checked exclusion diagram for these contexts
could avoid recalculating viability during every local
descent.

`check_reset --export-reset-exclusions FILE` reproduces the
3,081-row exclusion diagram byte for byte. Its SHA-256 is
`ddbc83441f60caf73230d6fcf1764b4502649bea0c9f923986b78681510fa85d`.
Compiled Lean checked all 10,999 exclusions with the
four-step viability test. The exclusion descent theorem
then permits collision-free contexts outside that diagram
to be used directly, including as the endpoints of
descent moves. Lean verifies the theorem with standard
axioms. The reader-based lookup is axiom-free.

The original compiled descent run passed nine of 21
top-level branches before its 240-second time limit. Its
first branch took 66.84 seconds. The version using the
exclusion diagram took 65.26 seconds on that branch. The
kernel trials `lean -j1 Descent464.lean` and
`lean -j1 Exclusion464.lean` both hit the 7 GiB cap in
about 27 seconds on the same 464-context subtree. The
second trial used the packed exclusion reader.

Native measurements also tested compressing the excluded
contexts by age signatures. Identifying nonpending ages
that remain unavailable for all four viability steps left
10,859 signatures with no overlap among returning states.
Keeping only the pending fields and the zero field left
4,111 signatures, but only 503 excluded contexts could
be distinguished from returning states that way.

A routine that chooses zero unless a digit is due returned
to reset in at most 20 moves on 1,354,212 returning
contexts. Reusing an available nonzero digit to fill a
single gap increased that to 1,813,607. The remaining
889,814 returning contexts still require a descent
argument or a separate reset witness.

`PackedDescent.lean` checks the same descent criterion
with five bits per field. Lean proves that packed moves,
the potential, the exclusion lookup, and the domain
traversal agree with their tuple-based counterparts.
The final implication to reset reachability uses only
the standard axioms.

The standalone compiled packed checker accepted all
10,999 exclusions and all 21 reachable-domain branches
in 12.14 seconds. The first branch took 1.64 seconds,
compared with 65.26 seconds for tuple-based exclusion
descent. Kernel reduction also accepted the previously
failing 464-context subtree in 14.85 seconds at a scope
peak of 2.6 GiB, and a 2,106-context subtree in 27.06
seconds at a scope peak of 5.2 GiB. These peaks are the
memory charged to the capped scopes. The full-domain
kernel proof remains open.

The native graph uses 449 distinct lexicographically
first shortest descent words across all returning
nonreset contexts. There are 10 distinct one-move words
covering 2,426,600 contexts, 73 two-move words covering
264,859, and 366 longer words covering 11,961. The
longest length is six. This sizes the candidate witness
family for a symbolic coverage check.

The packed word checker computes descents of at most two
moves, then looks up a longer word where needed. It
executes each supplied word and checks both eligibility
and strict rank decrease at its endpoint. The soundness
theorem uses only standard axioms.

`check_reset --export-descent-overrides FILE` reproduces
the candidate dictionary and its choice diagram for the
11,961 contexts that need more than two moves. It uses
366 words and 1,207 rows. The binary is 13,233 bytes
with SHA-256
`5941aabafaad9c44bd174032595bcfa294136af1e9f44f943052dd8afcb035ac`.
`export_descent_words.py` renders it in 42,279 bytes of
Lean source, with sparse rows loaded in blocks of 64.

Compiled Lean verified the exclusions and all 21 domain
branches with these words in 11.42 seconds. A kernel
smoke test checked a context where the two-move search
fails and the supplied six-move word succeeds. The
2,106-context kernel subtree passed in 27.25 seconds,
close to the 27.06 seconds for the six-move search.

A diagram supplying words to all returning nonreset
contexts used 208,351 sparse bytes before the word list.
Greedy reassignment of the longer witnesses reduced the
two-move fallback dictionary to 297 words and increased
the diagram to 13,294 sparse bytes. Combining input
fields into one independent product per word gave a
universal rank decrease, collision-free output, and
disjointness from exclusions for 137 words covering
1,354 of their assigned contexts. The actual field
correlations matter for a symbolic certificate.

### Standalone size and kernel replay

The single-file assembly with the merged closure frontiers, the exclusion
diagram, the long-word overrides and the coverage proof is 510,266 bytes.
The 457,331-byte probe with closure supplied as a hypothesis and the closure
frontier blocks omitted elaborates in 24.06 seconds at a scope peak of 705 MiB.
Lean checks the corrected coverage theorem with standard axioms when initial
membership, closure, exclusion rejection and descent acceptance are supplied.
The measured size includes the closure blocks and still leaves those four
premises in the final theorem.

A direct `decide +kernel` replay of the 10,999 exclusions with
`checkDiagramStates Excluded.tables 10 1 (fun state => !viable 4 state)`
hit the 7 GiB scope limit after 25.39 seconds. The short-circuit exclusion
lookup, proved equivalent for readers whose zero reference has zero
children, preserved the 2,106-context descent result. It took 31.94 seconds
at a 5.2 GiB scope peak, versus 27.25 seconds for the original lookup.

Splitting the exclusion replay at the first field into 21 separate kernel
theorems also hit 7 GiB after 25.85 seconds. That run started with the largest
branch, which contains 1,335 excluded contexts. The full exclusion replay and
the full descent replay remain open under the checker limits.

The initial-membership probe using the array-backed table and
`decide +kernel` ran out of its 38-second test window at 4.9 GiB.
The half-time review parked the problem because the available route still
requires a full kernel replay of the reset certificate.
