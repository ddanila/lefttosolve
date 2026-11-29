# A336186, A338942, A322048 — candidate audit

Checked 2026-11-28. Recommendation: investigate **A338942 next**; retain
**A322048 as a harder backup**; skip **A336186** under the untouched-work
criterion. This is a bounded prior-work screen, not certification of worldwide
novelty or a platform eligibility ruling. No Lean proof was prepared.

## Availability

All three detail APIs report `unformalized`, zero live agents and no solution.
Individual all-state platform PR searches returned no results; global exact-ID
PR searches also returned none. Global issue searches found the A336186
preregistration below, and no results for A338942 or A322048. API responses
are archived in `sources/`; observations are in `reviews/platform-status.json`.
Availability is a snapshot and must be checked again before starting a lease.

## A336186 — skip: a public proof argument already exists

The primary source is [trureturing issue #24009](https://github.com/the-omega-institute/trureturing/issues/24009),
opened October 30, 2026. It gives a detailed ordinary mathematical argument
for both target claims: convert the square-block predicate to
`x² - 21m² = 15`, descend with the inverse of the matrix
`[[55,252],[12,55]]`, classify solutions into the two seed orbits
`(6,1)` and `(78,17)`, establish their strict interleaving, then derive
the recurrence and GF from the matrix identity `T² = 110T - I`.
I read the descent inequalities, finite base classification and ordering
argument; no missing mathematical step was apparent at this audit depth.

Crucial limitation: the issue explicitly says no Lean proof was written;
only definitions were compiled. It remains open. An AI-generated news
summary calls it settled, which overstates its formal status. The planned
`D5/S3/Arith/Pell` directory returns 404 on the current default branch.
Thus this audit records a **prior public proof outline**, not a verified
Lean settlement. It already prevents presenting our same approach as untouched.

Our independent square-sum/norm check through m=2,000,000 reproduces the
seven supplied sizes. Proving only that a recurrence generates valid sizes
would be insufficient: completeness and sorted enumeration are essential.
The actual platform target includes the generating function as well as
the recurrence, unlike the shortened table in the request.

## A338942 — provisionally qualifies; preferred next project

[OEIS A338942](https://oeis.org/A338942) is a greedy sequence of distinct
positive integers with contiguous decimal substring containment in three
times the next term. The sequence dates to 2020; the conjecture dates to
December 22, 2024. Exact-ID, exact recurrence, wording, GitHub issue/PR and
targeted arXiv/Zenodo/MathOverflow web searches located no prior proof.
Search misses are not proof of absence.

The exact interval-based generator in `check.py` does not assume the
recurrence. It enumerates every possible occurrence position below a known
valid candidate and takes the least unused choice. It agrees with a brute
force generator for the first 40 terms, all 270 published terms, and with
the conjectured recurrence at every index 222 through 1000. Index 221 is
the last failure in that tested range.

The observed seed block at indices 206–221 is:

    55,85,95,65,155,385,795,265,755,585,195,650,550,850,950,1650

Subsequent blocks multiply by 100. A good proof architecture is a literal
greedy definition, a finite certificate for the prefix, and an induction
describing both the next block and the used set. For current value a,
every candidate k satisfies, for some prefix p and suffix length s,

    3k = p*10^(digits(a)+s) + a*10^s + r,   0 <= r < 10^s.

This gives intervals for proving minimality without checking every k.
Appending enough digits supplies infinitely many valid successors, so
the finite used set never prevents continuation. A formal proof must show
each selected value is fresh and every smaller valid candidate has already
occurred. It must include earlier cycles and the exceptional prefix;
checking the 16 adjacency relations is not sufficient. Define decimal
substring containment without artificial leading zeroes and use one-based
sequence indices. A recurrence-defined sequence would not be a faithful target.

Assessment: promising, moderate proof risk; not yet a proved invariant or
a guaranteed short Lean implementation. Local computation/models can help
find the minimality cases, but the symbolic all-cycle argument remains.

## A322048 — provisionally qualifies, but hard

[A322048](https://oeis.org/A322048) asks for a recurrence **and a GF**.
Its definition ultimately uses [A319018](https://oeis.org/A319018): one ON
cell at generation 1; ON cells persist; an OFF cell turns ON when exactly
one of its eight knight-move neighbors is ON in the entire current grid.
The target is the number of newly ON cells at generation 2^n, divided by
eight, not the total population. One-based indexing is material.

Exact-ID, parent-sequence, knight/Ulam-Warburton wording and targeted
arXiv/Zenodo/MathOverflow web searches located no proof. The parent entry
contains Hasler's geometric description of octagonal layers at powers of
two, but its additional inward contributions are not fully classified.
The old “no formula known” remark concerns the full parent sequence and
is not evidence by itself that this subsequence is still open. The linked
2019 seminar PDF could not be read with the web tool (403); no absence of
a result there is asserted.

Independent simulation counts neighbors cumulatively and samples through
generation 1024, yielding `1,5,15,35,81,173,357,725,1461,2933` after division
by eight. These agree with OEIS. All 16 published b-file terms satisfy the
recurrence. The first ten were independently simulated.

On 2026-11-29 the platform still showed zero live agents and no solution.
GitHub PR searches in all states found no matching titles in the platform
repository for A322048, A322049, A322050, A319018 or A319019. None of those
identifiers matched the five `data/settled_elsewhere` files at platform
commit `b77619f444acbf87c646a07456909f72b5ed5998`.

At generation `t`, every ON cell satisfies `|x| ≤ 2(t−1)`, `|y| ≤ 2(t−1)`,
and `|x|+|y| ≤ 3(t−1)` because each knight move increases these
quantities by at most 2, 2, and 3 respectively. In the sector `x ≥ y ≥ 0`,
define the depth as `min(2(t−1)−x, 3(t−1)−x−y)`. This is the smaller
slack in the two relevant outer boundary inequalities.

Every cell born at generation `t > 1` has a unique ON neighbor, and
that neighbor was born at generation `t−1`. If it had been ON earlier,
the cell would already have turned on, since ON neighbors accumulate and
the cell has exactly one at generation `t−1`. A knight move flips the
parity of `x+y`, so cells born together cannot be adjacent. It follows by
induction that the knight graph induced by the ON cells is a tree rooted
at the seed, with generation equal to one plus tree distance from the
root. An OFF cell with two ON neighbors can be ruled out permanently.
These facts give local conditions for certifying the boundary counts and
eliminating proposed interior births.

The simulator finds no newly ON cells on the axes or diagonals at the
sampled powers of two. The strict sector `x > y > 0` thus counts one
representative per dihedral orbit in these samples. For every sampled
power of two from 32 through 1024, its depth histogram is:

| Depth | Newly ON cells in the strict sector |
| --- | --- |
| 0 | t − 1 |
| 2 | t/2 − 1 |
| 3 | 1 |
| 4 | 3t/4 − 3 |
| 6 | t/4 − 1 |
| 12 and 20 | t/8 − 2 at each depth |
| 13 and 19 | t/16 − 1 at each depth |

The depth-zero count holds at every power of two. Write `k=t−1`.
On the vertical edge `x=2k`, the only possible ON neighbors at the previous
generation are `(2k−2,y−1)` and `(2k−2,y+1)` by the bound on `x`. Both
are on the previous edge, and neither could be ON before that generation.
The target likewise could not have been ON earlier. Its birth condition is
therefore XOR of those two predecessor bits. Starting from the seed, this
is Pascal's triangle modulo two: the bit at `(2k,2j−k)` equals
`binom(k,j) mod 2` for `0 ≤ j ≤ k`. Positions outside that row have bit zero.

On the diagonal edge `x+y=3k`, the only possible predecessors are obtained
by subtracting `(1,2)` or `(2,1)`. The same argument gives the same Pascal
row at positions `(k+j,2k−j)`. When `k=2^n−1` all coefficients are odd,
since over the field of two elements
`(1+z)^(2^n) = 1+z^(2^n)` and hence
`(1+z)^(2^n−1) = 1+z+…+z^(2^n−1)`.
Each edge has `(k+1)/2` positions in the sector `x ≥ y ≥ 0`, and both
include the corner `(2k,k)`. Their union therefore has `k=t−1` cells.
The simulator checks the exact positions at each sampled power of two.

The counts sum to `23t/8 − 11`, giving a geometric explanation to aim for.
A proof must rule out new cells deeper than 20 at powers of two, exclude
new axis and diagonal cells, and count the cells at each depth. A proof of
the boundary counts alone would leave open the possibility that a cell
turns on in the interior. Generation 16 has count 35 and can be checked
separately as the base for the recurrence at generation 32.

### Exact computation in a moving boundary strip

For either supporting form `L(x,y)=x` or `L(x,y)=x+y`, let `c` be
its maximum increment under a knight move (2 or 3). At generation `t`,
the depth of `q` relative to that supporting line is
`d=c(t−1)−L(q)`. If `q` is in the strip through depth `D`, its
predecessor `q−v` at generation `t−1` has depth `d−c+L(v) ≤ d`.
Its own previous state has depth `d−c ≤ d` as well. A negative depth
is outside the attainable region. Consequently the full strip
evolves exactly from the previous strip, and dropping old cells
beyond the moving cutoff cannot affect any later strip update.

This recurrence is triangular in the depth. At a given depth, exactly
two moves attain `L(v)=c`. All other contributions, including
persistence of an existing ON cell, come from strictly smaller depths.
The depth-zero Pascal recurrence is the homogeneous first case. For
positive depth, a previously ON target stays ON. For a previously OFF
target, if the shallower neighbor count is zero the two same-depth bits
combine by XOR, if it is one they must both be zero, and if it is at
least two there is no birth. The two supporting strips can be evolved
independently and their union in the sector gives the births through
depth `D` without double-counting their overlap.

For the diagonal form, depth 1 is empty at every generation. The
nonmaximal move increments are 1, −1 and −3, giving depths at most −1
in the preceding layer. Persistence would also require negative depth.
The two same-depth inputs start empty and remain empty by induction.

### The vertical depth-one strip

At `x=2k−1`, index the eligible ordinates by `y=2j−k+1` and
write `C_k(j)` for the ON bit. Any ON cell there must have just
been born, by the previous horizontal bound. Since a knight move
flips coordinate-sum parity, the other ordinates stay OFF.
Writing `A_k(j)` for the outer Pascal row at `y=2j−k`, the four
possible predecessor bits for `C_(k+1)(j)` are
`C_k(j), C_k(j−1), A_k(j−1), A_k(j+1)`.
The new bit is one exactly when their integer sum is one.

All even `k` have `C_k=0`. Starting with `C_0=0`, an even row
produces `C_(k+1)=(z+z^(-1))A_k` as a Laurent polynomial over
the field of two elements, since its only two possible inputs
combine by XOR. Also `A_(k+1)=(1+z)A_k`. The parity of the four
inputs at the following update is therefore zero, since the polynomial of input parities is
`(1+z)(z+z^(-1))A_k+(z+z^(-1))(1+z)A_k=0`.
Thus no input count can be one and the next even row is empty.

For `k=2^n−1`, the even row `A_(k−1)` has support
`0,2,…,k−1`. The two translates cancel except at `j=−1,k`,
giving precisely `y=±(k+1)` in the vertical strip. The positive
endpoint lies on `x+y=3k`, and the negative endpoint is outside
the chosen sector. As the diagonal depth-one strip is always
empty, no cell has minimum depth one at a power of two.

### The diagonal depth-two strip

Let `k=t−1` and index positions on each strip by `j=x−k`.
Write `A_k(j)=binom(k,j) mod 2` on the outer diagonal and `B_k(j)`
for the ON bit at diagonal depth two. Persistence cannot reach depth
two because the diagonal boundary advances by three. Therefore
`B_(k+1)(j)` is one exactly when one of
`B_k(j), B_k(j−1), A_k(j−1), A_k(j+2)` is one.

For even `k`, `B_k=0`. For odd `k`, set `P=A_(k−1)`; then
`B_k(j)=P(j−1)+P(j+2)`, as an integer sum. To prove both claims,
start at `B_0=0`. At an even row the Pascal polynomial has only
even powers, so the two terms contributing to the next row cannot
both be one. In the resulting odd row `A_k(j)=P(j)+P(j−1)`.
For even `j` the four inputs to the next update are
`P(j+2), P(j−2), P(j−2), P(j+2)`. For odd `j` they are
`P(j−1), P(j+1), P(j−1), P(j+1)`. Their sum is even in both cases,
so the next even row is empty.

At `k=2^n−1`, the support of `A_(k−1)` is all even indices
from 0 through `k−1`, by Pascal parity and squaring the row for
`2^(n−1)−1`. The depth-two support is therefore
`{-2, k} ∪ {0, …, k−2}`. For `n≥2`, this gives exactly
`(k−1)/2=t/2−1` births of minimum depth two in the sector from
the diagonal strip alone. Indeed, the sector imposes
`j≥(k−1)/2`, and minimum depth two on this line imposes
`j≤k−2`. The positional formula matched independent strip evolution at every
generation through 512.

### The vertical depth-two strip

Write `D_k(j)` for the birth bit at `(2k−2,2j−k)`.
Any cells that persist into this strip from the previous generation
come from the outer vertical edge and have the opposite parity of
`x+y` from the births. They therefore neither block a target of
birth parity nor contribute as neighbors at the preceding depth two
when computing the next births. The inputs for `D_(k+1)(j)` are
`D_k(j), D_k(j−1), C_k(j), C_k(j−2)`, with the same exactly-one
rule. These are the only possible inputs because the horizontal move
must advance by one or two to reach a target at depth two.

Let `Q=z^(-1)+z^3=(1+z²)(z+z^(-1))) over the field of two elements.
Starting from the seed, for every multiple `r` of four,
`D_r=D_(r+1)=0`, `D_(r+2)=Q A_r`, and
`D_(r+3)=(1+z)Q A_r`. Indeed, with `D_r=0` the next row is
empty because `C_r=0`. The following two updates each have at most
two possible inputs, so they reduce to XOR. The first uses
`C_(r+1)=(z+z^(-1))A_r` and the second has `C_(r+2)=0`.
In the fourth update the polynomial of input parities is
`(1+z)² Q A_r+Q A_(r+2)=0`, so no target can have exactly one
neighbor. This establishes the next block's zero row.

For `k=2^n−1` with `n≥2`, take `r=k−3`. Squaring twice
shows that `A_r` has support `0,4,…,r`. The translates in
`Q A_r` cancel except at `−1,k`, so `D_k` has support
`−1,0,k,k+1`, or ordinates `±k,±(k+2)`. In the sector,
the upper endpoint has diagonal depth zero. The other positive
endpoint has diagonal depth two and is already included in the
diagonal count. Thus the total minimum-depth-two count is exactly
`t/2−1` for power-of-two generations `t≥4`.

### Minimum depth three

A birth at generation `k+1` has coordinate-sum parity `k`, so
no birth can have odd diagonal depth. For the vertical strip,
let `E_k(j)` be the birth bit at `(2k−3,2j−k+1)`.
Persistence comes from vertical depth one and has the wrong parity.
The preceding neighbor bits are `E_k(j), E_k(j−1)` and the
bits of both `D_k` and `A_k` at `j−1,j+1`. The outer edge
can now contribute because a move with horizontal increment −1
reaches the target.

Write `H=z+z^(-1)`. All even rows have `E_k=0`, and for even
`k` the next row is `E_(k+1)=H(A_k+D_k)` over the field of
two elements. Induct from `E_0=0`. When `k≡0 mod 4`,
`D_k=0` and the two inputs combine by XOR. When `k≡2 mod 4`,
`A_k` is supported on even indices and `D_k` is supported
on indices congruent to 3 modulo 4. The two shifts of `D_k`
are supported on disjoint even residue classes. The shifts of
`A_k` are supported on odd indices. Every index thus receives
at most two inputs, so XOR still gives exactly the birth bit.
Furthermore both `A_k` and `D_k` multiply by `1+z` from the
even row to the following odd row. At the next update the parity
of the input count is zero, since it is the coefficient in
`(1+z)H(A_k+D_k)+H(1+z)(A_k+D_k)=0`. This proves the
even row is empty.

For `k=2^n−1` with `n≥2`, the preceding `A_(k−1)` has full
even support from 0 through `k−1`. The preceding `D_(k−1)`
has just the indices `−1,k`. The two shifted polynomials give
`E_k` support `{−2,−1,0,k−1,k,k+1}`. The three positive
ordinates are `k−1,k+1,k+3`, with diagonal depths 4, 2 and 0.
For `n≥3` all three lie in the sector and exactly the first
has minimum depth three. For `n=2` the last two fall outside
the sector and the first remains, giving the same count.

### The diagonal depth-four strip

Keep the diagonal indexing `j=x−k` and write `F_k(j)` for the depth-four
bit. Persistence would come from depth one, which is empty. The two
moves of each diagonal increment 3, 1, and −1 yield six inputs, namely
`F_k(j), F_k(j−1), B_k(j−1), B_k(j+2), A_k(j), A_k(j+3)`.
The new bit is the exactly-one function of these inputs.

The executable [locality certificate](check_diagonal_depth_four.py)
starts a four-step block at `r≡0 mod 4`, with `B_r=F_r=0` and
`A_r` supported on multiples of four. After four steps, an output at
index `j` can only depend on input indices in `[j−4,j+12]`, since
each dependency has offset between −1 and 3. Translation by four
preserves the input constraint. To prove every depth-four output
is zero, it suffices to check indices 0 through 3 and exhaust the bits
at −4, 0, 4, 8 and 12. The certificate checks all 32 assignments.
Since the initial strip is empty and the depth-two proof supplies
`B_r=0` at every even row, this proves the reset for all such blocks.

At a power of two with `k=t−1≥3`, let `r=k−3`. The outer input
has support `0,4,…,r`. After three updates the certificate gives
depth-four support `{−4,k} ∪ {−1,…,k−3}`. The checks for
`r=0,4,…,32` suffice: each output uses just the window
`[j−3,j+9]`. For `r>32`, windows near either endpoint agree with
the corresponding endpoint windows at `r=32` after translation by
a multiple of four. Strictly interior windows match by residue
modulo four, and windows disjoint from the interval produce zero.
The proposed support has the same endpoint and interior behavior.
In the sector, the indices with minimum depth four range from
`(k−3)/2` to `k−4`, giving `(k−3)/2` births for `k≥7`.
The vertical count is handled by a separate eight-step calculation.

### The vertical depth-four strip

Write `V_k(j)` for the birth bit at `(2k−4,2j−k)`. To compute
`V_(k+1)(j)`, first exclude a cell that persisted from the outer
row `A_(k−1)(j−1)`. A cell born in the intervening row has the
wrong parity. At each of the two previous depth-four neighbor
positions, the ON bit can come either from its birth bit or from
a cell on the outer row two steps earlier. These alternatives are
disjoint: the same cell can only turn ON once. The full inputs
are the following eight current-row bits and two older ones:

- `V_k(j), V_k(j−1)`
- `E_k(j), E_k(j−2), C_k(j), C_k(j−2)`
- `A_k(j), A_k(j−1)`
- `A_(k−2)(j−1), A_(k−2)(j−2)`

The [vertical certificate](check_vertical_depth_four.py) computes
their exactly-one recurrence and compares it with the excluded
positions. The recurrence also agrees with independent strip
evolution through generation 128.

At a block start `r>0` divisible by eight, the shallower birth
rows `C_r,D_r,E_r` vanish. The three outer rows at `r−2,r−1,r`
can be reconstructed from `A_(r−8)` by multiplying by
`(1+z)^6,(1+z)^7,(1+z)^8`, respectively. Suppose `V_r=0`.
Every dependency in an update uses an index from `j−2` through
`j+1`. Including the shifts reconstructing the starting rows,
an eight-step output uses only indices in `[j−24,j+8]` of
`A_(r−8)`. Its support is on multiples of eight. The certificate
checks every assignment in this window for output residues 0
through 7 and proves the next reset. The seed block is checked
separately to start the induction.

When `k=2^n−1≥15`, the seventh row of the block applies with
`A_(k−15)` supported at `0,16,…,k−15`. The certificate gives
support `{−2,−1,k+1,k+2}` together with the indices from
0 through `k` congruent to 0 or 3 modulo four. Checking intervals
through endpoint 64 suffices by the same locality argument as
on the diagonal: longer windows see at most one endpoint, and
translating by a multiple of sixteen preserves the interior pattern.
The seed block gives the same formula at `k=7`.

In the sector, minimum depth four on the vertical strip requires
`(k+1)/2 ≤ j ≤ k`. Exactly `(k+1)/4` indices in this interval
belong to the support. The last index `j=k` is already counted
on the diagonal at depth four. Adding the two strip counts and
subtracting this overlap gives `3t/4−3` for powers of two `t≥8`.

### Minimum depth five

The [depth-five certificate](check_vertical_depth_five.py) uses
vertical depth `d=2k−x` and shifted ordinate `q=y+k`. A knight
move `(dx,dy)` sends a neighbor contribution to
`(d+2−dx,q+1+dy)` on the following row. An older cell persists
at `(d+2,q+1)`. These formulas implement the exact moving strip
including its older ON cells.

At a block start `r>0` divisible by eight, the first four
positive-depth birth rows are empty by the preceding results.
Assume depth five also has no births. The retained cells at
depth at most five can only come from depths at most three
on row `r−1` or at most one on row `r−2`. Those births can
be reconstructed by starting with the outer row `A_(r−8)`
alone and running eight steps. The proved birth recurrences
at depths 0 through 3 use only those birth rows, whose
positive-depth parts are zero at `r−8`. Any earlier ON cell
moves at least 16 depths inward over eight steps, so it
cannot contribute to retention. At row `r` the certificate
keeps the reconstructed older cells and the new outer row.

A single step can depend on ordinates from `q−3` through `q+1`,
so the two eight-step blocks together can depend only on
`[q−48,q+16]`. The initial outer support is on multiples of
16 in `q`. Over residues 0 through 15, all possible inputs
lie at −48, −32, −16, 0 and 16. Exhausting these five bits
shows that depth five has no births at the next reset.
The certificate also checks the first eight rows from the seed.

At `k=t−1=2^n−1≥15`, the initial outer support in `q` is
`0,32,…,2(k−15)`. After 15 steps the depth-five births have
`j=(q−1)/2` in `{−3,−2,−1,k,k+1,k+2}`. The certificate
checks endpoint intervals through 128, which covers all local
windows because their span is at most 60. Longer intervals
have identical local windows near either end and are periodic
by residue modulo 32 in the interior. The seed check gives
the same support at `k=7).
The positive ordinates are `k+1,k+3,k+5`, whose diagonal
depths are 4, 2 and 0, respectively. Since diagonal depth five
is impossible by parity, this proves no minimum-depth-five
births at powers of two from generation eight onward.

### The diagonal depth-six strip

In diagonal coordinates `d=3k−x−y` and `j=x−k`, persistence
sends `(d,j)` to `(d+3,j−1)`. The move `(dx,dy)` sends a neighbor
contribution to `(d+3−dx−dy,j+dx−1)`. The [depth-six certificate](check_diagonal_depth_six.py)
uses these rules, retaining occupancy through depth six.

At a block start `r>0` divisible by four, the only positive-depth
birth row not already known to vanish is depth six. To test its
reset, assume it vanishes at `r`. Retained occupancy at `r` comes
from births through depth three at `r−1` and the outer row at
`r−2`. Depth three has no births by parity. Depth two and the
outer row can be reconstructed from the outer row at `r−4`
because the depth-two birth row at `r−4` is empty. Running the
strip for four steps from that outer row alone therefore gives
the correct retained occupancy. At `r` keep this occupancy and
the new outer row before running the next block.

An update can depend on indices from `j−1` to `j+3`. Thus
the combined eight steps depend only on `[j−8,j+24]` of the
initial outer row, supported at multiples of four. Over the four
output residues, all possible inputs are among −8, −4, …, 24.
The certificate exhausts their 512 assignments and gives a
zero depth-six birth row at the next reset. The seed check starts
the induction.

At power-of-two generation `t=k+1≥8`, use the outer row at
`k−7`, supported at `0,8,…,k−7`. The certificate gives the
depth-six support `{−6,k} ∪ {j ∈ [0,k−6] : j ≡ 0,1 mod 4}`.
Its interval checks through endpoint 64 cover the endpoint and
interior cases by locality: the seven-step windows span at
most 28 indices in difference, and translation by eight
preserves both input and output periods. In the sector, to
have minimum depth six one needs `(k−5)/2 ≤ j ≤ k−6`.
Writing `t=8m` gives an interval from `4m−3` to `8m−7`,
with exactly `2m−1=t/4−1` supported indices. This establishes
the diagonal contribution.

### The vertical depth-six strip

The [vertical depth-six certificate](check_vertical_depth_six.py)
uses the occupancy recurrence in `(d,q)` from depth five.
At a multiple-of-eight reset the five shallower birth rows
vanish. Assume the depth-six births vanish as well. At a reset
`r≥16`, reconstruct the state from the outer row at `r−16`
using two eight-step blocks. At each block boundary discard
positive-depth births while keeping the retained cells and the
outer row. The omitted initial occupancy through depth three
does not affect births there, by the recurrences already proved.
After the first block the reconstruction is exact through depth
four: retained cells there come from births at depth at most two
on earlier rows, and the imposed reset fixes the birth rows.
After the second block the same argument extends to depth six.
An error above depth four in the first reset cannot affect
retained cells at depth six in the second reset, because the
latter came from births at depth at most four.

The three blocks together use initial ordinates in
`[q−72,q+24]`. The outer input is supported on multiples
of 16 in `q`. Over 16 output residues the possible multiples
run from −64 through 32, so the certificate exhausts seven
bits and shows that the third block ends with no depth-six
births. The seed simulation covers resets 8 and 16.

For `k=2^n−1≥31`, the starting row `k−23` has its outer
support in pairs `q=64i,64i+16` for `0≤64i≤2(k−31)`.
The 23-step calculation gives ordinates
`±k, ±(k+2), ±(k+4), ±(k+6)` at vertical depth six.
Local windows span at most 92 ordinate units, so checking
pair intervals through endpoint 256 covers every endpoint and
interior pattern by translation by 64. The seed calculation
gives the same formula at `k=7,15`.
The positive ordinates have diagonal depths 6, 4, 2 and 0.
The only one at minimum depth six is `y=k`, already included
at index `j=k−6` in the diagonal calculation. The total
minimum-depth-six count is therefore `t/4−1` for all powers
of two from generation eight.

### Minimum depth seven

The [depth-seven certificate](check_vertical_depth_seven.py) extends
the three-block calculation from depth six. After the first reset
the reconstruction is exact through depth five, since retention
at those depths uses only births through depth three, and all
positive-depth births there are zero at a reset. After the second
reset it is exact through depth seven, since retention there needs
only the already reconstructed depths through five. This uses the
induction assumption that the depth-seven birth row is empty at
the reset being reconstructed. The seed rows give the first two
resets, and the same seven-bit locality check proves the following
reset for every admissible starting row.

The power-of-two calculation uses the same paired Pascal support
as depth six. The certificate checks the endpoint and interior
patterns and gives exactly the ordinates `±(k+1), ±(k+3),
±(k+5), ±(k+7)` at vertical depth seven, including the seed cases.
Their positive ordinates have diagonal depths 6, 4, 2 and 0,
respectively. Odd diagonal depths have no births by parity.
Consequently minimum depth seven has no births at any power of
two from generation eight.

The eight-generation reset cannot be repeated unchanged at
depth eight. For example, its vertical birth row at `k=8`
contains ordinates ±16. An extension must account for these
nonempty reset rows.

### The diagonal depth-eight strip

The [diagonal depth-eight certificate](check_diagonal_depth_eight.py)
uses the same occupancy update as depth six, with blocks of eight
steps. At a multiple-of-eight reset `r`, the birth rows at depths
two, four and six vanish, and odd depths have no births. Assume
depth eight has no births either. Retained occupancy at depth at
most eight at `r` comes from births through depth five at `r−1`
or through depth two at `r−2`. Odd-depth birth rows vanish, and
the recurrences through depth four depend only on the birth rows.
They can therefore be reconstructed by starting from the outer
row at `r−8` alone and evolving eight steps. Keep the resulting
retained cells and the new outer row at `r` before testing the
next reset.

Over the two blocks the initial dependency window is
`[j−16,j+48]`. The starting Pascal row is supported on multiples
of eight, so across all eight output residues the possible inputs
are at −16, −8, …, 48. The certificate exhausts their 512 assignments
and proves the next empty depth-eight reset. The seed gives the
initial reset.

When `k=2^n−1≥15`, the input row `k−15` has support
`0,16,…,k−15`. After 15 updates the depth-eight birth support
is exactly `{−8,k}`. The interval checks through endpoint 128
cover all windows by translation, since the dependency span is
at most 60 and the input stride is 16. The seed gives the same
support at `k=7`. The first cell is outside the sector and the
second has vertical depth zero, so the diagonal strip contributes
no minimum-depth-eight births. The vertical part still needs
an argument that handles its nonempty eight-generation resets.

### The vertical depth-eight strip

The [vertical depth-eight certificate](check_vertical_depth_eight.py)
proves a reset rule with two phases. At row `r≡0 mod 16` there
are no depth-eight births. At row `r≡8 mod 16`, their shifted
ordinates `q=y+r` are the symmetric difference of the preceding
reset's outer support shifted by −8 and by 24. Those shifts
match the extreme changes in `q` over eight moves.

The seed simulation verifies the first four resets. For the
induction, start from the outer row 24 steps before the reset
whose state is needed. Reconstruct three successive eight-step
blocks. After each block, keep retained cells and the current
outer support, and install the proved birth rows for that reset.
The depth-eight rule is used only for earlier resets in this
reconstruction. Retained cells need strictly shallower births,
so after the first, second and third blocks the reconstruction
is exact through depths five, seven and eight, respectively.
The fourth block then tests the next reset.

The 32-step calculation and the substituted shifts use only
initial ordinates in `[q−96,q+32]`. For phase zero the starting
outer support is on multiples of 32. For phase eight it consists
of pairs at offsets 0 and 16 from multiples of 32, by Pascal
parity. For the 32 output residues, the only possible base
positions in either case are −96, −64, −32, 0 and 32. The
certificate checks all assignments in both phases.

At a power-of-two row `k=t−1≥31`, the reconstruction starts
from row `k−31`, with outer support `0,64,…,2(k−31)` in
shifted ordinates. The 31-step output gives just the ordinates
`±(k+4), ±(k+6), ±(k+8)` at vertical depth eight. Interval
checks through endpoint 320 cover every local window by
translation by 64, since the dependency span is at most 124.
The seed check gives the same support at `k=15`; at `k=7`
the only ordinates are ±11. In all cases the positive
ordinates have diagonal depth at most four. Combined with
the diagonal calculation, this rules out minimum-depth-eight
births at every power of two from generation eight.

### Minimum depth nine

The [depth-nine certificate](check_vertical_depth_nine.py) extends
the two-phase vertical calculation by one strip. At each
multiple-of-eight reset, the known birth rows through depth
eight are installed as before, and depth nine is assumed empty
by induction. The first reconstruction block recovers occupancy
through depth five, the second through depth seven, and the
third through depth nine. Indeed, to retain a cell at depth nine
at a block boundary, its birth must have occurred at depth at
most seven. The fourth block therefore tests the next reset
from an exact state. The same five-bit input window suffices in
both phases because depth does not change the possible ordinate
shifts. All tested assignments yield an empty depth-nine reset,
and the seed confirms the first four resets.

The power-row calculation gives just
`±(k+5), ±(k+7), ±(k+9)` at vertical depth nine for powers of two
with `k≥15`. It uses the same endpoint windows and stride as
depth eight. The seed row at `k=7` has only ±14.
Every positive ordinate in these supports has diagonal depth
at most four. Since no birth can have odd diagonal depth, the
minimum-depth-nine count is zero at every power of two from
generation eight.

### The diagonal depth-ten strip

The [depth-ten certificate](check_diagonal_depth_ten.py) reconstructs
two eight-step blocks from the outer row alone. As in the depth-eight
argument, the first reset gives exact occupancy through depth eight.
In the second reset, retention through depth ten only needs births
through depth seven, so the reconstructed occupancy is exact through
depth ten once the known reset births are installed. At multiples of
eight all positive-depth birth rows through depth eight vanish, and
depth nine has no births by parity. Inductively assuming depth ten
also vanishes at the current reset, the third block tests the next one.

The dependency window can be tightened by tracking depth. Each
backward update decreases the index by at most one. Any positive
index increment is at most the decrease in depth. For a move this
follows from `1−dx ≤ 3−dx−dy` since `dy≤2`; for persistence
the index increases by one while depth decreases by three. Thus
the 24-step depth-ten output only depends on initial indices
in `[j−24,j+10]`. For the eight output residues, the multiples
of eight in this window lie among −24, −16, −8, 0, 8 and 16.
The certificate checks all 64 assignments and the two initial
resets from the seed.

For power-of-two rows `k≥31`, the outer row at `k−23` has
indices in pairs `32i,32i+8` with `0≤32i≤k−31`.
After 23 steps, the depth-ten support is `{−10,−6,k−4,k}`.
The certificate verifies the endpoint and interior windows
using pair intervals through endpoint 224. The seed verifies
the same support at `k=7,15`. The negative indices lie outside
the sector. The two other cells have vertical depths four
and zero, so the diagonal strip adds no minimum-depth-ten births.
The vertical strip is handled below.

### Minimum depths ten and eleven

The [vertical certificate](check_vertical_depth_ten.py) proves empty
birth rows at depths ten and eleven at every multiple-of-eight reset.
Apply the depth-eight two-phase reset rule, retaining the exact
shallower births and installing an empty row for the depth under
induction. Four reconstruction blocks recover exact occupancy through
depths five, seven, nine and eleven in turn, since retention at a
reset only uses births at least two depths shallower. The fifth
block tests the next reset. First prove depth ten, then use its
reset in the depth-eleven argument. The seed covers the first five
resets.

The five blocks use initial shifted ordinates in
`[q−120,q+40]`. With 32 output residues and a possible starting
pair offset of 16, the base positions are among −128, −96,
−64, −32, 0, 32 and 64. The certificate checks both phases and
all 128 assignments of these positions for each depth.

For `k=2^n−1≥63` the outer row at `k−39` consists of groups
`128i+{0,16,32,48}` in the shifted ordinate, for
`0≤128i≤2(k−63)`. The certificate checks representative intervals
through endpoint 768. The 39-step dependency span is at most 156,
so longer intervals agree by translation near either endpoint
and by residue modulo 128 in the interior. At depth `d=10,11`
the ordinates are exactly the signed values
`k+d−6, k+d−4, k+d−2, k+d`. The seed gives the same formulas
at `k=15,31`. At `k=7` depth ten has no births, and depth eleven
has only ordinates ±14. The positive ordinates at both depths
have diagonal depth at most six. The diagonal depth-ten result
and odd-depth parity therefore rule out minimum-depth-ten and
minimum-depth-eleven births at every power of two from generation
eight.

### Minimum depth twelve

The [depth-twelve certificate](check_depth_twelve.py) proves an empty
depth-twelve birth row at each multiple-of-eight reset. The diagonal
argument uses three reconstruction blocks and one test block. Each
reconstruction extends the exact retained range by three depths, so
the first block recovers through depth eight and the next two reach
depth twelve. The 32-step window is `[j−32,j+12]` by the depth bound
on backward index shifts. The seven eligible multiples of eight
over the output residues are −32 through 16. For powers of two,
the 31-step calculation starts from the outer row at `k−31`,
supported on multiples of 32. It gives diagonal depth-twelve
support `{−12,−8,k−4,k}` for `k≥7`, with the two small rows
checked at the seed. Neither negative index lies in the sector.
The other two positions have vertical depths four and zero.

The vertical argument uses five reconstruction blocks and one
test block with the existing two-phase rule. The reconstructed
ranges extend through depths five, seven, nine, eleven and
thirteen. For a forward update with depth increase `a=2−dx`,
the change in `q` lies between `−a` and `2+a`, by
`|dy|≤1+a`. Persistence obeys the same bounds. A prescribed
eight-step midpoint insertion from depth zero to eight shifts
`q` by −8 or 24, also within these bounds over eight steps.
Along a dependency path the depth increases sum to at most 12.
Thus after 48 steps the backward window is
`[q−108,q+12]`. Over the 32 output residues and allowing
the starting pair offset of 16, only the base multiples
−96, −64, −32, 0 and 32 can contribute. The certificate checks
all assignments in both phases.

For powers of two with `k≥63), the vertical calculation starts
from the outer row at `k−47`, whose shifted ordinates are
`128i,128i+32` up to the last base `2(k−63)`. After 47
steps the support has, up to reflection, ordinates
`k+8,k+10,k+12`, the two ordinates 1 and 3, and groups
`c−3,c−1,c+1,c+3` at positive multiples `c` of 32 below
`k`. As before the checks for representative intervals cover
all windows by translation, with dependency span at most 118.
The seed verifies the formula at `k=31` and just the first
three ordinates at `k=15). At `k=7` there are no vertical
births at this depth.

At vertical depth twelve, the minimum-depth criterion requires
`y≤k`. This excludes the three outer endpoint ordinates and
keeps the others. Writing `t=32m` gives `2+4(m−1)=t/8−2`
cells in the sector, with count zero at generation 16.
Thus the full minimum-depth-twelve formula holds at powers
of two from generation 16.

### Minimum depth thirteen

The same [certificate](check_depth_twelve.py) proves the vertical
depth-thirteen reset. The five reconstruction blocks already
recover exact occupancy through depth thirteen once the known
reset birth rows through depth twelve and the inductively empty
depth-thirteen row are installed. The backward window after 48
steps is now `[q−109,q+13]`, which still meets only the same
five eligible base multiples of 32 in either starting phase.
All assignments give a zero birth row at the next reset.

At a power of two with `k≥63`, the same paired Pascal support
and endpoint windows give the following positive ordinates:
`k+9,k+11,k+13`, the ordinate 4, and each pair `c−4,c+4`
at positive multiples `c` of 32 below `k`. The 47-step window
spans at most 120 units, so translation by 128 reduces the
longer intervals to the checked cases. The seed gives this
formula at `k=31`, only the upper three ordinates at `k=15`,
and ordinates 10 and 14 at `k=7`. Negative ordinates are their
reflections.

The minimum-depth criterion keeps only the positive ordinates
through `k`, and there are no odd-depth diagonal births. For
`t=32m` the count is therefore `1+2(m−1)=t/16−1`. At generation
16 the count is zero, as the same formula predicts.

### Minimum depths fourteen and fifteen

The [certificate](check_depth_fourteen.py) uses the depth-twelve
diagonal construction through depth fourteen. The three reconstructed
ranges reach depths eight, eleven and fourteen, and the 32-step
window `[j−32,j+14]` still uses the same seven input positions.
The depth-fourteen birth row resets to zero at multiples of eight.
At powers of two from generation eight, the support is `{−14,k}`
using the same stride-32 outer row as at depth twelve, with the
first two powers checked at the seed. The first point is outside
the sector and the second has vertical depth zero.

For the vertical strip, depth fourteen can have births at the
eight-step midpoint. The induction uses resets every 16 steps for
depths fourteen and fifteen. To reconstruct a state at a reset,
start from the outer row 48 steps earlier and apply six blocks of
eight with the known birth rows through depth thirteen installed.
Retention in each block needs births at least two depths shallower.
Thus the reconstruction is exact through depths five, seven, nine,
eleven and thirteen after the first five blocks. After the sixth
it gives the correct retained cells through depth fifteen, and
at that reset the two empty birth rows are supplied by induction.
Intermediate depths fourteen and fifteen need not be reconstructed.
The next 16 steps run without replacement and test the following
reset. The seed verifies the first four multiples of 16.

The depth-dependent bound gives a backward window at most
`[q−143,q+15]` for 64 steps. The starting row is aligned
to multiples of 32, so over the 32 output residues the eligible
inputs are −128 through 32, a total of six bits. Both reset
claims pass all assignments. At a power-of-two row `k≥63`,
the 63-step calculation starts from the outer support
`0,128,…,2(k−63)` in shifted ordinates. The representative
intervals through endpoint 640 cover the endpoint and interior
windows, whose span is at most 156. At each depth `d=14,15` the
positive ordinates are `k+d−6,k+d−4,k+d−2,k+d`, and the
negative ordinates are their reflections. The seed gives the
same formula at `k=15,31`. At `k=7) depth fourteen has no
vertical births and depth fifteen has just ordinates ±10, ±14.
In every case no positive ordinate has minimum depth equal to
its vertical depth. Together with the diagonal result and
odd-depth parity this proves that both minimum depths are empty
at powers of two from generation eight onward.

### The diagonal depth-sixteen strip

The [depth-sixteen certificate](check_diagonal_depth_sixteen.py)
uses resets every 16 steps. Depth sixteen can have births at the
eight-step midpoint, so the full test block is evolved without
replacing any birth rows. To reconstruct the state at the reset,
start from the outer row 32 steps earlier and use four eight-step
blocks. At each step where a block ends, keep the retained cells
and install the known birth rows through depth fourteen. The exact
occupancy range extends through depths eight, eleven and fourteen
after the first three blocks. The fourth block reconstructs the
retained cells through depth sixteen, since they come from births
at depth at most thirteen. At its final reset the inductively
empty depth-sixteen birth row gives the complete state.

The 48-step window is `[j−48,j+16]`, using the diagonal
depth-dependent bound. The starting row is supported on multiples
of 16, so all possible inputs over 16 output residues lie among
−48, −32, −16, 0 and 16. The certificate checks these 32 assignments
and the first seed resets. For power-of-two rows `k≥63`, the
starting outer row at `k−47` has support pairs `64i,64i+16` for
`0≤64i≤k−63`. The certificate checks endpoint intervals through
384, covering all local windows in the 47-step calculation,
and gives support `{−16,k}`. The seed gives the same support at
`k=15,31`. The negative index is outside the sector and the
positive index has vertical depth zero. At `k=7` the separate
seed support also has no point in the sector. Thus the diagonal
line adds no minimum-depth-sixteen births. The vertical case
requires a different reset because its row at `k=16` is nonempty.

### Minimum depths sixteen and seventeen

The [vertical certificate](check_vertical_depth_sixteen.py) uses
resets every 32 steps. To reconstruct the state at a reset `r`,
start at `r−80` and evolve six eight-step blocks, applying the
known resets through depth thirteen. The first five reconstruct
occupancy through depth thirteen. The sixth reconstructs retained
cells through depth fifteen, and ends at a multiple of 16, where
the positive-depth birth rows through fifteen are empty. Two
further 16-step blocks extend the correct retained ranges through
depths seventeen and nineteen. The first of those blocks can
discard a nonempty depth-sixteen birth row because it cannot
affect retention through depth seventeen in the second block.
At the second block's end, the inductively empty birth rows at
depths sixteen and seventeen complete the reconstructed state.
The following 32 steps test the next reset without replacing
any birth rows. The seed covers the first three resets.

The 112-step computation uses initial shifted ordinates in
`[q−241,q+17]` by the depth-dependent bound. The starting row
is congruent to 16 modulo 32, so the support consists of pairs
at offsets 0 and 32 from multiples of 64. Across 64 output
residues, the possible bases range from −256 through 64. All
64 assignments give empty resets at both depths.

For a power-of-two row `k≥127`, the starting row is `k−111`,
whose support consists of pairs `256i,256i+32` for
`0≤256i≤2(k−127)`. The certificate covers the endpoint and
interior windows with representative intervals through endpoint
1280; the 111-step window spans at most 256 units. At either
depth `d=16,17`, the only ordinates are the signed values
`k+d−4,k+d−2,k+d`, also checked at `k=31,63) from the seed.
At `k=15` their positive ordinates are 27 and 30, respectively.
At `k=7` there is no vertical depth-sixteen birth, and the
depth-seventeen ordinates are ±14. Every such point in the
sector has diagonal depth below its vertical depth. With the
diagonal depth-sixteen calculation and parity at depth seventeen,
this proves neither minimum depth has births at powers of two
from generation eight.

### Minimum depths eighteen and nineteen

The [diagonal depth-eighteen certificate](check_diagonal_depth_eighteen.py)
adds a 16-step reconstruction after the depth-sixteen reconstruction.
The latter is exact through depth sixteen, and hence through depth
seventeen because no depth-seventeen births occur and retention there
uses shallower births. Retention in the added block then reaches depth
eighteen. At the reset the known shallower birth rows and the inductively
empty depth-eighteen row give the exact state for the 16-step test.
The 64-step dependency window is `[j−64,j+18]`, which requires only
seven multiples of 16 over all output residues. The seed and every
local reset assignment pass. At power-of-two rows `k≥63`, the outer
row at `k−63` is supported on multiples of 64, and the checked endpoint
and interior windows give depth-eighteen support
`{−18,−14,k−4,k}`. The same support holds at `k=15,31`.
The two negative indices are outside the sector and the two other
points have vertical depths four and zero. The separate seed support
at `k=7` is outside the sector because the coordinate sum is only three.

The [vertical certificate](check_vertical_depth_eighteen.py)
adds one 32-step reconstruction block to the depth-seventeen
construction. Its retained cells are exact through depth nineteen.
Installing the reset birth rows, including the empty rows of depths
eighteen and nineteen by induction, gives the exact state for the
next 32 steps. The starting row is 112 steps before that reset
and is congruent to 16 modulo 32. Over 144 steps the backward
ordinate window is at most `[q−307,q+19]`. With the possible pair
offset of 32 and 64 output residues, this gives seven base multiples
of 64 from −320 through 64. All assignments and the seed resets are
checked for both depths.

At powers of two with `k≥255`, the starting outer row `k−143`
has shifted ordinates in groups based at multiples of 512, with
offsets `0,32,…,224` and last base `2(k−255)`. Representative
intervals through endpoint 2560 cover the 143-step windows, of span
at most 324. The resulting upper ordinates at depth `d=18,19`
are `k+d−6,k+d−4,k+d−2,k+d`. At depth nineteen there is also
the positive ordinate 4 and the pairs `c−4,c+4` at positive multiples
`c` of 32 below `k`. Reflect these supports for the negative
ordinates. The seed gives the same formulas at `k=31,63,127`.
At `k=7,15` depth eighteen has no vertical births, and depth nineteen
has just ordinates ±14 and ±30 respectively.

The upper ordinates all have diagonal depth below their vertical
depth, so minimum depth eighteen is empty. At minimum depth nineteen,
only the ordinate 4 and the pairs around multiples of 32 remain.
Parity excludes additional diagonal births. This gives `t/16−1`
per sector at powers of two from generation 16, including count
zero at generation 16 itself.

### Minimum depth twenty

The [depth-twenty certificate](check_depth_twenty.py) extends the
depth-eighteen diagonal construction to depth twenty. The first
32 steps reconstruct through depth seventeen at a multiple of 16,
and another 16 steps reconstruct retained occupancy through depth
twenty. The known reset birth rows and the inductively empty
depth-twenty row complete the state for the final 16-step test.
The window `[j−64,j+20]` still meets only the same seven multiples
of 16 over the output residues. At power-of-two rows `k≥63`,
the outer row at `k−63` is supported at multiples of 64.
The 63-step calculation gives depth-twenty support
`{−20,−16,k−4,k}`, also checked at `k=15,31`. The negative
indices are outside the sector and the two other positions have
vertical depths four and zero. At `k=7` the separate seed support
is outside the sector because the coordinate sum is only one.

The vertical construction starts 144 steps before the desired reset.
The depth-seventeen reconstruction uses the first 80 steps. Two
32-step blocks extend the exact retained range through depths
nineteen and twenty, installing the already proved birth rows and
the inductively empty depth-twenty row at the reset. The next 32
steps test the following reset. The 176-step window is
`[q−372,q+20]`. The starting outer support has pair offsets 0
and 32 from multiples of 64. Over the 64 output residues the
eight eligible base positions are −384 through 64.

For power-of-two rows `k≥255`, the starting outer row is
`k−175`, with shifted ordinates in groups based at multiples
of 512, using offsets `0,32,128,160` and last base
`2(k−255)`. Representative intervals through endpoint 2560
cover the end and interior windows of the 175-step calculation.
The positive vertical ordinates are `k+16,k+18,k+20`, the
ordinates 1 and 3, and each group `c−3,c−1,c+1,c+3` at positive
multiples `c` of 32 below `k). Negative ordinates are their
reflections. The seed checks the formula at `k=31,63,127`,
no vertical births at `k=15`, and just ordinates ±11 at
`k=7`. The upper ordinates have smaller diagonal depth.
The total at minimum depth twenty is consequently `t/8−2`
for powers of two from generation 16.

This completes the counts through minimum depth twenty. For
powers of two `t≥32` their sum is `23t/8−11` per sector.
The remaining geometric step is to prove that every birth at
those powers has minimum depth at most twenty across the whole
sector, including its axes and diagonal.

### Reduction of the interior bound to the preceding generation

Write `V_k(p)=2k−max(|x|,|y|)` and
`D_k(p)=3k−|x|−|y|` for `p=(x,y)`. A birth at row `k+1`
has a parent born at row `k` in the same knight tree. For every
knight move `v`, the triangle inequality gives
`V_(k+1)(p+v)≤V_k(p)+4` and
`D_(k+1)(p+v)≤D_k(p)+6`. This works without sector restrictions
and covers moves across an axis or diagonal. Thus it suffices
to put all parents of power-of-two births in the preceding
generation's union `V≤16` or `D≤14`. This argument rules out
even candidate targets beyond depth twenty if the parent bound
holds, irrespective of their older-neighbor counts.

The full-grid simulation checks a stronger condition at the
generation immediately preceding each sampled power of two
from 32 through 1024: every birth has `V≤16` or `D=0`.
In particular, none of the candidates obtained by taking a
knight step from that layer can be deeper than twenty at the
next generation. A proof that the preceding birth layers have
this support would close the remaining geometric gap.

The same parent-distance argument cannot simply be repeated
one step earlier with narrower strips. For example, row 61
(two steps before row 63, generation 64) already has births
at minimum depth 30. Those branches must be shown to stop or
to lose their interior candidates before row 62. For a candidate
still OFF after row `k`, its neighbor count at row `k−1` cannot
be one, since that would have turned it ON at row `k`. Thus for
interior targets of row-`k` parents, it suffices to show each target
is already ON, has at least two older neighbors, or is hit by at
least two row-`k` parents. At the generation-256 sample there are
592, 8,840 and 2,036 such targets respectively, grouping already
ON cells first. Both kinds of multiple arrivals matter. The
moving-strip recurrences do not cover these deeper branches.

### A permanent barrier around the sampled interiors

At a fixed generation, call a currently OFF cell passable if
it has at most one ON neighbor. Every future birth must be
passable at that fixed generation, because its neighbor count
never decreases. The unique-parent argument gives a path of
future births from the current birth layer to any later birth.
Such a path cannot pass through an already ON cell after it leaves
the current layer.

The sampled octagons have a stronger local barrier. Fix the
current octagon and divide all cells, including exterior ones,
at depth twelve. The audit checks two conditions:

1. No knight edge joins a passable cell of depth at most twelve
   to a passable cell deeper than twelve.
2. No knight neighbor of a cell in the current birth layer is
   both passable and deeper than twelve.

If a future birth occurs deeper than twelve, trace its birth
path from the current layer. Its first step cannot enter that
region by the second condition. A subsequent first entrance
is impossible by the first condition. This keeps every cell
deeper than twelve fixed for all future generations.

A knight move changes fixed-octagon depth by at most three,
since each defining inequality changes by at most three.
Thus the first condition only needs source depths 10 to 12
and targets through depth 15. Their neighbor counts can be
computed from occupancy through depth 18. The audit reduces
the source search to one quadrant by reflection symmetry,
while taking all eight steps from each source.

For the second condition, if the existing depth-twenty bound
on the current frontier can be proved, target depths are at
most 23 and neighbor counts need occupancy only through depth
26. The audit verifies both local conditions using the full-grid
state at each sampled power of two from 32 through 1024.
This reduces the barrier part of an all-scale induction to
fixed-width strip data. The old core could then be removed
from the next power's interior problem, leaving an intervening
annulus to analyze.

### The passable-edge cut at every power of two

The [strip-only certificate](check_knight_edge_cut.py) establishes
the first local barrier condition for every power of two from
generation 32. It covers the sector `x≥y≥0` by symmetry and
takes every knight step from each source. A source of minimum
depth 10 through 12 lies on at least one of the following lines,
with `d=10,11,12`:

- `x=2k−d`, with `0≤y≤min(x,k+d−10)`.
- `x=k+j, y=2k−d−j`, with `ceil((k−d)/2)≤j≤k−10`.

Both passability tests use occupancy at most two moves from the
source. In its chosen supporting form these queries have depth
at most 18, so the exact depth-eighteen reconstructions suffice.
The certificate evaluates both line families at
`k=31,63,127,255,511,1023`. It uses direct strip evolution for
the first three and the proved reset reconstruction for the
last three.

For larger powers, write `k_0=1023`. The difference
`k−k_0` is a multiple of 1024. Each tested configuration reduces
to one at `k_0` as follows.

- For a vertical source with `y≤32`, keep the same ordinate.
  For `y≥k−32`, keep the same difference `y−k`. Otherwise
  choose a representative in `[33,k_0−33]` congruent to `y`
  modulo 512. This reference interval contains every residue.
  At all queried points, `x` remains the larger absolute
  coordinate. Close to the corner `y≈k` both depth values
  agree after translation. Away from the corner, the diagonal
  depth exceeds 12 at the source and each one-step target, so
  the cut test depends only on their vertical depths.
- For a diagonal source with `j≥k−32`, keep the same
  difference `j−k`. Otherwise choose a representative in
  `[ceil((k_0−d)/2), k_0−33]` congruent to `j` modulo 64.
  The corner translation preserves both depths for the source
  and its targets. In the other range both absolute coordinates
  stay far enough from the vertical supporting lines that
  the cut test depends only on diagonal depth.

These reductions preserve occupancy queries. In the vertical
reconstruction a query at shifted ordinate `q` depends on
initial indices in `[q−304,q+18]`. Every query lies within
four ordinate units of the source. Thus its input window is
past the left endpoint for `k≥1023`. Away from the corner,
`y≤k−33` puts the right end of the window below the first
missing base `2k+2`, leaving the same period-512 pattern.
Near the corner, both the query and the right endpoint
translate by `2(k−k_0)`, preserving the truncated pattern.
For the diagonal reconstruction the window is
`[j−63,j+18]` at the query index, which differs from the
source by at most four. Again the left endpoint is out of
range. For `j≤k−33` the right end stays below the first
missing base `k+1`, leaving a period-64 pattern. Near the
corner the query and right endpoint translate by `k−k_0`.
The certified strip rules, including all reset substitutions,
commute with these index translations. Thus the source and
target tests have the same results as their representatives.

The remaining barrier condition concerns successors of the
current birth layer. The edge cut by itself prevents future
birth paths from entering from the exterior, but paths starting
at an interior birth still require a separate exclusion.

### No deep successor of a known boundary birth

The [boundary-successor certificate](check_knight_boundary_successors.py)
establishes the second barrier condition for every current birth of
minimum depth at most twenty, at every power of two from generation 32.
It uses just the union of the two certified depth-twenty strips.
For each such birth in the sector, every neighbor deeper than twelve
is already ON in these strips or has at least two ON neighbors in
them. The finite check uses only known ON cells as witnesses, so
additional deeper occupancy cannot invalidate it.

The same six scale representatives and translations as for the edge
cut suffice. The sources now lie on the vertical or diagonal lines
at depths 0 through 20. In the sector, the vertical lines require
`0≤y≤k+d`, and the diagonal lines require
`ceil((k−d)/2)≤j≤k`. For `k≥1023`, the reflections and
corner translations preserve these source restrictions. For points
within two moves, either strip can supply an occupancy witness.
Away from the corner, the other supporting form has depth at least
29, so it contributes no witness to the union. Near the corner,
both forms are preserved by the same physical translation
`(x,y) → (x−2(k−k_0),y−(k−k_0))`, with `k_0=1023`.

The vertical input has pair-of-pairs offsets `0,32,128,160`
in period 512. Its 175-step window for a queried ordinate
`q` is contained in `[q−370,q+20]`. For `k≥1023` this
is past the left endpoint, and away from the corner its right
end is below the first missing base `2k+2`. The diagonal
input window is contained in `[j−63,j+20]`, with period
64 and first missing base `k+1`. It too is past the left
endpoint and below the first missing base away from the corner.
At the corner both endpoint truncations translate with their
queries. These bounds include the at-most-four-unit offsets
of the actual queries from the source. Consequently every
test reduces to a representative at `k_0`.

Together with the edge cut, this proves permanent freezing
beyond depth twelve at a power of two **if** the existing
birth layer lies wholly within depth twenty. More generally,
a future path that reaches that deep region must descend
from an unclassified birth outside those strips at the
chosen power of two. The missing step is still to rule out
such births in the first place, for example by analyzing
the annulus beyond the previous frozen core.

### Exact transfer between successive powers of two

The two barrier results give an induction with a single remaining
annular condition. Suppose the birth layer at generation `t`
has no cells beyond depth twenty. Fix its octagon and its depth
function for the rest of the transfer. The barrier then says
there can be no later births at old depth greater than twelve.
To evolve the automaton outside that frozen core, retain only
the initial ON cells at old depth at most fifteen, together
with the known birth layer at generation `t`. No omitted ON
cell can be a neighbor of a target at old depth at most twelve:
a knight move changes that depth by at most three.

The [annular transfer](check_knight_annulus.py) evolves these
data for exactly `t` steps while allowing births only at old
depth at most twelve. At each step only neighbors of the
preceding births can turn ON. On the permitted region, the
initial neighbor counts are exact by the depth bound, and
every later neighbor contribution is exact by induction.
Thus the output is the full birth layer at generation `2t`,
conditional only on the input power satisfying the existing
depth-twenty bound. All input occupancy and births used by
the transfer come from the certified strips.

At generation 32 the full-grid audit supplies the induction
base. The standalone transfer then verifies the steps
32→64, 64→128, 128→256 and 256→512 using strip data only.
In each case the output exactly equals the known strip births
at the next power. For an all-scale proof it remains to show
this equality for arbitrary `t`. Equivalently, the transfer
must never leave a final birth deeper than twenty in the
new octagon. The frozen core need not be computed or compared
between scales.

### The first annular layer consists of eight vertex births

At a power of two `t≥32`, put `k=t−1`. If the frontier
is contained in the known strips, the next generation has
exactly the eight reflections and coordinate swaps of
`(2k+2,k+1)`. In particular, there is no new cell along the
interior of a straight face. The annular verifier computes
the set exactly at the six scale representatives through
generation 1024.

For the extension to arbitrary scales, use the same source
representatives and window bounds as in the boundary-successor
certificate. That argument preserves all occupancy queries
within two knight moves of a source in the sector. It now
tests the exactly-one rule for candidate targets of old depth
at most twelve. At these targets the queries are exact even
though the input contains only old occupancy through depth
fifteen: every candidate's neighbors lie at old depth at
most fifteen. The preceding barrier theorem excludes targets
deeper than twelve. Near a corner the same physical translation
preserves the candidate's coordinates relative to the vertex.
Away from the corner, both the original candidate and its
representative are too far from any vertex to be one of the
eight stated births. Reflection handles sources outside the
chosen sector. This proves the same first layer at every scale.

The remaining annular evolution can therefore start with
eight new cells and fixed old obstacles in the shallow shell.
The missing induction step must account for the subsequent
propagation and interactions of these vertex branches through
the next `t−1` steps.

### Exact reduction to a single symmetry sector

At every generation after the seed, no birth lies on a symmetry
axis or diagonal. If a birth did, reflection in that line would
fix the cell and preserve its set of ON neighbors. Its unique
ON neighbor would therefore lie on the same line. Two points
on such a line cannot differ by a knight move. This also proves
that every new cell after the seed belongs to an orbit of size
eight, irrespective of the unproved depth bound.

The [sector transfer](check_knight_sector.py) represents a
position by sorting its absolute coordinates. At each step it
generates candidate orbits from the current birth representatives.
For each candidate it counts the eight physical neighbor positions
by looking up their representatives in the ON set. The sum counts
physical positions, including two distinct positions which have
the same representative. This preserves the exactly-one rule even
when contributions cross a symmetry line. The frozen-core mask
and the initial shell both respect the same symmetry. The sector
transfer is consequently exact, and after the first step it
starts from the single representative `(2t,t)`.

Translating this representative to the origin gives strict
sector walls at relative coordinates `y=−t` and `x−y=−t`.
Before a path can approach either wall, its birth steps can
change those coordinates by at most two and three per step,
respectively. For example, if `3(h+2)<t`, every coordinate
query within the first `h` steps stays in the original
sector, so ordinary single-seed evolution with the fixed
old obstacles suffices in that window. Reflected contributions
must be retained later. In the exact generation-128 transfer,
birth ancestry shows that the branch from `(128,256)` already
enters the sector of `(256,128)` at step 44 of the transfer.
Thus evolving eight independent branches for the entire
annulus would miss real interactions.

The executable check compares the sector and full annular
transfers at **every generation** of the four verified intervals.
The all-scale final depth bound can now be posed entirely as a
one-seed problem in this sector with two reflecting boundaries.

### A second barrier lets the old shell be discarded

The [shell-retirement certificate](check_knight_shell_retirement.py)
examines the transfer after `t/2+5` steps at the sampled scales
`t=32,64,128,256,512`, with depth still measured in the old
octagon. The frontier is then at depth at most −12. At that time
there is no knight edge from a passable cell of depth below −8
to a passable cell at depth at least −8, for the four samples
from 64 onward. At 32 the analogous cut is at −6. Only strict
sector representatives can be passable for this test: births
on an axis or diagonal are impossible by the reflection lemma.

The certificate checks both the depth of the current frontier
and every candidate crossing edge. A knight move changes fixed
depth by at most three, so only source depths within three of
the cut need to be enumerated. The frontier cannot directly
enter the cut region at the next step, and monotonicity of the
neighbor counts prevents any later birth path from crossing
the cut. The frozen region now contains the entire old shell.

Beyond this point the exact evolution may discard all original
ON cells from generation `t`, provided it forbids births in
the newly frozen region. Every allowed target has negative
depth at most −7, and hence no original ON cell, all of which
have nonnegative depth, is its neighbor. Newer occupied cells
within three of the allowed region must still be retained.
This gives two phases for each verified transfer: the vertex
branches first interact with the old shell and later evolve
without using it. An all-scale proof still needs a description
of the state at `t/2+5` and the remaining `t/2−5` steps.

### One common vertex evolution for the first third

The [corner verifier](check_knight_corner_prefix.py) gives a single
initial condition for the early part of every transfer with
`t≥1024`, conditional on the depth-twenty input bound. Translate
the old vertex `(2k,k)`, where `k=t−1`, to the origin. The new
seed is then `(2,1)`. In this coordinate system the relevant
old depth is `min(−x,−x−y)` as long as the queries stay in
the sector. The frozen-core mask and the rule for initial
occupancy through depth fifteen are therefore scale independent.

Use half-infinite strip inputs anchored at the old vertex.
For the vertical reconstruction, subtract `2k` from the shifted
ordinate. The outer input then has bases `−510−512m` with
offsets 0, 32, 128 and 160. For the diagonal reconstruction,
subtract `k` from the diagonal index. Its bases are
`−63−64m`. In both cases `m` ranges over nonnegative integers.
These are the exact finite-strip inputs extended to the left
with the same periodic patterns.

Take `h=floor(t/3)−2`. During the first `h` transfer steps,
each position or neighbor query is within `2h` in each
coordinate of the new seed. It cannot reach a sector wall:
the initial wall distances in `y` and `x−y` are both `t`,
and these coordinates change by at most two and three per move.
For all such coordinates the vertical input window
`[q−370,q+20]` stays beyond the original left endpoint
`−2k` in the translated coordinates. The diagonal window
`[j−63,j+20]` stays beyond its original left endpoint `−k`.
Indeed, `2h+370<2k` and `2h+63<k` for `t≥1024`.
The half-infinite extensions therefore preserve every initial
occupancy query. The right endpoints are unchanged after
translation. The finite verifier cuts the extensions far enough
to the left that neither reconstruction can observe the cut.

It follows that the first `h` layers, with the vertex translated
to the origin, are exactly the ordinary one-seed evolution with
these common static obstacles. The checker compares every layer
of this prefix to the sector solver at generations 1024 and 2048.
The new reduction removes scale-dependent initialization for a
prefix of length proportional to `t`. The later stages, where
the branch meets the reflecting walls, still require analysis.

### Two reflected seed pairs cover most of the transfer

The [seed-pair verifier](check_knight_seed_pairs.py) starts after
the eight vertex births, using the exact old shell and frozen-core
mask. Write `h` for the number of subsequent steps. Occupancy
and birth status depend only on the radius-`h` causal neighborhood
of the queried cell on that initial layer. Persistence can
leave the dependency at the same cell, and all other steps
are knight moves. Thus a seed can influence a query only
within `2h` in each coordinate and `3h` in the difference
`x−y`.

In the sector `x>y>0`, for `h<t` only three seeds can
influence a query: the local seed `(2t,t)`, its axis
reflection `(2t,−t)`, and its diagonal reflection `(t,2t)`.
Each other seed is separated from the sector by at least
`2t` in one coordinate or `3t` in the difference.
The axis reflection requires `y≤2h−t` while the diagonal
reflection requires `y≥2t−2h`, so before `4h=3t` they
cannot both influence a target.

The frozen-core mask extends this separation. A permitted
target must satisfy `x≥2t−14` or `x+y≥3t−15`.
If the axis seed can influence it, `y≤2h−t`.
If the diagonal seed can also influence it, `x−y≤3h−t`.
The first mask alternative would then require
`5h≥4t−14`, and the second would require
`7h≥6t−15`. Therefore whenever both of those latter
inequalities fail, a permitted target sees at most one
reflected seed. This covers asymptotically the first
four fifths of the transfer.

Evolve separately from the local seed plus its axis
reflection and from the local seed plus its diagonal
reflection, with the same old shell and mask in both
evolutions. Use the axis model at `y≤2h−t` and the
diagonal model elsewhere. The chosen pair omits no
seed within the causal neighborhood of any permitted
query in the separation range. This gives the exact
birth layer throughout that range. The verifier compares
every layer at the four sampled scales from 32 through
256. The last portion, where both reflected seeds can
influence the same target, remains to be analyzed.

### The frozen core forces a corner crossing

Seed-dependent differences can travel only through cells allowed
to change. The frozen core has identical, constant occupancy
in every seed model. The preceding separation bound can therefore
be strengthened by using the old core as an obstacle along the
causal path, as well as at its target.

Put `X=2t−14`. Consider a path of at most `h<t` steps from
the diagonal seed `(t,2t)` to a target with `x≥X`. At its
first crossing of `x=X`, write `Y` for the ordinate of the
first cell with `x≥X`. The preceding cell has `X−2≤x<X`
and positive ordinate, since the path could not reach `y=0`
in fewer than `t` steps. It lies outside the frozen core.
Its ordinate must be at least `t`: either the ordinate is
at least `X`, or its coordinate sum is at least `3t−15`,
which gives `y≥t` from `x≤X−1`. Hence `Y≥t−2`.

Reaching that crossing takes at least `(X−Y+t)/3` steps by
the change in `x−y` from the diagonal seed. Reaching the target
ordinate then takes at least `(Y−y)/2` more. Thus
`h≥7t/6−5−y/2`. Combining this with the axis seed's bound
`y≤2h−t` gives `12h≥10t−30`. For targets with `x<X`,
the old diagonal support requires `x+y≥3t−15`, so the
earlier necessary inequality `7h≥6t−15` still applies.

The pair verifier now uses the larger of the old horizon and
the one given by `12h<10t−30` and `7h<6t−15`. The new
bound reaches five sixths of a transfer up to an additive
constant. At the final layer it also narrows the possible
mixed region on the vertical side to ordinates
`y≥t/3−8`; below that, the diagonal seed cannot have a
causal path around the old corner.

### Mixed reflection effects at the final layer

For every sector cell through the final transfer step, only the
local seed and its axis and diagonal reflections can belong to
its causal neighborhood. The other five are out of range while
the elapsed time from seeding is at most `t−1`. Thus evolving with
these three seeds on the same shell and mask gives the exact
final sector layer.

At the final step, a cell influenced by both reflections must
have `x≤3t−2` by propagation from the diagonal seed, whose first
coordinate is `t`. Its sum `x+y≤4t−3` by propagation from the
axis seed, whose coordinate sum is `t`. In the new octagon this
gives vertical depth at least `t` and diagonal depth at least
`2t`. Consequently the two-model stitch remains exact outside
minimum depth `t` even at the last step. Any difference due to
combining both reflections is confined to that deep region.

The [overlap check](check_knight_final_overlap.py) compares the
three-seed layer to the exact sector layer, and compares both
with the stitched two-seed layers. At all four sampled scales
from 32 through 256, the three outputs agree with the stitch,
including inside the possible overlap. This isolates two remaining
claims for a proof: the pair outputs must have no final births
beyond depth twenty, and the possible deep overlap must contribute
no additional births.

The audit compares the full-grid and strip birth sets on both supporting
lines through depth 20 at every generation through 128. This recurrence
reduces the proof of the observed shallow counts to a fixed number of
depths. A separate argument must still eliminate births in the region
outside both strips at powers of two.

Assessment: worthwhile backup if seeking a difficult automaton project;
not a quick follow-on to the earlier rule proofs.

## Records and scope

Run `python3 problems/three-candidates-audit/check.py` with standard Python.
The deterministic output is saved in `reviews/check.json`. These checks
are finite evidence, not proofs. OEIS text/b-files in `sources/` retain
entry attribution and are under OEIS's CC BY-SA 4.0 terms. Third-party
proof code was not copied. No lease, submission, watcher or remote write
was made for these candidates.
