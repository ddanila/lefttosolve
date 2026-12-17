# A271865 prefix coverage

[OEIS A271865](https://oeis.org/A271865) asks whether successive reversals
produce a permutation of the positive integers. [Prefix.lean](Prefix.lean)
uses the injectivity theorem in [the merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/a5403b512b2c2726da506a26664336200d3619ac/reductions/oeis-a271865.R1.lean)
and the support argument in @DoyeonKim3604's December 12 desk notes.

With integer square roots, set

    B(N) = sqrt(N) + 2 sqrt(sqrt(N) + 2) + 9.

* `prefix_bound` bounds each of the first N terms by N + B(N).
* `discrepancy` bounds the count of missing labels in [1,N] after N
  outputs by B(N).
* `omitted` gives the same bound on labels in [1,N] absent forever.

In particular the range has natural density one since B(N)/N tends to
zero. This consequence does not establish surjectivity. The bound could
accommodate even a permanent omission at one fixed label. The open
obligations in R1 require control of individual trajectories across sweeps.

## Argument

Position j is frozen by step j−1. A first induction bounds the label at
position j after i reversals by max(j, 2i+3). The address through step N
is at most M = sqrt(N)+2. If through step M the bound improves to
max(j, i+E), every width through step N is at most M+E by freezing.
Hence the bound through step N is max(j, i+M+E). Applying this twice to
the initial estimate gives B(N). The N positive outputs occupy distinct
places in [1,N+B(N)], leaving only B(N) places vacant.

## Verification

Compile the upstream statement and reduction as OMAStatements.S_oeis_a271865
and OMAReductions.R_oeis_a271865_R1 at revision a5403b512b2 using Lean
4.33.1 with the matching mathlib. With their output directory on LEAN_PATH,
run `scripts/capped.sh lean -j2 -DautoImplicit=false problems/a271865/Prefix.lean`.
The axiom audits for both counting results reported only propext,
Classical.choice and Quot.sound. Neither uses the conjectured theorem.
