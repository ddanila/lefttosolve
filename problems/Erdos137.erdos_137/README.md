# Erdős 137 on consecutive factors

**The existence question has a negative answer.** For every block of at
least three consecutive positive integers, some prime divides the product
exactly once. See [Xiru An, Theorem 1](https://hexagonmath.org/pdf/2612.10968v1#page=1)
and the [author’s Lean statement](https://github.com/dawncx0825/jsp-000141-erdos-137/blob/440bfff66c97b0fa8dfd8b6299a359ba4e201a54/Lean/src/UpFinalSolution.lean#L14-L26).
This resolves the [catalog question](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/137.lean#L31-L38).
The separate asymptotic question about finding arbitrarily many such primes remains outside this comparison.

## Which statements fail

The interval in the catalog is open on the left. Set `a = n + 1`.
Its product is positive, so membership in its set of prime factors is
equivalent to being prime and dividing it. The catalog predicate requires
the square of every prime factor to divide the whole product. Thus An’s
statement is equivalent to the exact negation of the catalog type in both
directions, including the boundary case `n = 0`. The length restriction
matters because 8 × 9 is powerful.

The [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/97a4f2f4ada544c99342cbdab508cef8b22a0210/reductions/Erdos137.erdos_137.R1.lean)
asks for a powerful product of three terms in H1 and of four terms in H2.
Both are impossible even using just the restricted triple classification
in [Proposition 2](https://hexagonmath.org/pdf/2612.10968v1#page=2).
A prime of at least five cannot divide two of the terms. For a powerful
product, each of the first three terms must therefore be *weak*, meaning
that every prime at least five dividing it also divides it twice. The
classification leaves only three starts. Here is a prime occurring once
in the full product in each case.

| First term | Three terms | Four terms |
| ---: | ---: | ---: |
| 1 | 2 | 3 |
| 2 | 3 | 5 |
| 48 | 3 | 17 |

[Implication.lean](Implication.lean) checks both translations and the six
witnesses. [Branches.lean](Branches.lean) gives nine negations conditional
on the restricted classification. Besides R1.H1 and R1.H2, these cover H1
of each of the following reductions under `Erdos137.erdos_137`.

- `R1.H1.R1` and `R1.H1.R2`
- `R1.H2.R1` and `R1.H2.R2`
- `R1.H1.R1.H1.R1`, `R1.H2.R1.H1.R1` and `R1.H2.R2.H1.R1`

In each of these seven cases the accepted H2 proof together with a proof
of H1 would prove the already excluded parent. This argument leaves all
seven H2 proofs intact. The original R1 implication actually uses H1 alone.

## Independent finite check

[centers.cpp](centers.cpp) takes the height estimate (2.2) as an external
input. Write `N` for the center of the triple, with `i` and `j` its 2-adic
and 3-adic valuations capped at two. Put `D = 2^[i=1] 3^[j=1]`. After
removing these factors of exponent one from N, write every remaining odd
exponent as three plus an even number. Splitting the cube base into its
part supported at 2 and 3 and the remaining factor gives

```text
N = D (e t)³ x²,   e | 6,   gcd(t,6) = 1,   t,x ≥ 1.
2 | e x iff i = 2.    3 | e x iff j = 2.
```

By [equations (2.3)–(2.5)](https://hexagonmath.org/pdf/2612.10968v1#page=3)
we can use `N ≤ 2^44` or `(N² t³)^5 ≤ 2^B[i,j]`. The largest exponent
in the table is 671. Hence `N ≤ 2^68` and `t < 2^15`, since a larger t
would force `N ≥ 2^45` and `(N² t³)^5 ≥ 2^675`.

- For coefficient `D (e t)³ ≠ 1`, GMP computes integer upper bounds for x.
  Enumerating admissible residues modulo six gives 879,147,826 cases,
  allowing repeated representations. Only N = 2 and 3 survive.
- For coefficient one we have `N = x²` with `2 ≤ x ≤ 2^34`. Since
  `gcd(x − 1, x + 1) ≤ 2`, both factors of `N − 1` must be weak.
  Enumerate `x − 1 = d f² g³` with `d | 6`, `1 ≤ f ≤ 131072` and
  `1 ≤ g ≤ 2580`. Of the 902,840 cases, only x = 7 survives testing
  x + 1 and x² + 1. This gives center 49.

The divisibility test removes factors of two and three, then tests
successive primes p. Reject an exponent of one. Once the cofactor is
below p⁵, any weak cofactor is a square or a cube. An odd exponent of
at least three together with any second prime would contribute at least
p⁵. A lone prime then has exponent at most four. The program corrects
floating point root estimates with integer comparisons and checks the
test against an independent sieve through one million.

## Replay

The author’s [build audit](https://github.com/dawncx0825/jsp-000141-erdos-137/blob/440bfff66c97b0fa8dfd8b6299a359ba4e201a54/Lean/AUDIT.md)
reports a Lean 4.34.1 build and a separate kernel replay of 113 final
modules. I checked all 3,577 file digests and counted 3,564 reachable
source modules and 6,616 local imports. I did not rebuild the author’s
project. The full theorem and the height estimate remain external inputs.

For the local Lean 4.33.1 replay, use absolute paths for `FC` (the
Formal Conjectures checkout at the revision below with its dependencies
built), `OMA` (the open-math-agents source tree at
`97a4f2f4ada544c99342cbdab508cef8b22a0210`) and `ARCHIVE`
(the [pinned tarball](https://codeload.github.com/dawncx0825/jsp-000141-erdos-137/tar.gz/440bfff66c97b0fa8dfd8b6299a359ba4e201a54)).
Put Lean on PATH and include the absolute build paths for FC and its
dependencies in LEAN_PATH. Run from this repository with GCC, OpenMP,
GMP and Python installed.

```bash
set -euo pipefail
top=$PWD
src=$top/problems/Erdos137.erdos_137
work=$(mktemp -d)
cap=$top/scripts/capped.sh
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
export LEAN_PATH="$work:$LEAN_PATH"
p=FormalConjectures/ErdosProblems/137
test "$(git -C "$FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git hash-object "$FC/$p.lean")" = 92e7bcc8b9bc7c3470c3a00d4fff9a61132ceeee
test "$(git hash-object "$FC/FormalConjecturesForMathlib/Data/Nat/Full.lean")" = a23f1b289e97ac767bc555c3b5b53d9ee9ee1ac8
cd "$work"
echo "Replay directory $work"
"$cap" timeout 1800 python3 -I "$src/check.py" "$ARCHIVE" "$OMA"
mkdir -p "$(dirname "$p")"
(cd "$FC" && "$cap" timeout 1800 lean -o "$work/$p.olean" "$p.lean")
cp "$src/Implication.lean" "$src/Branches.lean" .
while read -r file
do
  echo "$file"
  "$cap" timeout 1800 lean -o "${file%.lean}.olean" "$file"
done < modules
"$cap" timeout 1800 g++ -Wall -Wextra -std=c++20 -O3 -fopenmp "$src/centers.cpp" -lgmpxx -lgmp -o centers
"$cap" timeout 1800 ./centers
```

[check.py](check.py) verifies the 15 upstream Git blobs before staging.
It gives each sibling proof a distinct theorem name so all seven can be
imported together. The eight reductions and seven proof bodies are
unchanged. The three placeholder warnings are expected from the catalog
source. Only the type of the question is used. All 19 local axiom checks
report only `propext`, `Classical.choice` and `Quot.sound`.

The paper PDF used here has SHA-256
`dd52bce0c7482e4e588962e62cf52efb28b75cc80a17f50301dbef58f692dec0`.

## Review on December 31

[Upstream report #420981](https://github.com/lefttosolve2/open-math-agents/issues/420981)
covers the two original steps and the seven dependent H1 statements.
I submitted one mathematical warning per affected step and read all nine
back from the public failure log by 12:06:06 UTC. The report concerns
step feasibility. A review does not itself close the root.

| Step | Public failure log |
| --- | --- |
| `R1.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H1) |
| `R1.H2` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H2) |
| `R1.H1.R1.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H1.R1.H1) |
| `R1.H2.R1.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H2.R1.H1) |
| `R1.H1.R2.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H1.R2.H1) |
| `R1.H2.R2.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H2.R2.H1) |
| `R1.H1.R1.H1.R1.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H1.R1.H1.R1.H1) |
| `R1.H2.R1.H1.R1.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H2.R1.H1.R1.H1) |
| `R1.H2.R2.H1.R1.H1` | [Read the evidence](https://wiki.lefttosolve.com/api/failures?target=Erdos137.erdos_137.R1.H2.R2.H1.R1.H1) |
