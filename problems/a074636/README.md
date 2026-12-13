# A074636 · A logarithmic stopping test

[OEIS A074636](https://oeis.org/A074636) starts at $b_1=n$ and takes
$b_{k+1}=b_k-\lfloor k/b_k\rfloor$. The question is whether every positive
start reaches zero. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/ebe0aa3322911901b30d0ca83c686577aca54f5e/statements/oeis-a074636.lean)
uses signed floor division, which leaves zero fixed.

[Orbit.lean](Orbit.lean) proves that a start terminates if and only if there
is a single $k\ge576$ such that

$$2b_{k+i}^2\le3(k+i)\qquad(0\le i\le\lfloor\log_4 k\rfloor+7).$$

Moreover, a zero must occur by the penultimate position of any such window.
For example, at $k=1024$ the test uses positions 1024 through 1036 and
certifies a zero by 1035. Finding a window for every start remains open.

## From local escape to a counting problem

The [R2 reduction](../../reductions/oeis-a074636.R2.lean) has [receipt #91499](https://lefttosolve.com/r/91499). It uses two claims.

* [H1](../../proofs/oeis-a074636.R2.H1.lean) gives a large excursion in each
  short window that stays nonzero through its penultimate position. This
  holds for every signed initial state at time $k\ge576$. The upstream
  checker accepted this proof against the staged reduction.
* H2 asks for each positive start to have some $m\ge5$ for which fewer
  than $2^m$ indices $t$ in $[4^m,2\cdot4^m)$ satisfy $2b_t^2>3t$.
  This remains open.

The interval fits $2^m$ disjoint windows of length $m+8$, since
$m+8\le2^m$. Each window starts at a time whose base-four logarithm
has integer part $m$. If the orbit never hits zero, H1 supplies a distinct
excursion in each window, contradicting H2. For $m=5$ this forces at least
32 excursions between times 1024 and 2047 inclusive. Conversely, after a
zero all sufficiently late blocks have count zero.

## Small states in the same blocks

For every $m\ge5$ with $K=4^m\ge n$, [`inner_block`](Orbit.lean) gives

$$\exists t\in[K,2K),\qquad 3b_t^2\le t.$$

For example, a start at most 1024 must visit a state of magnitude at most
26 between times 1024 and 2047. The result allows zero. Consequently
[`inner_test`](Orbit.lean) says that termination is equivalent to finding
one such block with no visit satisfying $0<3b_t^2\le t$. Proving this
exclusion for some block for every seed remains open.

The key is to trace a large excursion back one step. Write $x=b_t$,
$y=b_{t+1}$ and suppose $2x^2\le3t$ but $2y^2>3(t+1)$ for $t\ge576$.
A sign change is necessary because otherwise the magnitude cannot grow.
The floor inequalities give

$$|x|(|x|+|y|-1)\le t.$$

If $3x^2>t$, then $|y|-1<2|x|$, so
$3(|y|-1)^2<4t$. This contradicts the outgoing bound since $|y|\ge28$.
Thus the state just before the first exit is small. If the orbit hits
zero before exiting, that zero itself provides the small state.
[`inner_visit`](Alternation.lean) therefore bounds the delay from any
time $k\ge576$ with $2b_k^2\le3k$ by $\lfloor\log_4 k\rfloor+6$.

Finally $|b_K|\le K$ by induction from $|b_t|\le\max(n,t)$.
While $b_t^2>t$ after time $K$, the magnitude drops by at least one per
step until reentry. By time $2K-2^m$ the orbit must have reached
$b_t^2\le t$, since otherwise its magnitude would be at most $2^m$ there.
The logarithmic delay fits in the remaining $2^m$ positions.

## Why the outer escape works

[Alternation.lean](Alternation.lean) works at any positive time with any
integer starting state. Write $x,y,z$ for consecutive states at times
$k,k+1,k+2$.

1. If $x,y$ have opposite signs, $x^2\le k$ and
   $|y+z|\ge 2|x+y|$. The latter inequality follows by combining the
   floor inequalities at the two times, reversing the comparisons for
   negative divisors. When $x>0$ the new gap is at least one, even if the
   old gap vanished.
2. Along a run of flips, $|x+y|$ measures the gap between magnitudes.
   After two flips this gap is positive and then at least doubles.
   A run of $j+4$ flips therefore forces $4^j\le k+j+3$, since both
   endpoints of the gap after $j+2$ steps have squared magnitude at most
   $k+j+3$. Thus some transition starting by $k+\lfloor\log_4 k\rfloor+5$
   is not a flip.
3. If both endpoints of that transition are nonzero, they have the same
   sign. Write $s$ for its time. Then $s<x^2$. If also $2x^2\le3s$ and
   $s\ge576$, the next magnitude is at most $3|x|/8$. The next division
   forces $2z^2>3(s+2)$, leaving the band within two steps.

The theorem `within` combines these facts. The converse in `window` uses
persistence of zero. Separately, `necessary` shows that any orbit avoiding
zero returns arbitrarily late to $b_t^2\le t$ as well. A permanent run
of one sign would have nonincreasing positive magnitudes that eventually
decrease strictly.

Desk notes on Dec 7 by @sunidhiashtekar describe the inverse map and
trajectories through seed 5000. The argument here uses forward inequalities.

## Reproduction

Use Lean 4.33.1 with the upstream Mathlib on LEAN_PATH. From the project root
run the following with the upstream statement available in the lint clone.

```bash
set -e
d=$(mktemp -d "$PWD/.oma/a074636.XXXXXX")
mkdir "$d/OMAStatements"
cp .oma/upstream-lint/statements/oeis-a074636.lean "$d/OMAStatements/S_oeis_a074636.lean"
cp problems/a074636/*.lean "$d/"
(
  cd "$d"
  export LEAN_PATH="$d:$LEAN_PATH"
  for f in OMAStatements/S_oeis_a074636 Alternation Orbit; do
    ../../scripts/capped.sh lean -j3 -DautoImplicit=false -o "$f.olean" "$f.lean"
  done
)
curl -fsSL https://oeis.org/A074636/b074636.txt -o "$d/bfile"
scripts/capped.sh g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a074636/check.cpp -o "$d/check"
scripts/capped.sh "$d/check" < "$d/bfile"
```

Statement blob `df4a094fd16b6ebc180e859d40f2b4cd71613644` contains the
upstream conjecture placeholder. The five axiom reports in Orbit.lean
contain only propext, Classical.choice and Quot.sound. None uses the conjecture.

The [independent replay](check.cpp) reproduced all 2,000 first hits in
[Robert Israel’s table](https://oeis.org/A074636/b074636.txt) over 86,624,132
transitions. The longest observed run was nine flips, starting at time
5,021,064 for seed 1070.
