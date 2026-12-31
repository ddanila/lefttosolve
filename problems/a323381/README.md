# Rouse's first ternary form

[OEIS A323381](https://oeis.org/A323381/internal) counts integer triples
with `Q(x,y,z) = x²+2y²+5z²+xz = n`. The [site statement](https://github.com/lefttosolve2/open-math-agents/blob/9aa97e742ec3df52bce6723c93deeb129c167399/statements/oeis-a323381.lean)
asks whether each positive odd n has at least one triple.
[Minh Khoa Pham, December 28, Theorem 1.3(a), equation (1.5)](https://hexagonmath.org/pdf/2612.09894v1#page=5)
gives the exact form as Q₁. The theorem explicitly names two analytic
inputs. [Section 4.2](https://hexagonmath.org/pdf/2612.09894v1#page=17)
uses [Rouse's Theorem 7](https://arxiv.org/pdf/1111.0979#page=9)
to prove this assertion. The 46-number test for arbitrary forms in
Rouse's Theorem 2 goes in a different direction and is unnecessary.

## Which zero theorems suffice

Rouse's [Conjecture 1](https://arxiv.org/pdf/1111.0979#page=3)
has three forms. For the first one the following smaller set of
inputs suffices.

* [Pages 42–43](https://users.wfu.edu/rouseja/cv/451thm.pdf#page=42)
  define the twist by the matching newform away from the level and
  conductor. Rouse applies the GRH bounds to quadratic Dirichlet
  L-functions and quadratic twists of the weight-two lift.
* [Page 44](https://users.wfu.edu/rouseja/cv/451thm.pdf#page=44)
  identifies the lift for this particular form with a newform of
  level 38 attached to the rational elliptic curve
  `y²+xy+y = x³+x²+1`. Its coefficients through degree 6 are
  `1,1,−1,1,−4,−1`. The given model has discriminant −608
  and c₄ = 1. Each quadratic twist is again a rational elliptic curve.
  For odd primes of good reduction outside the twist, complete the
  square to obtain `Y² = 4x³+5x²+2x+5`. Multiplying the cubic by
  d multiplies its quadratic character sum by the symbol (d/p).
  Thus the associated newform of the twisted curve has the defining
  good-prime eigenvalues of Rouse's twist. Modularity and uniqueness
  of the newform identify the complete L-function, including its
  bad factors.
* [Elliptic RH, Theorem 1.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L191-L205)
  puts all zeros of the completed function on the arithmetic line
  with real part 1, hence on the line with real part 1/2 in Rouse's
  normalization. [The change of variable](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L278)
  uses m = 1. [MIT's independent verification](https://math.mit.edu/~drew/openai-bsd/)
  includes the extracted [elliptic RH challenge](https://math.mit.edu/~drew/openai-bsd/challenge/EllipticRH.lean).
  Modularity supplies the completed function to which the bound applies.
* [ERH, Corollary 1.2](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L103-L119)
  covers finite-order Hecke characters. More directly,
  [the verified Dirichlet statement](https://math.mit.edu/~drew/erh/)
  applies to primitive quadratic characters. Extra removed Euler
  factors for imprimitive characters have no zeros in the open strip.

Pham invokes a [broader theorem on automorphic representations](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L6881-L6912)
for all three forms. A weight-two newform with trivial character is
regular algebraic and polarizable. Quadratic twisting preserves this.
For the first form, the elliptic argument above avoids any reliance
on higher-dimensional cases. The MIT checks cited here concern the
two specific zero statements. I have not replayed their full libraries.

## Checking the transition to the finite range

Read literally, the displayed constants on Rouse's page 44 put the
crossover between 630,658 and 630,659. The text gives 630,654.
Extra precision in the original computation could explain the
difference. Only two additional odd inputs are at issue.

| n | x | y | z |
| ---: | ---: | ---: | ---: |
| 630655 | 445 | 0 | 253 |
| 630657 | 445 | 1 | 253 |

[Implication.lean](Implication.lean) checks both rows and covers a
larger interval. It uses weaker bounds for the quotient R of the
square root of the twisted central L-value and the Dirichlet L-value
at 1. In a hypothetical unrepresented odd squarefree case, the two
displayed bounds imply

```text
2.57 n^(1/4) ≤ R ≤ 14 n^(1/8).
```

Above 2²⁰ this is impossible since `n^(1/8) > 11/2`. Lean checks
the comparison with real powers. Rouse treats the other square
classes on the same page by equal or smaller bounds or a vanishing
cuspidal part. We rely on that published analytic argument. Neither
the Waldspurger estimates nor Rouse's class-by-class computations
are formalized here.

## The finite certificate

Write n = 2k+1 and T(w) = w(w+1)/2. Each row generates possible k
by adding y² to the first column.

| k−y² | x | z |
| --- | --- | --- |
| T(w)+19T(v)+2 | w−v | 2v+1 |
| 2w(w+1)+38v² | 2w+1−2v | 4v |
| 2w²+38v(v+1)+9 | 2w−2v−1 | 4v+2 |

A shift by a nonnegative summand and bitwise union encode the
possible sums. A kernel check of the lowest 524,288 bits proves
that every required k occurs. The proof of `fromBit` extracts
an actual integer triple from any such bit. No completeness claim
about the parametrizations is needed. The squarefree part of an
odd number is odd. Scaling its triple proves the original result
from just the odd squarefree tail. The comparison also checks the
positive integer domain and the converse transformation of
`4Q = (2x+z)² + 8y² + 19z²` using parity.

[check.py](check.py) independently visits the original form. It
finds 132,476 odd binary values and 524,288 triples, with largest
y used 48. A separate count of 1,359,209 signed triples matches
[Robert Israel's entire table](https://oeis.org/A323381/b323381.txt)
through 10,000. For that check the diagonal identity implies
`|z| ≤ 45` and `|2x+z| ≤ 200`, hence `|x| ≤ 123`.
It also verifies the crossover using exact logarithm bounds,
the first six Fourier coefficients and 204 point-count comparisons
on twists. These sample counts are independent checks of the
identification, not a proof of modularity.

## Replay

From this repository, with Lean 4.33.1 and its Mathlib environment
in `LEAN_PATH`, use Bash and Python 3.10 or later.

```bash
set -euo pipefail
top=$PWD
w="$top/problems/a323381"
work=$(mktemp -d)
cd "$work"
mkdir mit OMAStatements
curl -fsSL https://hexagonmath.org/pdf/2612.09894v1 -o work.pdf
curl -fsSL https://users.wfu.edu/rouseja/cv/451thm.pdf -o final.pdf
curl -fsSL https://oeis.org/A323381/b323381.txt -o bfile
url=https://math.mit.edu/~drew
curl -fsSL "$url/openai-bsd/challenge/EllipticRH.lean" -o mit/elliptic
for opt in ron:con-ron nano:nanoda cmp:con-leche-compare
do
  curl -fsSL "$url/openai-bsd/record/recheck-erh/EllipticRH-${opt#*:}/log" -o "mit/EC${opt%:*}"
  curl -fsSL "$url/erh/rerun/check-erh/ExtendedRiemannHypothesis-${opt#*:}/log" -o "mit/D${opt%:*}"
done
"$top/scripts/capped.sh" timeout 1800 python3 -I "$w/check.py" "$work"
pin=9aa97e742ec3df52bce6723c93deeb129c167399
src=OMAStatements/S_oeis_a323381
curl -fsSL "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$pin/statements/oeis-a323381.lean" -o "$src.lean"
test "$(git hash-object "$src.lean")" = 0e57c5788d015900f9e55075481229764c59c650
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$src.olean" "$src.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```

The Python checks take about one second, including hashes and
readback of six December 24 verification logs. The Lean comparison
passed in 4.70 seconds at 6,851,380 KiB. All eight axiom checks
use standard axioms only. No theorem uses the proof of the upstream
statement stub. The unbounded conclusion still takes an external
result as input.

On December 31 at 10:13 UTC, the desk saved [report 3410053](https://lefttosolve.com/api/desk/board?problem=oeis-a323381)
for [this claim](https://lefttosolve.com/p/oeis-a323381). We confirmed the source in the
[public review register](https://lefttosolve.com/api/solved-elsewhere).
