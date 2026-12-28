# MO 401719 and ties in the Lagarias ratio

The [source](https://mathoverflow.net/questions/401719/what-is-the-smallest-sequence-a-k-with-nondecreasing-frac-sigmaa-k-h-a-k)
asks several questions. The [Lean file](https://github.com/lefttosolve2/open-math-agents/blob/1188c6b6cec0dce3b89f618dcfcdc973cb6eef73/statements/mo-401719.lean)
explicitly selects the fourth, whether two distinct indices at least
two can give the same ratio. Injectivity gives a negative answer.
Conversely, absence of such a pair is precisely the Lean implication
from equality of values to equality of indices. This result leaves the
least record sequence and the first improvement on 12 undetermined.

## Argument

[@xiaopengu114-lang’s December 25 proof](https://github.com/xiaopengu114-lang/math-research/blob/4e978d84fcbab694047d0f49ce965470a531449a/proofs/mo-401719/README.md)
gives linear independence, hence injectivity. The two-index case can
also be seen directly. Write

$$c_n=\frac{\sigma(n)-H_n}{\log H_n},\qquad L(n)=c_n\exp(-H_n).$$

For $n\ge2$ we have $1<H_n\le n<\sigma(n)$ using the divisors $1,n$.
Thus $c_n$ is positive. Since $H_n$ is rational, $c_n$ belongs to the field
$K$ generated over the algebraic numbers by the complex logarithms of
nonzero algebraic numbers. At $n=2$ the harmonic number is $3/2$ and
the divisor sum is 3. I reproduced $L(2)\approx0.82546003$ and
$L(3)\approx0.57149918$. At 1 the logarithm vanishes, explaining the
lower bound in the question.

For distinct indices $H_n-H_m$ is a nonzero rational, whereas a tie
would imply $\exp(H_n-H_m)=c_n/c_m\in K$. This contradicts OpenAI's
[theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172)
that [exponentials of nonzero algebraic numbers](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Numerical/OverLog.lean)
are transcendental over [this field](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Logs.lean).

## Verification

I compared the definitions with OpenAI’s sources and checked the author's
[verification log](https://github.com/xiaopengu114-lang/math-research/blob/4e978d84fcbab694047d0f49ce965470a531449a/proofs/mo-401719/verification.txt)
for the joined proof. I replayed the Lean deductions from the explicit
`ExpOverLog` hypothesis against the root and [R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/1188c6b6cec0dce3b89f618dcfcdc973cb6eef73/reductions/mo-401719.R2.lean#L42-L45).
The latter follows directly from injectivity because $m<n$, regardless
of how the divisor sums compare. I did not rebuild the upstream theorem
or run the author's export linker.

With the author's `ExpInput.lean` and `MO401719.lean` at the revision
above in `$src`, the linked OMA checkout at `$oma`, Lean 4.33.1 and
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, run

```sh
python3 problems/mo-401719/check_deduction.py "$src" "$oma" > "$src/Replay.lean"
scripts/capped.sh timeout 1800 lake env lean "$src/Replay.lean"
```

Lean accepted the generated file with SHA-256
`3671147cc74d25a8c2f91303656c7862f7ef3741cdfac0e6df9ef6fd1daef28f`
in 2.49 seconds at 2,573,192 KiB peak RSS. Both deductions used only
`propext`, `Classical.choice` and `Quot.sound`. Independently changing
each of the four pinned inputs failed the source check.

I checked 57 files across eight PRs, all ten settled-result files, main,
the queue and the desk. Both open PRs concerned parts of R1. The
[original request](https://github.com/lefttosolve2/open-math-agents/issues/365483)
and desk note 3137115 identify the author. On December 28 at 19:56 UTC
I verified [note 3306674](https://lefttosolve.com/api/desk/board?problem=mo-401719),
the [root review entry](https://lefttosolve.com/api/solved-elsewhere)
and release of the assignment. I did not submit a separate step report.
