# Odd square divisor-sum equation

The upstream R2.H3 step asks whether an odd $m$ with at least four
distinct prime factors and $15\nmid m$ can satisfy
$\sigma(m^2)=m^2+\varphi(m^2)$.

For $m=\prod p^{a_p}$, divide by $m^2$. The equivalent equation is
$S=1+Q$, with

$$
S=\prod_p\sum_{j=0}^{2a_p}p^{-j},
\qquad Q=\prod_p(1-1/p).
$$

Run `python3 problems/a228947/search_no15.py` from the repository root.
It returned no equality for support sizes one through four, visiting
1, 12, 136 and 17,614 boxes respectively.

Each box fixes or lower-bounds the ordered primes and their exponents.
The local factor of $S$ decreases with the prime and increases with
the exponent. Each factor of $Q$ increases with the prime. These
monotonicities give the rational bounds used for exclusion, with
$p/(p-1)$ as the infinite-exponent upper bound. An open prime
interval with no upper bound contributes 1 to the lower bound on
$S$ and to the upper bound on $Q$. Prime lower bounds are advanced to respect
strict order. The search uses upper bounds only for fixed prime slots.
The four-prime trace is unchanged when caps on earlier unfixed primes
are omitted.

The divisor test is also necessary. Every prime $q\mid m$ divides
both $m^2$ and $\varphi(m^2)$. The $q$-factor of the divisor sum
is 1 modulo $q$, so another prime $p$ must supply $q$ via its
local divisor sum. This implies $p^{2a_p+1}=1\pmod q$, which can hold
only if the multiplicative order of $p$ divides the odd part of
$q-1$.

When all primes are fixed, the search also removes their factors
from each predecessor $p-1$. Any prime remaining in that predecessor
must be coprime to $2a_p+1$ for a fixed exponent. Otherwise it divides
both the totient and the local divisor sum, forcing it to divide
$m^2$ despite being outside the support. The modular-power and
outside-prime tests are proved in [ModEight.lean](ModEight.lean).

At each step the search partitions a variable into its least permitted
value and the remaining tail. The branch priority changes only the
traversal order. The empty work list is the exclusion criterion.

The search result is an exact Python computation. The generated Lean
certificate replays the four-prime search. That case covers arbitrary
exponents, and R2.H3 also requires ruling out all larger supports.

## Congruence condition for unrestricted support size

For any putative solution with at least three odd prime factors,
$\varphi(m^2)$ is divisible by 8 and $m^2\equiv1\pmod8$. Thus
$\sigma(m^2)\equiv1\pmod8$. Since each odd prime satisfies
$p^2\equiv1\pmod8$, pairing successive powers gives
$\sigma(p^{2a_p})\equiv1+a_p(1+p)\pmod8$. Consequently
$$
\prod_{p\mid m}\bigl(1+a_p(1+p)\bigr)\equiv1\pmod8 .
$$
In particular, reducing modulo 4 forces an even number of primes
$p\equiv1\pmod4$ whose exponents $a_p$ in $m$ are odd. These
conditions apply at every support size covered by R2.H3.

There is also a support-size-independent restriction when $3\mid m$.
Some supported prime $p$ must contribute a factor of 3 to the divisor
sum. The local sum is 1 modulo 3 for $p\equiv 0,2\pmod 3$, so the
source must satisfy $p\equiv1\pmod3$. Its local sum is then
$2a_p+1\pmod3$, forcing $a_p\equiv1\pmod3$. Lean checks this
restriction in [ModThree.lean](ModThree.lean).

Pass a positive support size to replay just that case, for example
`python3 problems/a228947/search_no15.py 4`.

For a fixed support size, termination follows if all smaller allowed
supports have been excluded. Along an infinite branch each slot
must either become fixed or escape to infinity. Indeed a bounded
unfixed slot has bounded priority cost, while any slot selected
infinitely often has cost tending to infinity. The interval bounds
then converge to the same equation on the finite prime slots. An
infinite exponent at a finite prime is impossible by the 2-adic
valuation of the equivalent identity
$\prod_p(1-p^{-(2a_p+1)})=Q+Q^2$. The left side loses
$v_2(p-1)$ for every such exponent, whereas the right side retains
the sum of those valuations over the finite primes. The empty
finite support gives 1 on the left and 2 on the right. Any other
limit would therefore be a solution on a smaller allowed support.

## Lean replay

With Lean and Mathlib imports available on `LEAN_PATH`, generate and check
from the repository root. Use a fresh build directory after changing the
trace, checker, or Lean environment. Keeping the same directory lets you
resume an interrupted run from its completed modules.

```sh
set -o pipefail
build=$(mktemp -d .oma/a228947-four.XXXXXX)
scripts/capped.sh python3 problems/a228947/search_no15.py 4 --trace "$build/trace.ndjson"
python3 problems/a228947/encode_trace.py < "$build/trace.ndjson" |
  python3 problems/a228947/generate_certificate.py > "$build/FourPrimeCertificate.lean"
python3 problems/a228947/split_certificate.py "$build/FourPrimeCertificate.lean" "$build"
cp problems/a228947/{ModEight,BoxCoverage,Replay}.lean "$build/"
scripts/capped.sh bash problems/a228947/check_modules.sh "$build"
```

Each generated chunk states its input and output work lists and uses
`decide +kernel`. The final theorem composes these checks and applies the
verified implication to the original divisor-sum equation. A group of
sixteen chunks exceeded Lean's 7,000 MB limit in a local trial. The earlier
single-file run reached 17,081,576 KiB RSS and was stopped. The modular
build uses four chunks per group and checks them in sequence.
