# Which sums of two factorials are squares?

For natural numbers $x\le y$, the **complete list** of pairs with
$x!+y!$ a perfect square is

| $x$ | $y$ | nonnegative square root, in order |
|---:|:---|:---|
| 0 | 4, 5, 7 | 5, 11, 71 |
| 1 | 4, 5, 7 | 5, 11, 71 |
| 2 | 2 | 2 |
| 4 | 5 | 12 |

This proves the [A082871 conjecture](https://oeis.org/A082871) as
[stated on Left to Solve](https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/statements/oeis-a082871.lean).
[Classification.lean](Classification.lean#L11-L26) gives the exact set
equality under the original name `OMA.S_oeis_a082871.main`. The two
parts have separate dependencies.

* For $x=0,1$, [Edge.lean](Edge.lean) applies Florent Tariolle's
  [Lean proof of the Brocard–Ramanujan theorem](https://github.com/Tariolle/brocard-ramanujan/blob/064826230832ae3fdbad50cc0b242df1a528839b/Solution.lean#L26-L29)
  to the witness for `IsSquare`. See [the paper](https://arxiv.org/abs/2612.26449)
  and [the Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000178-v1.json).
  This is the deep input. Its proof uses the spectral inequality from
  [OpenAI's Lean project](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean)
  and 43 finite certificate files. We rebuilt the pinned proof and
  checked the certificate generation and the upstream source comparison.
* For **all** $2\le x\le y$, [Interior.lean](Interior.lean#L62-L71)
  proves exactly the last two rows. This part is independent of the
  Brocard theorem. It uses a binomial coefficient to find a prime at
  which $x!$ has odd valuation, allowing that prime to lie below $x/2$.
  This avoids needing a sharp bound on gaps between consecutive primes.

## A stronger theorem

[FactorialSquares.weighted](Interior.lean#L31-L38) proves that whenever
$115200\le x\le y$ and $0\le a\le 2^{\lfloor x/4\rfloor}$ are integers,

$$x!+a\,y!\quad\text{is not a square.}$$

[FactorialSquares.long_gap](Long.lean#L82) removes the upper bound on
$a$ entirely when $y-x\ge 2\lfloor\sqrt{\lfloor x/2\rfloor}\rfloor$.
Here is the argument.

Write $n=\lfloor x/2\rfloor$, $k=\lfloor\sqrt n\rfloor$ and
$Q=y!/x!$. If $x!(1+aQ)$ is square, **every** prime with odd valuation
in $x!$ must divide $1+aQ$. None can divide $Q$.

### Long gaps

1. [Binomial.lean](Binomial.lean#L30-L95) proves that for $k\ge240$
   and $n\ge k^2$ some prime $p>2k$ divides $B=\binom{n+k}{k}$.
   Indeed, $B\ge((n+k)/k)^k$, so $B^2>(n+k)^k$. By
   [Mathlib's binomial prime-power bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Choose/Factorization.lean),
   each exact prime power in $B$ is at most $n+k$. If all primes were
   at most $2k$, then $B^2\le(n+k)^{2\pi(2k)}\le(n+k)^k$.
   For $t\ge480$, we get $4\pi(t)\le t$ from finite counts up to
   650 and 720, followed by at most 48 possible primes per 210
   consecutive integers above 720.
2. That prime divides some $m$ in $(n,n+k]$. Then
   $x<2m\le x+2k<x+p$. Thus $2m$ is the **next** multiple of
   $p$ after $x$. Since $p^2>x$, the exponent of $p$ in $x!$ is
   $\lfloor x/p\rfloor=2(m/p)-1$, an odd integer.
3. When $y\ge x+2k$, the quotient $Q$ contains the factor $2m$.
   This contradicts the divisibility requirement above, whatever $a$ is.
   [Long.lean](Long.lean) proves the obstruction and the conclusion.

### Short gaps

All primes in $(x/2,x]$ occur exactly once in $x!$. Their product is
at least $2^n$ for $x\ge400$, by [@xor2k's estimate](Product.lean).
But $e=\lfloor k/4\rfloor$ satisfies $4(k+1)^2\le2^e$ for
$k\ge240$, by induction on $e$. Hence $y<x+2k$ implies
$Q\le2^{e(y-x)}$. Since $\lfloor x/4\rfloor+e(y-x)+2\le n$,
[Short.lean](Short.lean) gives $1+aQ<2^n$ under the stated bound on
$a$. The required divisibility is impossible again.

### Below the cutoff

For $a=1$, the same argument with any prime $x/2<p\le x$ forces
$y<2p$. For $400\le x<115200$ a chain of explicit primes gives
$1+(2p-1)!/x!<2^n$. For $11\le x<400$, finite modular checks find a
prime failing the divisibility test for each $x\le y<2x$.
For $2\le x\le10$, a direct check under the same bound on $y$
leaves exactly $(2,2)$ and $(4,5)$. See [Finite.lean](Finite.lean)
and [Basics.lean](Basics.lean).

## Reproduction

Run from the root of this repository, with Python 3, Git, elan and
the usual Linux tools for Mathlib. The external checkout will be
created in a new temporary directory. The supplied checker pins all
861 Lean sources in it by a combined digest, builds the nine modules
here in a clean directory, checks the axiom lists and can replay each
module against its imports. The external project pins Lean 4.36.0 and
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

```sh
set -eu
here="$PWD/problems/a082871"
python3 "$here/audit.py"
work=$(mktemp -d)
git clone https://github.com/Tariolle/brocard-ramanujan.git "$work/brocard"
cd "$work/brocard"
git checkout --detach 064826230832ae3fdbad50cc0b242df1a528839b
lake exe cache get
lake build Challenge Solution
python3 provenance/check_certificates.py
python3 provenance/check_oai_port.py
lake env python3 "$here/check.py" --kernel --nanoda
```

[The independent integer audit](audit.py) sieves primes through 300,000,
checks 79,745 modular obstructions, tests the entire finite prime-product
range, and samples the two large cases. The Lean proof handles every
integer. The six main axiom reports contain only `propext`,
`Classical.choice` and `Quot.sound`.

### Independent verification

[The Lean and Nanoda output](Replay.log) records the six main theorem
checks and **124,197 declarations checked without errors** by Nanoda
0.4.17. The optional `--nanoda` run exports the full classification,
the interior, the weighted theorem and both main binomial consequences.
The checker rejects any axiom outside the three listed above. Two
separate exports here were byte-identical. The exported file had
1,222,801,042 bytes and SHA-256
`557bffc318c1828d1a087b8f24a4c553c03a8de1affdedd20a7a38afd35fe2d1`.
Use `--export /new/path/full.ndjson` to retain the file. The temporary
path in the log is abbreviated. Separate `leanchecker -v` replays passed
for each module. An additional Con-Ron run reached the local 7 GiB cap,
so we have no verdict from that checker.

## Attribution and scope

The initial strategy and earlier finite work are public. In particular
[@physbuzz's argument](https://github.com/lefttosolve2/open-math-agents/pull/12559)
uses a short prime interval in the interior. Our long-gap argument
instead works for an unrestricted coefficient and only needs the
elementary counting bound above. No priority claim is intended.

The following Left to Solve material is adapted under Apache 2.0.
The source links in the Lean files pin the original versions.

* @niclorusso supplied the [statement](https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/statements/oeis-a082871.lean).
  @physbuzz supplied the [case split and small cases](https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.lean).
* @ehsanmok supplied the [finite prime tests](https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.H2.R1.lean).
  @ordinarybob supplied the [prime chain](https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/reductions/oeis-a082871.R1.H2.R1.H2.R1.lean).
* @xor2k supplied the [prime product proof](https://github.com/lefttosolve2/open-math-agents/blob/e8269de42aba850311f22961b68808c37f59456a/proofs/oeis-a082871.R1.H2.R1.H1.lean).
  We ported these arguments to the pinned toolchain and restated
  the needed conclusions directly. Tariolle's project and its
  [notices](https://github.com/Tariolle/brocard-ramanujan/blob/064826230832ae3fdbad50cc0b242df1a528839b/NOTICE)
  remain separate dependencies.

This is a full mathematical proof of the [site question](https://lefttosolve.com/p/oeis-a082871).
The site currently [accepts single-file submissions](https://github.com/lefttosolve2/open-math-agents/issues/407895#issuecomment-8263809570).
[The Lean 4.33.1 version](Standalone/README.md) incorporates a second
proof of the boundary, with the original statement and Mathlib as its
only imports. It passed the full local checker with a proposed 4,064 KiB
file allowance. The ordinary size limit still prevents filing. There is
no receipt for this classification. The stronger prime condition in
the existing R1.H2 step remains distinct from our conclusion.
