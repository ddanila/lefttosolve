# A175402 and digits at both ends

The [question](https://oeis.org/A175402) asks whether four iterations of
the left-associated decimal power map always suffice, with equality
somewhere. A zero among the digits after the first forces the next
iterate to be one. [One open step](https://lefttosolve.com/p/oeis-a175402.R1.H1.R1.H1)
requires a zero in every power of two with exponent at least 300.

The obstruction below works even for exponents produced by the map. Any
fixed number of final digits can all be nonzero. We can simultaneously
prescribe any nonempty decimal prefix, using a published density theorem.
A zero in the middle still suffices. **This leaves both the open step
and the four-iteration conjecture undecided.** No proof was filed.

## An unconditional suffix bound

For every $D\ge2$ and $K\ge D$, at least $4^{D-2}$ indices in the interval
$[K,K+5^{D-2})$ give a number $T_j=2^{81^j}$ with no zeros in its last
$D$ decimal positions. Each number is the first iterate of the word
beginning with 2 followed by $4j$ threes. [Suffix.lean](Suffix.lean)
proves this in `reachable` and `spread`.

* Twice applying the lifting-the-exponent lemma gives
  $v_5(T_{j+k}-T_j)=2+v_5(k)$ for $k>0$. First,
  $v_5(81^k-1)=1+v_5(k)$. Then apply it to base $16$ with
  exponent $81^j(81^k-1)/4$. The removed power of two has valuation zero.
* Every starting index gives 52 modulo 100. For $j\ge D$, all five
  indices $j+u5^{D-2}$ with $0\le u<5$ preserve the last $D$ digits.
  Indeed, both values vanish modulo $2^D$ and they agree modulo $5^D$.
  The difference for distinct lifts has valuation exactly $D$, so the
  next digits are pairwise distinct modulo five. Four choices avoid
  both zero and five in that position.
* The five translated intervals are disjoint. Keeping the four good
  choices per index thus multiplies the count by four at every stage.
  The remaining choice could have digit five, which would also be zero-free.

The digit fold follows [@OriRune’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/2be200edae22bdbf03a7813dc64a4869d7acc249/reductions/oeis-a175402.R1.lean).
For suffixes with unrestricted exponents, see [@dchaplinsky’s argument](https://github.com/lefttosolve2/open-math-agents/blob/2be200edae22bdbf03a7813dc64a4869d7acc249/reductions/oeis-a020665.R1.H2.R1.lean).
Here the valuation of the index shift is what permits the restriction to powers of 81.

## Prescribing a prefix as well

For positive $A$ and arbitrary $D,B$, we can choose a word consisting
of 2, then $r$ threes, then $s$ sevens so that its image
$y=2^{3^r7^s}$ has a zero-free suffix of length $D$ and
$\lfloor y/10^k\rfloor=A$ for some $k\ge D+B$. For example, choose
$A$ to be a string of nines. There can be arbitrarily many untested
positions between two zero-free ends.

The theorem `prescribed_prefix` takes `OrbitDensity` as a hypothesis.
This is the coprime case of Furstenberg’s topological theorem, as stated
in [Urban, Corollary 1, p. 31](https://www.dml.cz/bitstream/handle/10338.dmlcz/137499/ActaOstrav_16-2008-1_4.pdf#page=2).
We only need density. We have not formalized that theorem.

Take $L=D+2$, $m=\varphi(5^L)$ and $t=\varphi(m)$. For a sufficient
starting exponent $E=81^j$ from the suffix construction, multiplying $E$
by $M=(3^t)^a(7^t)^b$ preserves the last $L$ digits. Euler’s theorem
gives $M\equiv1\pmod m$, and the two powers are already divisible
by $2^L$. The numbers $3^t,7^t$ are coprime and $E\log_{10}2$ is
irrational. Density lets us put the fractional logarithm of the new
power strictly between the logarithms of $A$ and $A+1$, each shifted
down by $\lfloor\log_{10}A\rfloor$. This works also when $A+1$ is a
power of ten. The Lean proof converts the open interval to exact
integer division, keeping the prefix and suffix disjoint.

## Checks

[check.py](check.py) uses integers only. It tests 24 complete intervals
at widths 2 through 9, totaling 292,968 indices. A separate lift constructs
a 1,024-digit suffix ending in `39839924868614193152` at a 707-digit index.
It also computes 51 powers exactly by the original fold and checks them
against shifts of one. The input 233333333 gives $2^{6561}$ with 1,976
digits. The first zero is in position 36 from the left and 62 from the
right, counting from one.

Use Lean 4.33.1 with the upstream Mathlib environment on `LEAN_PATH`.
From this folder, with `UPSTREAM` pointing to the upstream Git repository,
run the following under the project's resource limits.

```sh
set -eu
top=$(git rev-parse --show-toplevel)
pin=2be200edae22bdbf03a7813dc64a4869d7acc249
tmp=$(mktemp -d)
mkdir "$tmp/OMAStatements"
m=OMAStatements/S_oeis_a175402
git -C "$UPSTREAM" show "$pin:statements/oeis-a175402.lean" > "$tmp/$m.lean"
test "$(git hash-object "$tmp/$m.lean")" = e524ce33dab86a30ce3a18fb8230ca03b8848d95
export LEAN_PATH="$tmp:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0 LEAN_NUM_THREADS=1
(cd "$tmp" && "$top/scripts/capped.sh" timeout 1800 lean -o "$m.olean" "$m.lean")
"$top/scripts/capped.sh" timeout 1800 lean Suffix.lean
"$top/scripts/capped.sh" timeout 1800 python3 check.py
```

All 15 printed declarations use only `propext`, `Classical.choice` and
`Quot.sound`. None uses the target theorem in the statement module.
