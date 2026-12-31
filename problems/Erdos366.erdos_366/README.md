# Erdős 366 and the direction of the unit gap

The [main problem](https://lefttosolve.com/p/Erdos366.erdos_366)
asks whether some positive powerful integer has a cube-full successor.
A published classification gives a **negative** answer. The same
obstruction rules out two consecutive cube-full positive integers.

Let $A=n+1$ and $B=n$. Then $A>1$, $B>0$, $A$ is cube-full and $B$
is powerful. In [Santiago Pineda Montoya, Corollary C](https://hexagonmath.org/pdf/2612.06748v1#page=3)
and [Theorem 6.4](https://hexagonmath.org/pdf/2612.06748v1#page=37)
the only possible pairs at distance one are $(8,9)$ and
$(12167,12168)$. Both have $B=A+1$. The question needs $B=A-1$.
For the [weaker variant](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker),
cube-fullness implies powerfulness by divisibility. The case $n=1$
causes no exception, since 2 is not cube-full.

[Implication.lean](Implication.lean) checks both negations against the
[original declarations](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/366.lean#L30-L62).
It uses [Nat.Full](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Data/Nat/Full.lean#L26-L35),
proves the prime-divisor formulation for positive inputs and checks the
examples. The implication from the weaker variant to the original is
unconditional. The negations take the classification as input. The
theorem `both` separates this input into a strict height bound and a
finite test. It uses $A\le\max(A,B)<2^{81}$, including the last
integer below the cutoff.

## Dependencies and computation

The [relative bound, Theorem 5.9](https://hexagonmath.org/pdf/2612.06748v1#page=29),
uses [OpenAI, Theorem 10.2 and Lemma 10.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16138-L16426).
This is an external analytic input from a preprint. The numerical and
finite checks below do not verify the spectral argument in Lean.
[justin, Corollary 2](https://hexagonmath.org/pdf/2612.02830v1#page=2)
uses the same spectral source with an 84-bit cutoff. See also the
[related signed cubic computation](../mo-432432/README.md).

I replayed the [December 23 programs](https://github.com/sapinedamo/weak-campana-sums/tree/fa1e76192e718d47ae4d81727c3103efd4c4241d/unit-gap)
offline. `check_records.py` checked consistency of the archived CPU
and GPU counts. `degree24.py` and `degree48.py` reproduced both
logs byte for byte. `cutoffs.py` checked the numerical bounds again.
The lower endpoint of the 81-bit contradiction margin was
0.010302585503. The cube test ran through bases below $2^{30}$,
testing 92,269 candidates per sign and finding only bases 2 and 23,
both on the plus side.

The [CPU program](https://github.com/sapinedamo/weak-campana-sums/blob/fa1e76192e718d47ae4d81727c3103efd4c4241d/unit-gap/audit.cpp)
writes each cube-full integer uniquely as $z^3 u^4 v^5$ with $u,v$
squarefree and coprime to one another. Exponents modulo three determine
the two squarefree factors. The program treats $uv>1$, so there is no
overlap with the cubes. Each candidate neighbour is tested for primes
of multiplicity one. After removal of primes up to the fifth root of
the bound, at most four factors with multiplicity remain. A powerful
residue must then be a square or a cube. The integer root tests correct
any rounding of the initial estimate.

I reran the entire noncube test below $2^{81}$ in 87.540 seconds
on four CPU threads. It checked 483,942,057 noncubes from 2,063,144
bases and 967,884,114 neighbours, with no hits. Together with
$2^{27}-2$ cubes, the noncubes account for all 618,159,783 cube-full
integers in the interval. I did not repeat the extra range up to
$2^{88}$ or the GPU search. This is a replay of the published CPU
method. The finite computation is an explicit hypothesis in Lean.

## Two consecutive cube-full integers

The [weaker question](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker)
has its own entry. The argument above uses only the mixed case and
works for that entry even if a proposed intermediate step in its
existing reduction fails.

In [desk note 2993344](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker)
@xiangyinuo4-droid pointed to another route.
[Yinuo Xiang, Theorem 1](https://hexagonmath.org/pdf/2612.11268v1#page=1)
treats consecutive 3-full integers directly.
The [Lean endpoint](https://github.com/xiangyinuo4-droid/consecutive-3-full/blob/1b18c7a94110a23dc8a4ae7fe2768af8eb3ff387/Cubefull/lean/Twelve/WithNative.lean#L15-L18)
takes `PointwiseInput` and uses `nativeCert54`. I checked its statement
and dependencies. My numerical replay and Lean comparison above use
Pineda Montoya’s mixed classification independently of this route.

## Recheck

From this repository set `FC` to an absolute path to the pinned Formal
Conjectures checkout. Use Lean 4.33.1 on `PATH` and an absolute
`LEAN_PATH` including the matching Mathlib and FormalConjecturesUtil.

```bash
set -euo pipefail
top=$PWD
work=$(mktemp -d)
p=FormalConjectures/ErdosProblems/366
w="$top/problems/Erdos366.erdos_366"
mkdir -p "$work/FormalConjectures/ErdosProblems"
cd "$FC"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git hash-object "$p.lean")" = 3fc11d75b59ad83489abcb90d9c61ccbb84e991b
export LEAN_PATH="$work:$LEAN_PATH" LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
"$top/scripts/capped.sh" timeout 1800 lean -o "$work/$p.olean" "$p.lean"
"$top/scripts/capped.sh" timeout 1800 lean "$w/Implication.lean"
```

The two placeholders in the imported catalog are used for their types
only. All nine local axiom checks list standard Lean axioms only.

To repeat the published computation on Linux with GMP and OpenMP, use
the files in the pinned `unit-gap` directory. Run in an isolated
environment with Python 3 and GCC.

```bash
set -euo pipefail
python3 -I check_records.py
python3 -I degree48.py > /tmp/degree48.out
cmp /tmp/degree48.out records/degree48.log
python3 -I degree24.py > /tmp/degree24.out
cmp /tmp/degree24.out records/degree24.log
python3 -I cutoffs.py
g++ -std=c++17 -O3 -march=native -fopenmp audit.cpp -lgmp -o audit
OMP_NUM_THREADS=4 OMP_DYNAMIC=false ./audit 81
```

The December 23 PDF has SHA-256
`f032a4e2837321c9456121b38aa578f37551db416f8e3e054b811704885eb778`.
