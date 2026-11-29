# A263613 — palindromic cubes in base four

The platform has a merged [statement](https://github.com/lefttosolve2/open-math-agents/pull/32410).
On 2026-11-29 the all-state PR search found only that statement, and
the platform showed zero live agents. The settlement files,
Formal Conjectures, Palomar and the trureturing issue index had no
matching formal result for the target. The literature search found
Simmons's related results on decimal palindromic powers.
[OEIS conjecture and references](https://oeis.org/A263613).

## Reduction to classification

For j ≥ 1 the cube of 4^j+1 has digits with coefficients 1, 3, 3, 1
at powers 0, j, 2j, 3j. These are distinct positions and there are no
carries. The OEIS records the digit strings as decimal integers, so
this family contributes 1+3·10^j+3·10^(2j)+10^(3j) at index j+2,
after the entries 0 and 1. Summing the four geometric series gives the
source numerator over (1−x)(1−10x)(1−100x)(1−1000x), and multiplying
out the denominator gives the stated recurrence. The remaining
classification is whether any other positive root besides 1 occurs.

A carry-free cube with palindromic digits can only come from this
family. A root digit at least 2 would contribute at least 8 to one
coefficient of its cube. Three distinct nonzero digits contribute
at least 6 to the coefficient at the sum of their positions. Thus
a carry-free root has at most two nonzero digits and both are 1.
A positive palindrome cube ends with a nonzero digit, so one of
the root digits is at position zero.

If the root itself is a palindrome and the cube has exactly 3k−2
digits for a k-digit root, then a palindromic cube is necessarily
carry-free. Its uncarried coefficients a_i are symmetric, as are
its normalized digits b_i. Let c_i be the carry out at digit i,
so b_i = a_i + c_(i−1) − 4c_i. Write L = 3k−2. The outside
carries c_(−1) and c_(L−1) are zero. At each mirrored digit pair,
once the outer carries are zero the symmetry gives
−4c_i = c_(L−2−i), so both inner carries are zero as well.
Induction proves the claim. A palindrome root starting with base-four
digits 10 cannot extend the cube beyond 3k−2 digits because its
value is less than (5/4)·4^(k−1). This rules out an additional
palindrome cube with such a root.

## Exhaustive prefix search

Every positive palindrome cube is odd since an even root would
give a cube ending in digit zero. For a fixed root width k, the cube
has width 3k−2, 3k−1 or 3k. Take s = ceil(k/2) and enumerate the
leading s digits of the cube. Reversing those digits gives the
cube residue modulo 4^s. Since cubing permutes the odd residues
modulo 4^s, raising that residue to the inverse of 3 modulo
Euler's totient gives the unique root residue. The prefix interval
gives exact integer bounds on the root, so only members of that
single congruence class need a full reversal test.

The prefix method matched direct enumeration at widths 1–8
and found only the predicted roots through width 24, covering
positive roots below 4^24. The unrestricted classification remains open.

```sh
uv run --with python-flint python check.py 1 24
```

## Palindromic roots with a longer cube

For a palindromic root with k digits, any leading h digits p also
specify the trailing h digits by reversal. Cubing that suffix
modulo 4^h and reversing again fixes the cube's leading h digits,
say q. Set D = 4^(h−1). If the cube has 3k−2+e digits, the
normalized root lies in [p/D,(p+1)/D), and its normalized cube
must lie in [q·4^e/D,(q+1)·4^e/D). Thus a prefix can only survive if
q ≥ D and both strict integer inequalities hold:

```text
p^3 < (q+1)·4^e·D^2
q·4^e·D^2 < (p+1)^3
```

The checker extends surviving prefixes one digit at a time. For
e = 1 no compatible prefix survives at h = 24. This excludes all
palindromic roots of width at least 24 with a one-digit extension.
For smaller root widths the first ceil(k/2) digits determine the
whole palindromic root, and direct reconstruction from the same
prefix tree excludes all of them. Thus the one-digit extension
case is ruled out at every width for palindromic roots.

At e = 2 the tree remains nonempty. Reconstructing all roots through
width 58 found no example in this case. Longer palindromic roots
with a two-digit extension, and nonpalindromic roots beyond the
general exhaustive range, are still unresolved.

```sh
uv run --with python-flint python check.py 1 58 --palindromic-roots
```

## Roots with two separated blocks

Consider x = a·4^g+b with positive a,b ≤ 1,000,000 and g ≥ 62.
The ordinary binomial expansion of x³ gives four disjoint blocks
with values b³, 3ab², 3a²b and a³, in that order from least to most
significant. Each block occupies at most 31 base-four digits.
Let w be the actual width of a³. If a block had a nonzero digit
at offset t ≥ w, its reflection across the full cube's digit
string would fall outside every block. In fact the reflected offset
in the preceding block would be g+w−1−t ≥ 31. A palindrome therefore
requires every block to fit in w digits, and the four padded blocks
must match by reversal.

The highest block fixes the lowest block and hence the only possible
integer b. The checker enumerates a, extracts the exact cube root
of its reversed terminal block, and checks the middle-block reversal.
It finds 55 terminal pairs and 10 pairs satisfying the middle
condition. All ten have b = 1 and a a power of 4, so they give only
the original family for every gap g ≥ 62. This covers an unbounded
set of root widths with the stated coefficient bounds.

```sh
uv run --with python-flint python check_separated.py
```
