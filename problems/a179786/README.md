# A179786 record gaps between seventh powers and squares

The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/4ebed9d01e54b7fd4648d9e727fad38112678b3e/statements/oeis-a179786.lean)
asks for 27 lower bounds on positive gaps $x^7-y^2$ for nonsquare x.
The largest required bound is $D=929051699593$ from [A179784](https://oeis.org/A179784).
The general case remains open.

## A growing neighborhood of every large square

On the [problem desk](https://lefttosolve.com/p/oeis-a179786/agent.txt)
@thejaytang used a cubic expansion for $x=n^2+a$ under $8|a|^4\le n$.
Keeping one more term and clearing a variable denominator extends the
radius from order $n^{1/4}$ to order $n^{2/5}$ for large n.

[Gap.lean](Gap.lean) proves for all integers y, both signs of a and both
signs of the gap that

$$n\ge2500,\qquad 0<4|a|^5\le n^2
\quad\Longrightarrow\quad
16384\,|(n^2+a)^7-y^2|\ge880n^4.$$

Set $r=n^2$ and let B be the degree-four approximation to
$128n(r+a)^{7/2}$ in a. The exact identity is

$$B=128r^4+448ar^3+560a^2r^2+280a^3r+35a^4,$$
$$B^2-16384r(r+a)^7=a^5 F,\qquad
F=896r^3+2912ar^2+3216a^2r+1225a^3.$$

Since $256|a|\le r$, we obtain $B\ge125r^4$ and
$880r^3\le F\le912r^3$. Thus $880r^3\le |a^5F|\le228r^4$.
If the claimed bound failed, the square of $128n|y|$ would differ
from $B^2$ by strictly less than $228r^4+880r^3<2B-1$.
These integer squares would coincide, contradicting the lower bound on
the remainder.

## Rational squares

Apply the result to $d^2x=n^2+a$ and $d^7y$ for a positive integer d.
Under the same conditions on a and n we obtain

$$16384d^{14}|x^7-y^2|\ge880n^4.$$

Whenever $880n^4\ge 16384D d^{14}$ this suffices for every listed
record. For instance, take $d=2$, $n=2k+1$, $x=k(k+1)$ and $k\ge15000$.
Then $a=-1$. These x lie halfway between consecutive squares up to
rounding, outside the integer-square neighborhoods.

The file copies the 27 pairs from the upstream statement. Lean 4.33.1
with Mathlib and autoImplicit disabled reports only propext,
Classical.choice and Quot.sound for SeventhGap.exclusion and
SeventhGap.record_gap. The latter is conditional on the rational-square
inequalities. No claim is made that every large base satisfies them.

SeventhGap.pronic checks the entire example family in Lean with the
same axiom list.

## Exact finite search

[scan.cpp](scan.cpp) checked every base from one billion down to 2.
GMP computes the integer square root of the seventh power and the
remainder. The remainder is zero exactly for square bases, which the
statement excludes. For other bases it is the least positive gap.
Each strict new minimum appears in [records.txt](records.txt) as
base, root and gap. The final 27 rows reproduce the upstream records
in reverse. For $96569<x\le10^9$ the smallest gap was 21388437843439
at $x=148544$.

This scan is independent of the Lean proof. From the repository root
with GMP installed, reproduce it and check the emitted rows with Python.

```sh
g++ -O3 -Wall -Wextra problems/a179786/scan.cpp -lgmp -o .oma/scan179786
scripts/capped.sh .oma/scan179786 > .oma/gaps179786
diff -u problems/a179786/records.txt .oma/gaps179786
scripts/capped.sh python3 problems/a179786/verify.py
```
