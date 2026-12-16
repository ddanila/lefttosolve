# A198443 record gaps

The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/4651e135645a3d1c35b01eb0e33b299d218f52c6/statements/oeis-a198443.lean)
asks for 31 lower bounds on positive gaps $y^2-x^5$. The [OEIS entry](https://oeis.org/A198443)
reports a search below $10^8$. Both results below are local research,
without a Lean certificate.

## Exact search through 1,073,741,824

Run from the repository root with GCC on a system supporting 128-bit integers.

```sh
g++ -std=c++20 -O3 -Wall -Wextra problems/a198443/search.cpp -o .oma/a198443
scripts/capped.sh .oma/a198443 > .oma/gaps && diff -u problems/a198443/records.txt .oma/gaps
```

[search.cpp](search.cpp) visits bases in descending order. Each line
in [records.txt](records.txt) gives the base and a strict new minimum.
The first base in this range is a square with gap above the output
limit of 64 bits. All subsequent minima fit. The last 31 lines match
the two Lean lists in reverse. Python's math.isqrt independently
confirmed the gap at each printed base.

* For $549976 < x \le 2^{30}$ the smallest gap was 1,752,328,676
  at $x=631544$, $y=316963339325930$.
* Restricting to $10^8 \le x \le 2^{30}$ gives 3,544,878,155,249
  at $x=120770531$, $y=160288527589606620370$.

Floating point suggests a candidate y. The code checks that the low
128 bits of the difference give a gap g with $0<g<2y$ and verifies
the high word of $x^5+g$ against that of $y^2$, including the carry.
Thus $(y-1)^2\le x^5<y^2$. Products fit in 192 bits since
$x\le 2^{30}$ and the square root is at most $2^{75}$.
The scan aborts on a failed bracket.

## An infinite exclusion around squares

Write $x=k^2+a$ with integer $k\ge 1024$ and $4|a|^3\le k$.
Then no positive gap can be below 657,099,024, the largest required bound.
Take $y$ nonnegative and set $T=8k^5+20ak^3+15a^2k$. Expansion gives

$$64x^5-T^2=a^3(40k^4+95ak^2+64a^2).$$

Since $|a|\le k$, the parenthesis lies between $39k^4$ and $41k^4$
and $T\ge 7k^5$. For a putative gap $0<g<657099024$, we have
$y>x^2\sqrt{x}\ge (1-1/k)^{5/2}k^5>7k^5/8$. Thus

$$|8y-T|\le (64g+41|a|^3 k^4)/(8y+T)< (1+41/4)/14 < 1,$$

using $64g<k^5$. Integrality forces $8y=T$. For $a\ge0$ the identity
then implies $g\le0$. For $a<0$ it implies $64g\ge39k^4$,
already too large. This leaves unbounded bases farther from squares.
