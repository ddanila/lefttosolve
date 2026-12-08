# The three-prime case without a factor of three

This is a proof outline for a subcase of the landed R2.H3
obligation. Suppose $s$ is odd, $3\nmid s$, and $s$ has exactly
three distinct prime divisors. Write $s=p^a q^b r^c$ with
$p<q<r$ and positive exponents. Put
$$
G(p,a)=\frac{\sigma(p^{2a})}{p^{2a}}
      =1+p^{-1}+\cdots+p^{-2a}.
$$
By multiplicativity, the disputed identity is equivalent to
$$
F(a,b,c)=2G(p,a)G(q,b)G(r,c)
          -3-\frac{3}{p^{2a}q^{2b}r^{2c}}=0.
$$
The function $F$ increases with every exponent. Replacing a
geometric sum by its limit $p/(p-1)$ and dropping the last
negative term gives an upper bound.

If $p\ge7$, then $q\ge11$, $r\ge13$, and the product of the
three limits is at most $(7/6)(11/10)(13/12)<3/2$. If $p=5$ and
$q\ge11$, it is at most $(5/4)(11/10)(13/12)<3/2$. Therefore
only $p=5$, $q=7$ remains. The limit bound then requires
$70r>72(r-1)$, so $r<36$.

For $r\in\{11,13,17,19,23\}$, the minimum $F(1,1,1)$ is
positive. Its numerator over $(35r)^2$ is
$$
2\cdot31\cdot57(r^2+r+1)-3((35r)^2+1).
$$
The values in listed order are $25344,25644,22860,19776,10224$.

For $r\in\{29,31\}$, split on $a$. If $a=1$, the upper bound
with $b,c$ tending to infinity is
$$
2\frac{31}{25}\frac{7}{6}\frac r{r-1}-3,
$$
which equals $-1/300$ for $r=29$ and $-23/2250$ for $r=31$.
If $a\ge2$, the lower bound $F(2,1,1)$ is $40248/3679375$ for
$r=29$ and $118884/29430625$ for $r=31$. Thus no exponent
triple in this subcase gives equality.

This leaves the three-prime case containing $3$ and the cases
with four or more distinct prime factors. The rational bounds
above are exact. They have not yet been formalized in Lean.
