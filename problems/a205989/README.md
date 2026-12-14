# A205989 and isolated remainders

[Wilson's conjecture](https://oeis.org/A205989) concerns the least denominator whose reciprocal contains every block of $n$ decimal digits. Put $N=10^n$, with $n≥1$. The [reduction](../../reductions/oeis-a205989.R1.lean) and [long division proof](../../proofs/oeis-a205989.R1.H1.lean) give two implications for every positive denominator $k$.

* If $k≥N$ is prime with 10 a primitive root, every block occurs.
* If every block occurs and $2k<3N$, then $k≥N$ is prime with 10 a primitive root.

Thus the least candidate prime $p$ in the statement is the least denominator whenever $2p≤3N$. The proof uses no bound on $n$. In the remaining H2, a counterexample must have a smaller denominator $k$ with $3N≤2k<2p$. The statement assumes a least candidate exists. Existence alone gives no upper bound on the gap to it.

## Proof

After $i$ digits, let $r=10^i\bmod k$. The next $n$ digits encode $\lfloor Nr/k\rfloor$. The H1 proof constructs a bijection from integers below $N$ to words of length $n$, preserving leading zeros. It includes $i=0$ and makes no periodicity assumption.

For a candidate prime $p$, the powers of 10 visit every nonzero residue. Given a block $a<N$, use $r=\lfloor ap/N\rfloor+1$. Since $p>N$, this gives $ap<Nr<(a+1)p$ and $0<r<p$.

Conversely, assume all blocks occur and $2k<3N$. Block $N-1$ requires $N(k-r)≤k$. Hence $k≥N$ and $r=k-1$. This cannot be the initial remainder 1. The power of 10 giving this remainder is coprime to $k$, so 10 is also coprime to $k$.

Suppose $k=dm$ with $d,m≥2$. Choose $j<m$ such that $Nj\bmod m=\lfloor m/2\rfloor$ using the inverse of $N$ modulo $m$. Let $a=\lfloor Nj/m\rfloor$. Then

$$k/3 ≤ N(dj)-ak ≤ 2k/3.$$

Since $2k/3<N$, the two adjacent integers $dj-1$ and $dj+1$ lie strictly outside the interval $[ak/N,(a+1)k/N)$. Its only integer is $dj$, a multiple of $d$. No power of 10 modulo $k$ can equal that remainder. This rules out every composite, including prime powers for which counting distinct remainders alone would be insufficient.

Finally the order of 10 modulo the prime $k$ divides $k-1$ and is at least $N$ by counting blocks. A proper divisor is at most $(k-1)/2<N$, so the order is $k-1$.
