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

## From the first candidate to a bounded search

The [second reduction](../../reductions/oeis-a205989.R1.H2.R1.lean) refines the remaining H2. It settles the one-digit case and excludes any counterexample with
$p+\lfloor\sqrt p\rfloor≤2N+1$. Here $p$ is the least candidate prime. For $n=1$, the candidate 17 gives $p≤17$, so this bound applies.

Suppose a smaller covering denominator $k<p$ exists. If $k<2N$, the last block still forces coprimality with 10. A prime denominator would have to be a candidate by the same order argument. For a composite write $k=dm$ with $d$ its least prime factor. Choose $j$ as before. Now the distance from $N(dj)$ to the left endpoint $ak$ is at most $k/2$, and the distance to the right endpoint is at most $(k+d)/2$. The right endpoint is excluded. Thus $k+d≤2N$ still isolates the nonunit and is impossible. Since $d≤\sqrt k$ and $k≤p-1$, we obtain the stated threshold. If $k≥2N$ the threshold follows directly.

### An explicit covering denominator

Let $K$ be the first power of seven strictly greater than $2N$, so $K≤14N$. Every block occurs in $1/K$. Indeed, 10 has order six modulo seven and $10^6-1$ is divisible by seven exactly once. Lifting the exponent gives
$v_7(10^{6m}-1)=1+v_7(m)$ for positive $m$. Therefore 10 has order $6·7^a$ modulo $7^{a+1}$ and hits every unit. Each interval $[bK/N,(b+1)K/N)$ contains the two consecutive integers immediately above $bK/N$. At least one is a unit.

Consequently $p>K$ would itself disprove minimality. The theorem `necessary` proves $p≤K$ from the original remaining obligation. The new H1 asks for this necessary prime bound. H2 asks to eliminate the remaining denominators below both $p$ and $K$ when $p$ exceeds the threshold above. These two statements still range over all $n≥2$. The finite bound for each $n$ does not give a uniform proof of either.
