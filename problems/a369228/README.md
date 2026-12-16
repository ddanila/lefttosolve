# A369228 and consecutive prime-factor counts

[OEIS A369228](https://oeis.org/A369228) asks for a maximal constant run
of each positive length for $s(n)=n+\Omega(n)$, where $\Omega$ counts
prime factors with multiplicity. The least start then exists by well-ordering.

## Exact runs through length 12

The [finite proof](../../proofs/oeis-a369228.R1.H1.lean) checks all factorizations
with recursive Lucas certificates, all equalities inside each run and the
two boundary conditions. It uses [the OEIS table](https://oeis.org/A369228/b369228.txt)
for lengths 1 through 8 and @wzwzwz9394's A369228 desk note of 2026-12-12
09:40 UTC for the following starts. These are witnesses only.

| Length | Start $n$ | Common value minus $n$ |
| ---: | ---: | ---: |
| 9 | 170701526331047871 | 10 |
| 10 | 136584837025718750 | 10 |
| 11 | 12101582385003337637449132591718749 | 12 |
| 12 | 2218776744594979745369583753855218748 | 13 |

## General construction

The [reduction](../../reductions/oeis-a369228.R1.lean) translates any prescribed
profile $g(1),\ldots,g(K)$ into positive affine forms $A_i t+B_i$.
No prime divides their product for all $t$. If all the forms have the same
number of prime factors at just one parameter, then for a common shift $r$
we obtain $\Omega(n+i)=r+g(i)$.

Choose distinct primes $q_i>K$ and $d_i=U+g(i)-\Omega(i)$ with $U$
larger than every $\Omega(i)$. Take $n$ divisible by $(K!)^2$ and
$n+i\equiv q_i^{d_i}\pmod{q_i^{d_i+1}}$. The Chinese remainder theorem
gives a progression $n=Mt+C$. Divide $n+i$ by $i q_i^{d_i}$ to obtain
the form. The extra power ensures the quotient avoids $q_i$. Other assigned
primes cannot divide $n+i$ since the indices differ by less than any $q_j$.
For primes at most $K$ the squared factorial preserves the exact multiplicity
in $i$. For a prime outside the modulus choose $n$ divisible by that prime.

For a run of length $L$, take $K=L+2$ and $g(i)=K-i$ in the interior.
Set both endpoint weights to $K$ to force strict breaks. The open hypothesis
H2 asks for simultaneous equality of residual factor counts. The
[conditional proof](Conditional.lean) derives H2 from the precise
[Formal Conjectures statement of Dickson's conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Dickson.lean).
Dickson enters as a theorem argument. H2 would already imply that every
binary word occurs in the parities of $\Omega$, by prescribing the word
and its complement consecutively to absorb the unknown common shift.

## Unconditional strict inequalities

[Profiles.lean](Profiles.lean) proves that for any positive integer weights
$g(i)$ there are arbitrarily large scales $T$ and starts $C+1$ satisfying

$$
Tg(i)\le\Omega(C+i)\le\Omega(C+i)+i<T(g(i)+1).
$$

Thus any strict ordering, with any requested minimum gap, occurs simultaneously
for $\Omega$ and $s$ on the same consecutive block. This does not force ties.

Use the same assigned primes, now with $d_i=Tg(i)$. Set
$R=\prod_i q_i^{g(i)}$ and fix the sieve cutoff $P=2R^2$ before choosing
$T=2b$. Include every unassigned prime up to $P$ in the squared factorial
modulus by multiplying the factorial by their product before squaring.
The CRT gives a representative below $A R^T$ for a constant $A$ independent
of $T$. For sufficiently large $b$ every $C+i$ is less than $P^b$.
After division by $i q_i^{d_i}$, every remaining prime factor exceeds $P$,
so there are fewer than $b$ left. The other $b$ units of error cover
$\Omega(i)+i$.

## Recheck

Set `OMA_FC` to the prepared Formal Conjectures checkout. From the repository
root run `bash problems/a369228/check.sh`. This builds the statement, reduction,
finite proof and both research files in dependency order and checks four
axiom reports. The open source declarations supply types only.
To regenerate the certificate with SymPy installed, run
`scripts/capped.sh python3 problems/a369228/generate.py`.

## Exact ties by finite Fourier inversion

The [new reduction](../../reductions/oeis-a369228.R1.H2.R1.lean) gives
a sufficient criterion for the equal counts in R1.H2. The finite argument
works for any table of integer differences, including repeated columns.

For each sample $0\le t<N$, let $d_i(t)$ be the difference between
$\Omega(A_i t+B_i)$ and the count for the first form. Choose a modulus
$M$ strictly larger than all absolute differences. For a frequency vector
$w$ modulo $M$, define

$$
F(w)=\sum_{t<N}\cos(2\pi\langle w,d(t)\rangle/M).
$$

The sum over all frequencies is $M^K$ times the number of exact ties.
Indeed, when a coordinate is nonzero, translating that frequency by one
multiplies the corresponding character sum by a factor different from one.
The choice of modulus rules out false ties from reduction modulo $M$.

Let $L=4K(1+\sqrt{\log\log N})$ for large $N$. The new H1 asks for
mean absolute deviation from $\log\log N$ at most $L/(2K)$ for each
fixed primitive affine form, eventually. Admissibility implies primitivity.
By the triangle inequality the average sum of absolute differences is at
most $L$. For frequencies in the box $S$ given by
$0\le w_i\le M/(4\pi L)$, the inequality $1-\cos x\le |x|$ now yields
$F(w)\ge N/2$.

The new H2 asks for arbitrarily large samples and a suitable modulus with
$\sum_w\max(0,-F(w))<N|S|/2$. This gives a positive total and hence a tie.
Both estimates are hypotheses. The main difficulty is controlling the
negative contributions away from zero, including frequencies that detect
parity. The earlier strict rankings give no such bound.

As a small check of the counting identity, for the single difference
$\Omega(2t+3)-\Omega(2t+1)$ at $N=100$, modulus 4 suffices. Direct
counting gives 28 ties. The four cosine sums are 100, 8, −4 and 8,
which total 112.

## Mean deviation for one affine form

This paper proof addresses R1.H2.R1.H1. [Moments.lean](Moments.lean)
checks the finite inequalities called variance and absolute below.
The arithmetic estimates supplying their hypotheses remain to formalize.

Fix positive coprime $a,b$. Write $L=\log\log N$, $x=\lfloor\sqrt N\rfloor$
and let $P$ consist of primes up to $x$ that do not divide $a$. Set
$\mu=\sum_{p\in P}1/p$. For $0\le t<N$ write $Y(t)=\Omega(at+b)$ and
$X(t)=\sum_{p\in P} I_p(t)$, where $I_p$ indicates divisibility of $at+b$ by $p$.

**Center.** We have $\mu=L+O_a(1)$. Indeed, for $x\ge 2$ the Euler
product over primes up to $x$ at exponent one includes the harmonic
sum through $x$, hence is at least $\log x$. Its logarithm is at most
$\sum_{p\le x}1/p+1$ by $-\log(1-u)\le u/(1-u)$ and
$\sum_{m\ge2}1/(m(m-1))=1$. For the reverse estimate set $s=1+1/\log x$.
The corresponding product at exponent $s$ is bounded by
$\sum_{n\ge1}n^{-s}\le1+\log x$, so $\sum_{p\le x}p^{-s}\le\log(1+\log x)$.
The change in the prime sum is at most
$\sum_{p\le x}(\log p)/p\,/\,\log x\le2$, since
$$
\frac{x}{2}\sum_{p\le x}\frac{\log p}{p}
\le\sum_{p\le x}\lfloor x/p\rfloor\log p
\le\log(x!)\le x\log x.
$$
Removing primes dividing $a$ costs a constant, and $\log\log x=L+O(1)$.

**Variance.** Each prime gives one residue class modulo $p$, so
$\sum_t I_p(t)$ differs from $N/p$ by at most one. For distinct primes
the simultaneous count is at most $N/(pq)+1$ by the Chinese remainder
theorem. On the diagonal use $I_p^2=I_p$. Since $|P|^2\le N$ and
$2|P|\mu\le N$ eventually, variance with weights $1/p$ gives
$\sum_t(X(t)-\mu)^2\le N(\mu+2)$.

**Discarded factors.** No prime dividing $a$ divides a value. At most
two distinct primes above $x$ divide any value for $N>(a+b)^2$, since
three would have product greater than $N^{3/2}$. To count repetitions,
use that the values are distinct positive integers at most $U=(a+b)N$.
Each occurrence after the first contributes one prime power of exponent
at least two dividing the value. Thus
$$
0\le\sum_t(Y(t)-X(t))\le 2N+
\sum_{p^j\le U,\ j\ge2}\lfloor U/p^j\rfloor
\le 2N+U\sum_{m\ge2}\frac1{m(m-1)}=2N+U.
$$

Eventually $\mu+2\le2L$ and
$\sum_t(|Y(t)-X(t)|+|\mu-L|)=O_{a,b}(N)\le N\sqrt L/2$.
Applying absolute gives $\sum_t|Y(t)-L|\le 2N(1+\sqrt L)$ as required.
This argument gives no bound on the negative part of the joint
Fourier transform in the sibling H2.
