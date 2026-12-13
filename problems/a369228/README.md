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
