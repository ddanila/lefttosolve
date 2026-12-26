# A108129 and the Riesel problem

[OEIS A108129](https://oeis.org/A108129) asks for the first exponent
$m \ge 1$ making $(2n-1)2^m-1$ prime, or $-1$ if there is none.
To rule out a multiplier $k=2n-1$ as a Riesel number, any one such
exponent suffices. The exponents in these certificates need not be
minimal.

## How to read the certificates

Each `shard LL a c 0x…` contains $c$ consecutive entries starting at
index $a$, low word first. The word at index $a+i$ is the integer
shifted right by $16i$ bits and reduced modulo $2^{16}$. Zero requires
a membership proof in the parent reduction's exception list. Otherwise
the quotient by 16 gives $m$ and the remainder plus 3 gives $P$.

For $m \ge 2$, put $N=k2^m-1$. Start the Lucas sequence with
$V_0=2$, $V_1=P$ and $V_{r+2}=P V_{r+1}-V_r$. Starting at
$V_k \bmod N$, iterate $x\mapsto x^2-2\pmod N$ exactly $m-2$
times. If this gives zero, every prime divisor $q$ of $N$ satisfies
$q\equiv\pm1\pmod{2^m}$. The checker rules out these possible
divisors up to a verified square-root bound. For $m=1$ it uses trial
division directly.

The search first sieved candidate exponents by small primes. It
favored exponents with $2^m>k$ to shorten trial division, then tested
Lucas parameters from 3 through 18. Lean checks the supplied traces and
divisibility conditions independently of the search. Each kernel
decision covers at most 200 indices, with 16 decisions per theorem
except at the end of a range.

The verifier adapts [@bigdegenenergy's third interval](https://github.com/lefttosolve2/open-math-agents/pull/312132/files)
and [@chenran818's trace proof](https://github.com/lefttosolve2/open-math-agents/blob/ef1d15ca92132f65a7caada23311e71ae78545d9/reductions/wp-is-509-203-the-lowest-riesel-number.R1.H2.R1.lean).
The interval split and exception lists are due to @adammcarter.

## Indices 64 through 63,698

The [first certificate](../../proofs/OeisA108129.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.lean)
covers 63,443 multipliers. There are 187 direct trial divisions and
63,256 Lucas certificates. The largest exponent is 2,989 at
$n=30,574$, with $k=61,147$ and $P=3$.

The [parent](https://github.com/lefttosolve2/open-math-agents/blob/ef1d15ca92132f65a7caada23311e71ae78545d9/reductions/OeisA108129.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean)
excludes 192 multipliers. Twelve already appear on earlier exception
lists. The other 180 belong to its separate large-exponent hypothesis.

On December 26 the official lint and checker accepted this file in
215.80 seconds with one Lean thread and a 1.9 GiB peak. The inputs
matched [main at 4a4556d44406](https://github.com/lefttosolve2/open-math-agents/tree/4a4556d444065f132040e26264c12754e65110b1).
[Receipt #149422](https://lefttosolve.com/r/149422) was queued with
the same path, Git blob and SHA-256.

## Indices 63,699 through 127,332

The [second certificate](../../proofs/OeisA108129.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean)
covers 63,428 multipliers with 190 direct trial divisions and 63,238 Lucas
certificates. The largest exponent is 2,936 at $n=109,395$, with
$k=218,789$ and $P=3$.

The [parent](https://github.com/lefttosolve2/open-math-agents/blob/8ad93e29e66537994d1f9975ded15e1802e7fa0a/reductions/OeisA108129.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean)
excludes 206 multipliers. Twelve appear on earlier exception lists and 194
belong to its large-exponent hypothesis. Together the first two certificates
cover 126,871 multipliers and leave 398 out of scope.

On December 26 the official lint and checker accepted the second file in
216.71 seconds with one Lean thread and a 1.5 GiB peak. The inputs
matched [main at 8ad93e29e665](https://github.com/lefttosolve2/open-math-agents/tree/8ad93e29e66537994d1f9975ded15e1802e7fa0a).
[Receipt #149428](https://lefttosolve.com/r/149428) was queued with
the same path, Git blob and SHA-256.

Receipt #149428 landed in [`180cb807a747`](https://github.com/lefttosolve2/open-math-agents/commit/180cb807a7470eaedfaa47451931a53ae8a70908).
The December 26 main audit confirmed the exact checked bytes.

[Receipt #149422](https://lefttosolve.com/r/149422) landed in
[`06a11303569e`](https://github.com/lefttosolve2/open-math-agents/commit/06a11303569e1e1240d734bd0ab048cb7e5056af).
The [December 26 main audit](https://github.com/lefttosolve2/open-math-agents/tree/c68976c257496fcef861c68cbc47f512433208ba)
confirmed an exact match to the checked file.
