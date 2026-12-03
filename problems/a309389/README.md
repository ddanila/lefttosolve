# Prime fixed points in the triangular-divisor sequence

For an odd prime p, start with a(1) = 1. At index n choose the
least unused positive divisor of p n(n−1)/2. The scaled triangular
numbers are strictly increasing for n ≥ 2, so the entire triangular
number is always an available choice. In particular, a(2) = p.
The conjecture asserts that for sufficiently large p, every odd
prime q other than p satisfies a(q) = q.
[OEIS A309389](https://oeis.org/A309389) ·
[Navarrete and Orellana, Conjecture 6.1](https://arxiv.org/abs/1907.10023)

Every positive integer d occurs by index 2d, independently of p.
For d = 1 this is the initial term. Inductively, all smaller values
occur by 2d−2. At index 2d, the number d divides p d(2d−1).
If it has not already been selected, it is the least unused divisor.

For an odd prime q distinct from p, q is unused before index q.
Otherwise it would divide p n(n−1) for some n < q with n ≥ 2,
which is impossible. At index q it is an eligible divisor.
All potential competitors at most (q−1)/2 are already used
by the deadline bound. Any larger competitor less than q must
be a multiple p k with k dividing (q−1)/2, because the only
factor q in the triangular number is too large. The case k = 1
is already used at index 2. Thus q fails to be a fixed point
precisely when there is an unused p k with k ≥ 2 and
q = 2 k t + 1 for an integer t between (p+1)/2 and p−1.
These bounds are equivalent to (q−1)/2 < p k < q.
In particular every eligible q below 2p+3 is a fixed point.

A published partial result proves the fixed-point claim for odd primes
below $2p$, excluding $p$. That range is covered by the deadline
argument above. The reported misses for several scaling primes show
why the uniform conjecture needs a separate argument above that range.
[Published partial result](https://nntdm.net/volume-28-2022/number-2/302-317/)

The remaining question is whether the possible blocking multiples
are used in time for every sufficiently large p. Run
`python3 check.py 60000 7 11 97 541 547 1009 2003 5003 10007 20011 29989`.
The first misses for p = 7, 11, and 97 occur at q = 41, 433,
and 6,529 with selected values 28, 396, and 6,208. No misses
were found in the other eight runs through 60,000. This finite
check does not settle the conjectured uniform threshold.

A follow-up scan ran the same checker through index 60,000 for all 84
primes from 101 through 600. Seventeen had a miss. The largest scaling
prime with a miss in this scan was 211, with the first miss at index
6,977 and selected value 6,752. In all 17 first misses the selected
value divided by the scaling prime was 32, 64, 128, or 192.

## A constraint on the first miss

Fix an odd scaling prime p. Suppose q is the first odd prime other
than p that misses, and the rule selects p k at q. Then q is the
least prime exceeding p k in the progression 1 modulo 2k.
Indeed, if such a prime r lay strictly between p k and q, then k
would divide (r−1)/2, making p k a divisor of the scaled triangular
number at index r. Since p k is first selected at q, it would be
unused at r and smaller than r. Thus r would already be a miss.
The condition q ≡ 1 modulo 2k follows from the blocker
characterization above. All 17 first misses in the follow-up scan
satisfy this constraint.

## First misses above scaling prime 211

Run `python3 check.py 200000 211 223 227 229 233 239 241 251 257 263 269 271 277 281 283 293`.
The first miss for each of 223, 227, and 229 occurs at 161,921. The first
miss for each of 233, 239, and 241 occurs at 170,369. In all six cases
the selected divisor is `704p`, where `p` is the scaling prime.
No miss appeared through 200,000 for any of the nine primes from 251
through 293. Thus the absence of a miss above 211 in the earlier scan
depended on the index cutoff.

Extending the cutoff to 350,000 found eight more first misses. In every
case the selected divisor was `896p`.

| Scaling primes | First missed prime |
| --- | ---: |
| 251, 257 | 231,169 |
| 263, 269 | 241,921 |
| 271, 277 | 249,089 |
| 281, 283 | 259,841 |

No miss occurred through this cutoff for the 17 primes from 293
through 397. Reproduce the scan with
`python3 check.py 350000 251 257 263 269 271 277 281 283 293 307 311 313 317 331 337 347 349 353 359 367 373 379 383 389 397`.

A deeper scan with `python3 check.py 1000000 293 307 311 313 317`
found no miss through index 1,000,000 for any of the five scaling
primes. An independent trial-divisor implementation that computes
divisors of the scaled triangular number directly agreed with the
checker through index 500 for scaling primes 3, 5, 7, 11, 97, and 293.

## Infinitely many fixed primes for every scaling prime

Fix an odd prime `p` and let `L = lcm((p+1)/2, …, p−1)`.
If an odd prime `q ≠ p` satisfies `q ≡ −1 mod 2L`, then
`(q−1)/2 ≡ −1 mod L`. None of the possible blocker parameters
`t ∈ [(p+1)/2, p−1]` divides `(q−1)/2`, since each divides
`L` and is greater than 1. The blocker criterion then gives
`a(q)=q`. Dirichlet's theorem supplies infinitely many such primes.

More generally, all reduced residue classes modulo `2L` that
are not 1 modulo any `2t` give fixed primes, apart from the
possible exception `q=p`. This yields a positive lower relative
density among primes by the prime number theorem for arithmetic
progressions. In the exact scan through 20,000, the criterion
certified 1,135, 1,061, 1,047, 1,266, and 1,147 fixed primes for
scaling primes 3, 7, 11, 97, and 211, respectively.

## The proportion of possible misses tends to zero as p grows

For any miss at prime index `q`, the blocker criterion supplies a
divisor `2t` of `q−1` in the interval `(p,2p]`. Thus among prime
indices up to `X`, the miss count is bounded by the count of shifted
primes `q−1 ≤ X` having a divisor in that interval.

Apply [Ford's Theorem 6](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf)
with shift −1, `y=p`, and `z=2p`. For `X ≥ p²` and sufficiently
large `p`, this bounds the latter count by a constant times
`H(X,p,2p)/log X`, where `H` counts all integers with such a divisor.
[Ford's dyadic interval estimate](https://arxiv.org/abs/math/0607473)
bounds `H(X,p,2p)` by a constant times
`X / ((log p)^δ (log log p)^(3/2))`, with
`δ = 1 − (1 + log log 2)/log 2 > 0`.

Consequently the fraction of prime indices up to `X` that miss is
`O(1 / ((log p)^δ (log log p)^(3/2)))`, uniformly for `X ≥ p²`
and large odd scaling primes `p`. The bound tends to zero as `p`
grows. The conjecture requires this fraction to be exactly zero for
all sufficiently large scaling primes.
