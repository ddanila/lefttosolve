# A067348 divisibility screen

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
interprets “most” in the [OEIS conjecture](https://oeis.org/A067348) as
natural density one. Put (m=k(2k-1)). A failure means that some prime
dividing (2m) has fewer carries in the base-(p) addition (m+m)
than its exponent in (2m), by Kummer's theorem.

## Two restrictions on the obstructing primes

- If (p^2>2k) and (pmid k), write (k=ps), with (s<p/2).
  The digit of (m) at place (p) is (p-s), which gives a carry.
  If (p^2>2k) and (pmid 2k-1), write (2k-1=pr), with (r<p)
  odd. The digit at place (p) is ((p+r)/2), again giving a carry.
  For (k>1) these primes are odd, and each occurs only to the first
  power in (2m). At (k=1) divisibility holds directly.
- For each fixed prime (p), the indices it obstructs have density
  zero. On each eligible residue of (k) modulo (p), the map
  (kmapsto m) is a bijection onto the corresponding residue of
  (m) modulo every (p^r). For odd (p) the eligible residues
  satisfy (k=0) or (2k=1) modulo (p). For (p=2) take both
  residues. To see the bijection, lifting (k) by (t p^r) changes
  (m) modulo (p^{r+1}) by (t p^r(4k-1)), and (4k-1) is a
  unit in all eligible residues. Thus the digits of (m) above the
  units digit are uniform when counting modulo (p^r). Every digit
  at least (lceil p/2ceil) forces a carry. For any fixed (E),
  the fraction of these residues producing fewer than (E) such
  digits tends to zero as (r) grows. The omitted indices with
  (v_p(2m)>E) have density tending to zero as (E) grows, by
  counting the residues with (m=0) modulo (p^{E+1-v_p(2)}).

An exact scan factors (2m) by factoring (k) and (2k-1), then counts
one carry for each power (q=p^ile 2m) with (2(mmod q)ge q).
Direct binomial evaluation cross-checked the first 60 indices. The
exception counts at cutoffs 100, 1,000, 10,000 and 100,000 were
15, 113, 1,016 and 9,025. The first five exceptions were 8, 18, 20, 23
and 35, as in OEIS.

The density conjecture still needs a uniform estimate on the indices
obstructed by primes between a large fixed cutoff and (sqrt{2k}).
