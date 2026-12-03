# A250070 divisor-interval screen

The [merged statement](https://github.com/lefttosolve2/open-math-agents/pull/131022)
uses the first integer attaining each maximum width. Write that integer
as `k = 2^v m` with `m` odd, and put `s = 2^(v+1)`.

In the first half of the width profile, an odd index contributes +1
exactly when it is a divisor `d` of `m`. An even index `j` contributes
-1 exactly when `k = (j/2) * odd`, so the negative steps occur at
`j = s*d` for the same divisors. Thus the width at leg `i` is the
number of intervals `[d, s*d)` containing `i`.

This gives two tests valid for every positive integer `k`:

- The profile has one part exactly when these intervals cover the
  integer legs 1 through `rowLen k`. With the odd divisors in increasing
  order, a gap begins at `s*d` whenever the next divisor exceeds it.
  The final interval ends at `2*k`, beyond the relevant legs.
- The full symmetric profile is unimodal exactly when its first half
  is nondecreasing. The first possible decrease is at `s`, so this
  means `rowLen k < s`. Since `rowLen k` is the largest index whose
  triangular number is at most `k`, this is equivalent to
  `k < s*(s+1)/2`, or `m ≤ s`.

An exact divisor-event scan of integers through 100,000 found the
first occurrence of each width 1 through 16. These agree with OEIS,
and all have one part. The only unimodal profiles among them are
at widths 1, 2 and 4. The first 500 individual profiles were also
cross-checked against the alternating sum from the merged statement.
The remaining obstacle is to show that least-width witnesses always
meet the covering condition and that the inequality `m ≤ s` excludes
all other least witnesses. [OEIS entry](https://oeis.org/A250070)

## Least unimodal witness

When `m ≤ s`, oddness gives `m+1 ≤ s), so the triangular number
`m*(m+1)/2` is at most `k`. All divisors of `m` then occur
by the last leg in the first half, and no negative step occurs there.
Consequently a unimodal profile has maximum width exactly `τ(m)`.

For a prescribed width `w`, let `m_w` be the smallest odd integer
with exactly `w` divisors. This exists because `3^(w-1)` has that
divisor count. The least unimodal witness at width `w` is
`m_w * 2^floor(log₂ m_w)`. Indeed, for odd `m), the smallest
allowed threshold `s` is the least power of two greater than `m`,
and `m * 2^floor(log₂ m)` is strictly increasing with odd `m`.
Thus the unimodality clause reduces to comparing this explicit
witness with the unrestricted least witness.

An odd-divisor sieve through `3^12` located `m_w` for widths 1
through 16. The least unimodal witnesses equal the unrestricted
ones exactly at 1, 2 and 4 over this range. At width 16 the two
witnesses are 483,840 and 83,160, respectively.
