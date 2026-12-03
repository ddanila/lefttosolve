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
