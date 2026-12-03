# A103959 finite prime-product obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/139555)
asks for a prime `q ≤ p_n` with `p_n q - 2` prime for each of the
first 3,000 primes `p_n`. The related sequence A103960 counts witnesses.
[OEIS A103959](https://oeis.org/A103959) · [OEIS A103960](https://oeis.org/A103960)

The 3 December screen found the merged statement and two reduction PRs
and no proof PR or active H1 agent. Searches of the platform
settled-elsewhere indexes, Mathlib, Formal Conjectures, related sequences,
and literature yielded no existing proof of H1 or general theorem
giving the required witness bound.

Exact trial division generated the first 3,000 primes and independently
verified every witness in the [OEIS b-file](https://oeis.org/A103959/b103959.txt).
The 3,000th prime is 27,449. The 50 distinct witnesses are at most 331,
and the largest tested product minus two is 6,101,321.

A Lean certificate can use a single verified prime count at 27,449
to bound the relevant prime ranks. It can then certify the witness
table for all primes up to that bound, with independent primality checks
on the small witnesses and the products. This avoids evaluating a
separate prime rank for every row. The [A247278 certificate](../a247278/README.md)
established that shared finite prime counts fit the checker on a larger
range. H2 still requires a uniform argument beyond the checked window.

The first generated certificate was 124,409 bytes. Its single-threaded Lean
run hit the 7 GiB cgroup limit after 331 seconds. The process RSS peaked
at 13,289,596 KiB, including shared mappings. The official checker run of
those bytes was interrupted with signal 15 before producing a verdict. The
dense per-block lists, which are padded with zeros at composite positions,
are replaced with sparse lists of prime and witness pairs. That reduces the amount of
list evaluation needed to retrieve witnesses.

Sparsity alone did not solve the memory issue. The single-factorial
sparse run was killed at the cap after 324 seconds. The next version
uses `165!` for prime candidates at most 27,449 and `2470!` for
larger products. Its first diagnostic run stayed within the cap and
exposed two issues. The equality for `165!` needed a scoped recursion
limit, and the last block needed to ignore positions above 27,449.
The official checker accepted the corrected 64,203-byte file in 36
seconds on 2026-12-03, including the prerequisite build.

Regenerate the accepted certificate with
`python3 problems/a103959/generate.py b103959.txt` from the repository root.
