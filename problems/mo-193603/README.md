# MO 193603 — bounded cycles

For the [original question](https://mathoverflow.net/questions/193603), a cycle of length greater than one would give an explicit disproof. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/178a4cd25a43170aa69c881bfd5eb09a542f7a94/statements/mo-193603.lean) counts prime factors with multiplicity.

Every orbit eventually confined to [2, 200000000] reaches a fixed point, according to the finite check below. Any such orbit repeats by finiteness. The only cycles in that interval are the 11,078,938 fixed points, consisting of primes and 27. This leaves both cycles with larger maxima and unbounded orbits open, even from small seeds.

## Reproduce

From the repository root run

```sh
g++ -O3 -Wall -Wextra problems/mo-193603/cycles.cpp -o .oma/mo193603
scripts/capped.sh /usr/bin/time -v .oma/mo193603 200000000
```

Each prime power p^j adds p² to each multiple, giving the required multiplicity. For integers a,b ≥ 2 we have a²+b² ≤ (ab)², so each sum is at most the input squared. The program caps the input at 500 million, keeping all sums and sieve products in 64 bits. Integer comparisons correct the floating square root before the square test.

Removing fixed points and edges that exit the interval preserves all nontrivial cycles inside it. Each walk marks its path until encountering a terminal or a marked vertex. Only the current walk has marked vertices, so a marked vertex identifies a cycle. Clearing the entire path afterward prevents duplicate reports.

The run took 8.88 seconds and peaked at 1,566,092 KiB. Independent trial division agreed on every successor from 2 through 100,000. A separate test with an injected two-cycle with an incoming edge and a three-cycle detected both exactly once. This is an external computation, without a Lean certificate.
