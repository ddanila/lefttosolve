# A327701 first crossings

[OEIS A327701](https://oeis.org/A327701) asks when the maximum in base n
equals n−1. The [merged reduction](https://github.com/lefttosolve2/open-math-agents/blob/10dc708fb42269450e70672a4e564e36a64ab823/reductions/oeis-a327701.R1.lean)
handles prime bases, base 2 and bases with an odd prime predecessor.
The two remaining cases concern composite n with composite n−1.
For each such n it suffices to find a prime index at which the next
prime exceeds n. Indexing starts at 1.

## Results through base 100000

Both programs agree on the first crossing for all 80816 remaining bases.
The table gives the latest first crossing in each group. The final column
is the next prime before its base-n digits are reversed.

| Case | Bases checked | Base | Index | Prime |
| --- | ---: | ---: | ---: | ---: |
| H1 odd | 40408 | 35733 | 36311047 | 35747 |
| H2 even | 40408 | 91202 | 4942909 | 91229 |

The following commands run from the project root. Keep assertions enabled.

```sh
work=$(mktemp -d)
for name in escape replay; do
  scripts/capped.sh g++ -O3 -std=c++17 -Wall -Wextra "problems/a327701/$name.cpp" -o "$work/$name"
done
scripts/capped.sh "$work/escape" > "$work/data"
sha256sum "$work/data"
scripts/capped.sh "$work/replay" < "$work/data"
```

Expected SHA-256 of the ordered triples of base, index and prime is
`bfe217c3630c92cdabb67971312c5fc514a35e606e94ef7dd50f2ea923fd76ba`.

## Skipping composite runs

At index n the value is 1 since n reverses to 1. List the nonprimes
from 1 through n−1 in increasing order, starting with 1. Each composite
step moves one place around this cycle. For a prime value q use the
position of the last nonprime below q. This gives the correct successor
on the first composite step. All prime indices beyond n are odd, so
there is always such a step before another prime index. This use of
nonprime ranks also appears in [@kumagi's phase argument](https://github.com/lefttosolve2/open-math-agents/pull/284018).

The search skips each run by modular addition. The replay starts at
index 1 and takes every step separately. It checks that all choices
before the reported crossing are at most n and the final one is n+t
with 0 < t < n. The reversal is therefore tn+1 > n.

## Why large gaps alone are insufficient

Consider base 22 with its cycle of 13 nonprimes. If the state just
after a prime index is 17 and the next prime gap is a multiple of 13,
the state returns to 17 at that next prime index. Indeed the rank of
17 is the position of 16. Advancing by one less than a multiple of
13 gives 15, whose next prime is 17. Thus even arbitrarily large gaps
of this residue cannot force an escape from that state. This is a
conditional transition, not a claim about the actual orbit of base 22.
The finite checks leave the unbounded prime scheduling problem open.
