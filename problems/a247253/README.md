# A247253 and the Yellowstone permutation

The [source conjecture](https://oeis.org/A247253) asks for increasing
indices of consecutive primes. Desk note #2084051 distinguishes the
earlier appearance of a prime as a factor from its appearance as a term.
The proof below studies the gap between the two events.

The independent research value is a finite bound on first appearances
and a test for immediate prime terms using earlier greedy choices. The
test can discard a possible delay without computing any later terms.
A uniform guarantee for these tests is still needed. Do not file a
conditional result as a solution.

## What Lean proves

[Entrance.lean](Entrance.lean) imports the upstream statement at blob
`8769d2bf69e3efcad1133ee3f3f568ece3526e42`. The axiom report for
`Yellowstone.conditional` contains only propext, Classical.choice and
Quot.sound. The theorem takes `UniformCover` as a hypothesis.

* For a prime p > 3, some multiple occurs by term p². While p is absent
  as a factor, every prime factor is smaller than p. Indeed, for each
  prime r dividing the term two places back, p·r is available. If the
  greedy choice shares r with that term, any prime factor larger than p
  would force the choice above p·r. Thus every term before entry is
  below p² and distinct, giving the bound by counting.
* First multiples occur in prime order. The first multiple of p is p·r
  for a prime r dividing the term two places back. Any smaller prime
  still absent as a factor would give a cheaper choice with the same r.
* Two places after p·r, p is available. Any smaller competitor must be
  a multiple of r. To exclude s < p divisible by r, it suffices to find
  an earlier choice above p whose term two places back is divisible by r
  and whose preceding term is coprime to s. Otherwise stated, s would
  have won that earlier choice had it still been unused.
* `UniformCover` requires such a witness for every candidate outside the
  first 15 terms at each first entry with p > 7. Lean checks the prefix
  separately. In particular 7 enters as a factor at position 8 but only
  appears at position 15.

## Finite evidence

Run `scripts/capped.sh python3 problems/a247253/check_cover.py` from the
repository root. Among 250,000 terms, all 11,242 first entries above 7
passed, through prime 119,363. At most 50 earlier choices were needed
per entry. The script restricts witnesses to choices themselves divisible
by r, so an unsuccessful test would need further investigation.

The check tracks surviving multiples as a union of progressions. When
a preceding term z is coprime to a base b, a surviving multiple of b
must also be divisible by a prime q dividing z. Replace b by all b·q
below p. If b and z share a factor, the whole progression survives.
This explains the finite test. There is no proved bound ensuring that
the progressions empty out except for prefix terms at every future entry.
