# MO 217529

[The question](https://mathoverflow.net/questions/217529) asks whether two shortest Artin words with equal values and the same index sequence have equal signs. Look for a finite counterexample. An equality needs a derivation by braid relations. A finite matrix image can independently exclude every shorter word.

At upstream `c09ffbc500` the root statement was present. The exact site queue was clear and the desk showed zero others. PR #264633 proposes a reduction. The other matching open batches do not include the root proof. The six settled files, public Lean code search and source question did not give a solution. In the two-generator braid group the standard integral shear matrices with exponent sum gave no shortest collision through length four. Some longer-than-minimal representatives already collide at four.

## Search on December 12

The [search](search.cpp) applies unreduced Burau matrices at t = 7 modulo 65521 to two fixed vectors. It checks inverses and braid relations on a basis before breadth-first traversal. For each point it records all final signed letters on shortest paths. A shortest collision with identical indices would have to end with opposite signs at some depth, since a common final letter can be cancelled. No such pair of final letters occurred in these orbits.

| Strands | Depth | Points at final depth | Peak KiB |
| --- | --- | --- | --- |
| 3 | 16 | 384852 | 60212 |
| 4 | 12 | 2975728 | 320000 |
| 5 | 10 | 2977464 | 377192 |
| 6 | 9 | 3039546 | 385736 |

Reproduce from the repository root with the corresponding strand count and depth.

```sh
g++ -DSTRANDS=4 -O3 -std=c++17 problems/mo-217529/search.cpp -o .oma/braid
scripts/capped.sh /usr/bin/time -v .oma/braid 12
```

I stopped the first development run (`scripts/capped.sh /usr/bin/time -v .oma/audit0604/search 12`, peak 2065412 KiB) after spotting overflow in the inverse. The second version exposed inconsistent inverse coefficients. The table uses the corrected version with basis checks.

The matrix orbit may have shorter representatives than the group. These results only screen for witnesses whose minimality that orbit could certify. [Holt and Rees](https://web.stevens.edu/algebraic/GTH/Files/Rees_talk.pdf) discuss the opposite-final-letter obstruction for restricted Artin groups. A proof for arbitrary Coxeter matrices or an explicit collision outside that argument is still needed.
