# MO 95972, Hom-order on maximal submodules

The finite check uses the split local algebra over F₂ with three radical
generators and square-zero radical. Both modules have top dimension three
and socle dimension two. It allows the radical of a module to be a proper
subspace of its socle. The general question also allows other algebras,
fields and dimensions. [Source question](https://mathoverflow.net/questions/95972/endomorphismrings-of-maximal-submodules)

Write a module as an effective top (T), a socle (S), and an injective
map from (T) into (operatorname{Hom}(J,S)), where (J) is the
algebra radical. Identify (T) with its image. A module map from a test
module ((U,V)) to ((T,S)) consists of a linear map (g:V	o S) taking
the action matrices of (U) into those of (T), the map on tops uniquely
determined by (g), and an arbitrary map (U	o S). The dimension of
the arbitrary part cancels when comparing targets with equal socle
dimensions. The test only needs to count the compatible (g).

Cyclic tests see the annihilator of each individual top vector. The script
exhibits two modules that pass all these comparisons in the proposed order,
although one source coatom has no target coatom passing the same comparisons.
A two-generator test rejects the original module pair. In particular, the
pair does not refute the full Hom-order claim.

The script tests all 1,395 three-dimensional subspaces of the six-dimensional
matrix space against 147 representatives whose tops have dimension at most two
and whose socles have dimension two. All 28,035 ordered pairs surviving these
necessary tests have the coatom property for the full Hom-order. For each
source coatom the script finds a chain of splits that reaches a target coatom
up to a change of socle basis. Each split replaces a module by the direct sum
of a submodule and its quotient, which weakly increases all incoming Hom
dimensions by left exactness. Thus the finite result covers the full set of
test modules in this slice.

```sh
python3 problems/mo-95972/check_radical_square_zero.py
```
