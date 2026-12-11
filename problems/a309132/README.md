# A309132 cofactor conditions

The merged H3 leaf asks whether the Carmichael cofactor conditions
force a Giuga cofactor condition to fail. For a prime p with
cofactor m greater than one, the two conditions say that p−1 and
p both divide m−1. Since they are coprime, m is at least p(p−1)+1.

[Cofactor.lean](Cofactor.lean) checks this bound and proves the
H3 conclusion for sets of two or three primes, with no parity
restriction. At the largest prime p there are at most two other
factors and each is at most p−1, so that cofactor is at most
(p−1)². The general leaf still requires handling larger sets.
