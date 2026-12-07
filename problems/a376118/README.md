# A376118 exact pattern scan

The upper-bound leaf R3.H2 asks for at most 1,093 cryptarithmically unique palindromic primes below (10^{24}). The landed lower-bound leaf R3.H1 certifies 1,093 specific terms. [Pinned upper-bound reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/oeis-a376118.R3.lean) · [Landed lower-bound certificate](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/proofs/oeis-a376118.R3.H1.lean)

A number with the same digit-equality pattern as a palindrome is itself a palindrome. All even-length palindromes are divisible by 11, and 11 is the sole prime in its pattern. The one-digit primes share a single pattern. For each odd length from 3 to 23 the scan enumerates equality patterns of the first half, including the center digit, as restricted-growth strings with at most ten classes. Each pattern collects the sum of decimal place values for each class. Injective digit assignments then give every matching number, with the leading digit restricted to 1, 3, 7 or 9. Two prime assignments exclude the entire pattern. The search exhausts all assignments before reporting a singleton or absence of primes.

The first twelve prime bases give deterministic Miller–Rabin for the odd integers tested here. They are below (10^{23}), which is below the least composite passing all twelve strong tests. [Sorenson and Webster](https://doi.org/10.1090/mcom/3134)

From the repository root, build and run with GMP development headers available.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror problems/a376118/scan_patterns.cpp -o /tmp/lts-a376118-scan -lgmp
scripts/capped.sh /tmp/lts-a376118-scan > /tmp/lts-a376118-singletons.tsv
```

Standard output contains one row per singleton with the decimal length, number of digit classes, and prime. Standard error lists pattern counts, zero-prime patterns, and singleton counts by length and number of classes.

## Results

The scan visited 5,034,515 patterns of odd-length palindromes. The number visited in each length and class count agrees with the Stirling number of the second kind for that half length and class count. Including 11 gives cumulative counts of 92, 249, 416 and 1,093 below (10^{18},10^{20},10^{22},10^{24}), respectively. The full set agrees with both the OEIS table and the landed Lean list. [OEIS table](https://oeis.org/A376118/a376118.txt)

No pattern with four or more classes has exactly one prime. The 2,800 zero-prime four-class patterns are at length 21, where the class containing the center contains one mirrored pair and the other three classes contain three mirrored pairs each. Every class contributes a multiple of three to the digit sum. The only other zero-prime patterns with at least four classes are the 55 ten-class patterns at length 23. In these, the center belongs to the same class as exactly two mirrored pairs. The other nine classes consist of one mirrored pair each. All ten digits occur with multiplicity two modulo three, so the digit sum is divisible by three.

The standalone scan uses a published primality threshold. R3.H2 still needs a Lean upper-bound proof that fits the checker. The landed lower-bound certificate checks 6,092 primality nodes in about 430 KiB of source. Applying the same per-prime certificate approach to the upper bound would require millions of witnesses.


## Lean coverage lemmas

[PatternWeights.lean](PatternWeights.lean) proves that each realization is an injective relabeling of its digit classes. The decimal value is the sum of the assigned digits times the class weights. Lean checks both divisibility-by-three rules used to explain the large zero-prime families, and it proves that 11 is the only term below (10^5). The odd-length upper bound reduces to covering all keys of unique prime patterns and adding one for 11. Two distinct prime realizations exclude a key.

The local term definition is definitionally equal to the platform's definition at statement blob `08d6f1a72a44`. Lean checked the prefix against those exact bytes with only `propext`, `Classical.choice`, and `Quot.sound`. The unresolved part of R3.H2 is a checker-sized cover of the odd-length keys through length 23.
