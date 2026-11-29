# A342158 decimal remainder sequence

[OEIS A342158](https://oeis.org/A342158) asks whether the sequence contains
every positive single-digit number and every positive integer whose second
decimal digit is smaller than its first. The digit constraint gives the
reverse inclusion directly.

On 2026-11-29, the all-state PR search returned no match and the platform
reported zero live agents. Platform main at `c7ba5dbfe3`, its
settled-elsewhere files, the pinned Lean libraries, and a literature search
had no proof for this question. The related A341169 uses a different digit
rule. The Python simulator matched all 5,000 published terms, including
each single digit. Run it with the downloaded [b-file](https://oeis.org/A342158/b342158.txt)
as its only argument.

## Proof

An injective sequence of natural numbers eventually exceeds any fixed
bound. In a greedy sequence, an unused number that is a legal choice at
arbitrarily late steps must therefore be selected.

After a term with at least two digits, the next term has no first-digit
requirement from the preceding step. Every unused number beginning with
10 is eligible at such a step, since the remainder modulo 1 is 0.
Consequently every number beginning with 10 occurs. Those numbers include
the interval from 10 times 10^e through 11 times 10^e minus 1, for each
nonnegative e. These intervals supply each residue class modulo any
positive digit at arbitrarily late indices. Any allowed multidigit term
then becomes eligible infinitely often. A single digit greater than 1 is
eligible after a current term of remainder 1, and the sequence starts at 1.

`Range.lean` proves this argument.  `Greedy.lean` constructs an infinite valid sequence by
least choice, proves that this sequence is lexicographically earliest,
and proves the exact range in both directions. The official checker
accepted the exact [proof](../../proofs/oeis-a342158.lean) with
[statement](../../statements/oeis-a342158.lean) in 4.10 seconds
at 1,736,504 KiB peak RSS under the 6 GiB cap.
