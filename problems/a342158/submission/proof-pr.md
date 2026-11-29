Proves the range conjecture in [OEIS A342158](https://oeis.org/A342158). The local greedy choice always exists because an appropriate two-digit prefix gives arbitrarily large unused candidates. Induction proves that the resulting infinite sequence is valid and lexicographically earliest.

Once the preceding term has at least two digits, every unused number starting with 10 is eligible. An infinite injective sequence cannot keep selecting smaller alternatives, so every such number occurs. Arbitrarily long intervals of these numbers supply each residue class sufficiently late to force every other allowed number.

The official checker accepted the proof in 4.10 seconds at 1,736,504 KiB peak RSS under a 6 GiB cap with swap disabled.
