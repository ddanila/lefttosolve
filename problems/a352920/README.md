# A352920 — multiples preceding an all-ones mask

[OEIS A352920](https://oeis.org/A352920) asks about neighbors of
2^i − 1 in [A109812](https://oeis.org/A109812). Write P = 2^i.
[H1](../../proofs/oeis-a352920.R1.H1.lean) proves that every positive
q with 3·4^(q+1)·11^i < 2·16^i has qP visited strictly before the
predecessor. Thus both neighboring quotients exceed every such q.
The cutoff grows linearly with slope log(16/11)/log(4).

For each low mask c, take the successor of its i-bit complement.
Its residue is a submask of c. If qP is missing, the quotient is
at most q for nonzero c. Give zero the artificial quotient q+1.
Weight each mask by four to the power of its quotient. Proper
residues charge at most a third of total weight by a geometric sum.
Deleting the highest bit of a mask with full residue costs a factor
of four, so full-residue weight grows by at most 11/8 per bit.
Comparing total weight with P gives the contradiction.

This builds on @eoin-or's A352923 greedy lemmas and desk contributions
by @wzwzwz9394 (#2414296), @brennanmceachran (#2479057) and @vavo
(#2612391). The contribution is a formal bound, not a stronger
asymptotic constant than the desk argument.

[The reduction](../../reductions/oeis-a352920.R1.lean) leaves H2 open.
When the predecessor quotient is at most i, show the remaining
multiples through iP occur before the mask, allowing the predecessor
itself. The weight argument alone does not reach that range.
