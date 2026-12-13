# Prime products starting at a fixed index

[MathOverflow 87240](https://mathoverflow.net/questions/87240) asks whether
a nonempty product of the primes immediately following the first $i$ primes
can equal 1 modulo the product of those first $i$ primes. For $i=2$,
$5\cdot7\cdot11\equiv1\pmod6$.

The [reduction](../../reductions/mo-87240.R2.lean) is conditional on H2,
the common-slope case of Dickson's conjecture. For positive $A$ and
nonnegative $C$, take the forms $An+C+x$ for a finite set of offsets
$x$. Assume that for each prime there is an $n$ making all the forms
nonzero modulo that prime. H2 asserts that arbitrarily large $n$ make
all the forms prime. **This assumption remains open.**

## From tuples to consecutive primes

The theorem `prescribed` realizes any finite ordered list of invertible
residues modulo $m$, including repetitions, arbitrarily late in the primes
under H2. For length $k$, lift each residue to a unit modulo $M=m k!$
and place successive lifts in disjoint intervals of length $M$.
Use the Chinese remainder theorem to give each unselected position a
prime divisor larger than the span. These divisors preserve coprimality
at all selected positions. The factor $k!$ handles the small primes in
the admissibility check. Larger primes leave at least one class free.

## From consecutive primes to products

The [finite lemma](../../proofs/mo-87240.R2.H1.lean) enumerates the units
as $u_1,\ldots,u_h$ and takes letters $u_1,u_1^{-1}u_2,\ldots,u_{h-1}^{-1}u_h$.
Their nonempty prefix products are precisely the units. Whatever unit
the product has reached before the block, multiplying by successive
prefixes visits every unit. The theorem `visits` retains the fixed starting
index and allows an arbitrary target unit and lower bound on the length.

The covering idea comes from @CBaquero (desk note #613036). The isolation
and indexing arguments adapt @i-qedaudit's A401688 R1. Compare
[Lau's work on residue patterns](https://arxiv.org/abs/2409.12819).
A subsequence of the prescribed list need not retain the covering property.
