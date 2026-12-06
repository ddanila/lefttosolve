# Pairwise coprime nonunit dimensions

A simple integral fusion ring of Frobenius type and rank
four or five cannot have nonunit dimensions all greater
than one and pairwise coprime.

Write those dimensions in increasing order as
d₁,…,d_n, with n=3 or 4. Each divides the total dimension
D=1+Σd_i², so their product divides D. Put
k=D/(∏d_i), a positive integer. The equation

    1+Σd_i² = k∏d_i

admits the mutation replacing the largest entry c by
the other root c′ of its monic quadratic. Concretely,
c+c′=k∏_(d_i≠c)d_i, where the product omits only the
chosen occurrence, and cc′=1+Σ_(d_i≠c)d_i².
The new entry is a positive integer and the mutation
preserves pairwise coprimality since c′≡−c modulo each
unchanged entry.

## Descent

While at least two entries exceed one, let b be the
second-largest entry and let q be the product of those
before b. At b the quadratic has value

    1+Σ_(i≤n−2)d_i² − (kq−2)b².

If at least two entries before b exceed one, then
kq≥6 and the sum of their squares plus one is at
most 2b²+1. Hence the displayed value is negative.

If exactly one entry before b exceeds one, call it a.
The value is a²+n−2−(ka−2)b². The case ka≤2 is
impossible: the only possibility is a=2 and k=1,
and the defining equation becomes (c−b)²+a²+n−2=0.
For ka=3, a=3 and b≥4 by pairwise coprimality, so the
value is negative. For ka≥4, a<b and n≤4 give
a²+n−2−2b²<0.

If every entry before b is one, the equation is
c²+b²+n−1=kbc. It forces k≥3, and the quadratic
at b is at most n−1−b²<0.

In every case c′<b<c. Reordering and iterating strictly
decreases the sum until at most one entry exceeds one.
The terminal last entry t then divides n because
t²+n=kt. For n=3 this gives k=4. For n=4 it gives
k=4 or 5. Thus k≥4 in both ranks.

## Contradiction with generation

Return to the original tuple, all of whose entries
exceed one. Its largest entry satisfies

    c=kqb−c′ > (kq−1)b ≥ d₁ b.

The last inequality uses q≥d₁ and k≥4. On the other
hand, a basis element of dimension d₁ and its dual
generate the whole ring by simplicity. In their
multiplication graph, some edge must leave the set
of basis elements of dimension at most b. The
dimension of the entire product along that edge is
at most d₁b, so its constituent of dimension c is
at most d₁b. This contradiction proves the claim.

The argument leaves tuples with shared prime factors
between nonunit dimensions. In particular it leaves
the rank-five dimension-60 table, in which dimension
three occurs twice.
