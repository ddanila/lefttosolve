# A035486 and periodic side patterns

In Kimberling's expulsion array, fix a positive integer and let (x_i)
be its one-based column in row (i), while it remains in the array.
The number is expelled exactly when (x_i=i). The open leaf asks
whether every integer above 18 is eventually expelled.

**Any surviving integer has a side pattern that is never eventually
periodic.** Here its side in row (i) is left if (x_i<i) and right
if (x_i>i).

While (x_ige 2i), the position falls by one at each step. A survivor
therefore eventually enters (1le x_i<2i). This region is forward
invariant, since the two formulas for the next column inside it are

[
x_{i+1}=
egin{cases}
-2x_i+2i & x_i<i,\
2x_i-2i-1 & i<x_i<2i.
end{cases}
]

Suppose the side pattern has least eventual period (d).
Compose one full period starting at a fixed phase. This gives
(x_{i+d}=A x_i+B i+C), with integers (A,B,C) and
(A=pm2^d). There is a unique affine solution (a i+b) of this
recurrence, with
[
a=rac{B}{1-A},qquad (1-A)b=C-ad.
]
At consecutive visits to this phase, the deviation from that solution
multiplies by (A). Since both the column and the affine solution
grow at most linearly, the deviation must be zero. Thus
((1-A)x_i=B i+C-ad) at this phase. In particular (ad) is an
integer. The reduced denominator (q) of (a) divides (d) and is
odd because it divides (1-A).

The slopes at successive phases lie in ([0,2]). A left phase has
slope at most 1 and a right phase has slope at least 1, so the slope
map is (amapsto 2|a-1|). When (q>1), this map preserves the
reduced denominator (q) because (q) is odd. After one application
the numerator over (q) is even. By periodicity every phase has an
even numerator in ({2,4,ldots,2q-2}). The slope determines the
side because none of these slopes is 1. Its cycle thus has at most
(q-1) phases, and the least side period (d) is at most (q-1).
This contradicts (qmid d).

For (q=1), the only periodic orbit of the slope map on
({0,1,2}) is the fixed slope 2. That would make every sufficiently
late phase right. The affine solution of the right-side recurrence
is (x_i=2i+3), outside the invariant region. This finishes the
exclusion of periodic side patterns.

The result leaves aperiodic surviving trajectories open.
