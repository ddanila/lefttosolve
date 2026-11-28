# A047876, A047877 and A047881 — local audit

Investigated 2026-11-28. Recommendation: skip this family as new open-problem
submissions. There is substantial, directly applicable prior work: Yu-Sheng
Chang's dated generating-function derivation for the underlying array in
[A049604](https://oeis.org/A049604), June 10, 2020. The first two targets are
exact specializations; the third follows by reweighting those same regions.
These are our deductions from that source, not a platform eligibility verdict.
No exact-ID Lean proof or matching platform PR was found.

| Problem | Target | Prior-work assessment |
| --- | --- | --- |
| A047876 | Antidiagonal sums; recurrence and rational GF | Substituting v=1 in Chang's F(z,v) gives the conjectured GF exactly. Its numerator degree is 14, giving the claimed recurrence for n>14. |
| A047877 | Half the antidiagonal sums; same recurrence | Exactly half of A047876; no independent mathematical conjecture remains after that specialization. |
| A047881 | Square sums; recurrence for n>11 | The same region formulas yield the square-boundary GF and then the required recurrence. This deduction is written below; the target recurrence was not located as an explicit proved theorem. |

## Semantics and source limitations

The board has a corner: paths stay in the nonnegative quadrant. It is not
the full integer plane. In particular T(1,1)=4, rather than 2. Defining T by
the unrestricted-plane distance would change the small terms and generating
functions. A047877 also needs an exact halving argument, not an unchecked
natural-number division. Symmetry pairs off-diagonal terms; diagonal
distances are even because every knight move changes checkerboard color.

Chang provides four regions and their summations, rather than a Lean proof
or a fully expanded shortest-path argument. This audit verifies the exact
algebra and independently checks distances on a finite square; it does not
certify that every unstated geometric step in the source is proved. Thus the
evidence is more precisely “published derivation implies these claims” than
“we found three independently checked proofs.”

There is a typo in the source's prose correction list: it mentions (3,4)
and (4,3), while its correction polynomial at total degree 5 corresponds to
(2,3) and (3,2). The polynomial and displayed regions agree with the BFS
check; following those prose coordinates literally would not.

## Square-sum deduction (our algebra)

Use x to mark max(h,k), so B(x)=sum T(h,k)*x^max(h,k) is the square-boundary
series (A047879). The square-sum series is B(x)/(1-x).

The source's right region has coordinates
(h,k)=(j,2j+4i+r), value 2i+j+r, for i,j>=0 and r=0,1,2,3.
Its max-weighted series is

    Rmax(x) = sum(r=0..3) x^r * [
      2*x^4 / ((1-x^4)^2*(1-x^2))
      + x^2 / ((1-x^4)*(1-x^2)^2)
      + r / ((1-x^4)*(1-x^2)) ].

The left region contributes the same amount. For the middle region,
(h,k)=(3+i+q,3+2i+r-q), value i+2+r,
where i>=0, r=0,1,2 and 0<=q<=i+r. Put m=i+r and use

    G(y,x) = sum(a,b>=0) y^(a+b)*x^max(a,b)
           = (1+x*y)/((1-x*y)*(1-x*y^2)),
    H(x) = [(y*d/dy + 2) G(y,x)] at y=x.

Removing m<r from the three sums gives middle contribution
(x+x^2+x^3)*H(x)-2x-2x^2-6x^3.
The correction polynomial contributes 8x+4x^2+6x^3. Consequently

    B(x) = 2*Rmax(x)+(x+x^2+x^3)*H(x)+6x+2x^2.

This simplifies exactly to Colin Barker's May 4, 2014 empirical GF in
[A047879](https://oeis.org/A047879). That older formula alone is not proof
evidence: it is explicitly labeled empirical. Here the derivation uses
the later array decomposition.

For D(x)=1-x-x^2+2x^5-x^8-x^9+x^10, exact rational simplification gives

    D(x)*B(x)/(1-x) =
      10x+10x^2+8x^3+4x^4+8x^6+10x^7+8x^8+2x^9-6x^10-2x^11.

Coefficients above degree 11 vanish, giving precisely the A047881 recurrence.
All negative terms must be interpreted in a ring, or moved to the other
side of a natural-number equality; truncated subtraction is unsuitable.

## Checks and platform status

`check.py` performs an independent breadth-first search from (0,0), allowing
only nonnegative coordinates and imposing no artificial upper boundary.
It checks all 40,401 distances in [0,200]^2 against the published region
summations. It then checks the archived terms, halving, and all three claims
through index 200, plus the exact rational-function identities above.
Finite agreement is distinguished from a proof for arbitrary coordinates.

Reproduce in an isolated environment:

```sh
python3 -m venv .oma/knight-audit-venv
.oma/knight-audit-venv/bin/pip install sympy==1.14.0
.oma/knight-audit-venv/bin/python problems/knight-sums-audit/check.py
```

All three platform records were unformalized, with zero live agents and
no solution. Combined and individual searches of current upstream PRs
returned no matches. This is a dated observation, not a reservation.
OEIS excerpts and platform snapshots are under `sources/`; results are
under `reviews/`. No lease, external report, proof, push or submission was made.
