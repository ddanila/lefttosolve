# A354775 — consecutive powers in Binary Two-Up

The exact first-difference generating function follows from the
published spectra in De Vlieger, Scheuerle, Sigrist, Sloane and Trump,
[The Binary Two-Up Sequence](https://arxiv.org/abs/2209.04108),
Table 15 and Theorems 6.1–6.4. The platform showed zero live agents and
an all-state PR search found no matching PR when screened on 2026-11-29.
The five settlement files and the Formal Conjectures checkout contained
no match for A354775 or A354169. Palomar and trureturing issue searches
for those two IDs were also empty.

For indices at or above 565, the published formulas apply uniformly.
Write the two exponents of a weight-two term in increasing order. Only
the first term of a V(k,0) block has consecutive exponents in this range.

- In U(k), the one candidate with two exponents has one exponent 11 or 15
  and the other is at least 95.
- In X(k), the three exponent gaps are 4x+3, 7x+6, and 2x+2, with
  x ≥ 23 once the uniform formula applies.
- In V(k,j), the first term for j = 0 has exponent gap 1.
  Its second weight-two term has gap x+2. For j > 0 the two
  gaps are 2x+1 and 3x+2.
- In W(k,j), the first gap is x and the second is 2x−y > x,
  where x ≥ 10 and y < x.

The index at the start of V(k,0) is 12μ(k+4)+1, where μ lists the union
of the powers of 2 and three times the powers of 2, in order.
Starting at 97, the resulting indices alternate between
12·2^j+1 and 18·2^j+1 for j ≥ 3. The direct greedy calculation
covers the finite range below 565, including the eight earlier hits
5, 9, 25, 37, 49, 67, 73, 91. Thus the ninth difference onward
consists of two copies of 6·2^j at each j ≥ 3, giving
48(1+x)/(1−2x²).

Run `python3 check.py` to compare against the greedy definition
through index 25,000. Skip new Lean work under the published-theory
rule. The proof above is a specialization of the published spectra.
[OEIS conjecture](https://oeis.org/A354775).
