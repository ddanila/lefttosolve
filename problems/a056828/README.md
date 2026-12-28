# A056828 and the finite rotation test

[@Cameron-Lyons’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/d477edf20517bfef4c9d45dabbaa07a3d5370890/reductions/oeis-a056828.R1.H1.R1.lean#L1434-L1458) leaves four finite statements. The [first proof](https://github.com/lefttosolve2/open-math-agents/blob/d477edf20517bfef4c9d45dabbaa07a3d5370890/proofs/oeis-a056828.R1.H1.R1.H1.lean#L12-L29) already discards every direction at the move prime. This detail matters when working on H2.

## A legal successor that loses the incoming line

[Incoming.lean](Incoming.lean) checks a counterexample to the [informal inference](https://github.com/lefttosolve2/open-math-agents/blob/d477edf20517bfef4c9d45dabbaa07a3d5370890/reductions/oeis-a056828.R1.H1.R1.lean#L1665-L1673) that every allowed successor has the incoming line. **H2 remains open.** A single move on a two-element set says nothing about the existence of other exits or the other form.

Let $D=\operatorname{diag}(1,1,5)$, $m=1671$, $p=11$, $L=14875492302093720$, and $H=L/11$. Take
$$
 v=(15,1,17),\quad
 M=\begin{pmatrix}-4&-5&20\\10&-4&5\\1&4&6\end{pmatrix},\quad
 a=Mv/11=(25,21,11),\quad u=a+(H,0,0).
$$
The appendix program produces this matrix in mode 51 for the move from label $(0,1,2)$ to $(0,1,1)$ along $(1,4,10)$. We have $M^T D M=121D$. The set $S=\{v,u\}$ meets H2’s bad residue conditions. In particular $H\equiv 5\pmod {11}$, so $q(u)-q(a)=H(50+H)$ is divisible by $L$. Both triples are primitive, and the final coordinates are 17 and 11.

The first row of the matrix determines every row modulo 11. Its columns span $b=(1,3,8)$ modulo 11. The exact image satisfies $b^TDa\equiv0$, while $b^TDu\equiv5\pmod{11}$. Nevertheless $11u\equiv Mv\pmod L$, exactly the successor condition. Thus filtering successors by the incoming line needs an extra argument.

If the modulus is divisible by $p^2$, cancellation recovers equality of the exact and admissible images modulo $p$. The lemma `square_repairs` checks this implication. Changing the modulus would change the formal statement.

## Reproduction

Lean 4.33.1 with the project’s mathlib environment checked all four lemmas in 4.20 seconds under the 7 GiB cap. The only dependencies shown by `#print axioms` were the standard axioms of Lean. In a checkout with the same environment, run `scripts/capped.sh timeout 1800 lake env lean problems/a056828/Incoming.lean` with that environment on the search path.

The unchanged Rust appendix (SHA-256 `824460b2ae2e8ec0e22f11f7e4b74107a2dcbd39b3dc8530b71a682e1c1f26d1`) also ran to completion under Rust 1.93.1 with optimization and overflow checking. All final statistics matched, in 215.87 seconds with 109,436 KiB peak RSS. Reproducing its statistics does not validate the inference above.
