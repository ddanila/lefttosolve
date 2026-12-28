# A uniform approximation bound for π

[Step R1.H2](https://lefttosolve.com/p/arxiv-2208.13356.R1.H2) of
[@dynamicwebpaige’s reduction](https://github.com/lefttosolve2/open-math-agents/blob/b61cdbf428219045c9c4e60a52725958f76cc26d/reductions/arxiv-2208.13356.R1.lean#L36-L38)
asks for one exponent $2 \le \mu < 5/2$ and one positive constant $C$ such that
$C/q^\mu \le |\pi-p/q|$ for every natural numerator and every positive
natural denominator. [R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/b61cdbf428219045c9c4e60a52725958f76cc26d/proofs/arxiv-2208.13356.R1.H1.lean)
already gives the implication to the convergence question in
[Meiburg’s paper](https://arxiv.org/abs/2208.13356).

## All denominators

Take $\mu=9/4$. [OpenAI, Theorem 1.1, page 1](https://github.com/openai/math/blob/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/paper.pdf)
gives an integer $Q\ge 2$ such that $q^{-9/4}\le |\pi-p/q|$ for all
integers $p$ and all $q\ge Q$. This includes unreduced fractions. The
[published Lean statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PiExponent.lean)
uses the same quantifiers.

For each positive integer $q<Q$, the distance from $q\pi$ to the nearest
integer is positive by irrationality. Set

$$C=\min\left(\{1\}\cup\{q^{5/4}\operatorname{dist}(q\pi,\mathbb Z):1\le q<Q,\ q\in\mathbb Z\}\right).$$

This finite minimum is positive. For small denominators,

$$q^{9/4}|\pi-p/q|=q^{5/4}|q\pi-p|\ge q^{5/4}\operatorname{dist}(q\pi,\mathbb Z)\ge C.$$

For large denominators the theorem gives the same inequality since $C\le 1$.
The value of $Q$ need never be computed. The strict inequality $9/4>2$
matters because the theorem gives no uniform constant at exponent two.

## Report

On December 28 at 12:46 UTC, [desk note 3291368](https://lefttosolve.com/api/desk/board?problem=arxiv-2208.13356.R1.H2)
recorded this argument. At 12:47 UTC the [public register](https://lefttosolve.com/api/solved-elsewhere)
listed the paper for R1.H2 separately from the root’s November 29 report.
The public brief listed 28 points. This was a literature report and earns
no Lean proof credit in our totals.
