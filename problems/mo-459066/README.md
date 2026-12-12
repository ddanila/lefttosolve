# MO 459066

The question asks for a normal extension of a number field (K) of degree (n>1) whose tensor product with (K_v) is a field at every prescribed finite place. Ramification at those places is allowed. [Problem statement](https://mathoverflow.net/questions/459066)

## Checked Lean construction

[EisensteinUniformizer.lean](EisensteinUniformizer.lean) proves that (X^n-a) is irreducible over a discretely valued field if (a) has valuation one and (n>0). [KummerConstruction.lean](KummerConstruction.lean) uses the Chinese remainder theorem on squares of prime ideals to choose one such parameter at all the prescribed places and at an auxiliary place. If (K) contains a primitive (n)-th root of unity, adjoining one root gives a normal extension of degree (n). The same irreducibility argument at every completion proves the required tensor-product statement.

[CompletionTensor.lean](CompletionTensor.lean) checks that a compatible completion of full local degree realizes the required tensor product as a field. It uses density of the image of the number field and closedness of finite-dimensional subspaces. [WangCharacter.lean](WangCharacter.lean) checks the finite group calculation for the two dyadic coordinates once the surjective coordinate map is available.

## Character argument for the general case

Enlarge the finite set of places by an auxiliary finite place if it is empty. Choose a continuous character of exact order (n) on each (K_v^\times). Outside the Wang special case, Grunwald–Wang extends these characters to an idèle class character of exponent (n). A local restriction of order (n) forces the global character to have order (n). The associated cyclic extension then has local degree (n) at each prescribed place. [Song Wang, Proposition 2.1 and Theorem 2.2](https://arxiv.org/pdf/1401.0389#page=7)

In the special case, write (n=2^t m) with (m) odd. The obstruction is evaluation on (a_0=b^{n/2}) for some (b\in K^\times), and the exceptional set (S_0) consists of dyadic places. If (v) is outside (S_0), apply Proposition 2.1 to (S_0) itself. It gives (a_0\in K_v^{\times n}), so every local character of exponent (n) kills (a_0). At these places the unramified character of order (n) works. [Song Wang, Proposition 2.1](https://arxiv.org/pdf/1401.0389#page=6)

At each place (v\in S_0), the multiplicative group of (K_v) has a free valuation factor (mathbb Z) and a free principal-unit factor (mathbb Z_2^{[K_v:mathbb Q_2]}), alongside finite torsion. Project (b) to one coordinate from each free factor and reduce those coordinates modulo two. Choose a nonzero linear functional on (mathbb F_2^2) vanishing on that vector. Use the same two coefficients, lifted to zero or one, to map the free factors to (mathbb Z/2^tmathbb Z), killing torsion and the unused coordinates. The map is surjective because one coefficient is one. Its value on (b) is even, so its value on (a_0=b^{n/2}) is zero. Combine this with the unramified map to (mathbb Z/mmathbb Z). The combined character has order (n) and kills (a_0). [Structure of the multiplicative group of a local field](https://openmaths.org/courses/NT-LOC-11.html)

All chosen characters therefore kill (a_0). The special-case product condition of Grunwald–Wang holds, so the same global construction gives a cyclic extension of degree (n) and local degree (n) at each prescribed place. For each such (v), the tensor product decomposes into the product of the completions above (v). The local degree already equals the global degree, so that product has one factor and is a field. This character argument remains to be formalized in Lean. [Song Wang, Theorems 2.2–2.3](https://arxiv.org/pdf/1401.0389#page=7)
