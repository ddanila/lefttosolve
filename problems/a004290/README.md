# A004290 repunit-divisor families

For each integer \(2\le d\le1000\) coprime to ten, the restricted subset-sum condition in R2.H2 holds for every positive \(m\) with \(d\mid10^m-1\), every core \(c=(10^m-1)/d\), and every allowed shift \(0\le e\le3\). The construction works even when a short repunit is available. The general leaf allows cores outside these families. [Source conjecture](https://oeis.org/A004290) · [Pinned reduction](https://github.com/lefttosolve2/open-math-agents/blob/a4e0dbf7e55f94fb328a79f9f6263d1c1ff13182/reductions/OeisA4290.conjecture.R2.lean)

## Exact block length

Evaluate a nonempty binary-decimal word of length at most \(9m\) modulo \(10^m-1\) by grouping its positions by their residue modulo \(m\). Each column contributes a count between zero and nine. Read those counts as an \(m\)-digit decimal word, padding with leading zeros. Its value is positive and at most \(10^m-1\). The original binary-decimal word is divisible by \(c\) exactly when this value is one of \(jc\) for \(1\le j\le d\).

Conversely, for each \(jc\), place the required ones at the lowest available positions in each column. If the largest decimal digit of \(jc\) is \(D\) and its first occurrence has zero-based offset \(i\) from the most significant end, the constructed word has length \(Dm-i\). In fact a column with offset \(u\) and positive count \(b\) requires length at least \(bm-u\). Maximizing over columns prioritizes the largest digit, then its first occurrence. The minimum over \(j\) is therefore the exact shortest length. A witness of length at most \(9m\) always exists by taking \(j=d\).

Let \(t\) be the multiplicative order of 10 modulo \(d\). Every admissible \(m\) is a positive multiple of \(t\), and the digits of \(j(10^m-1)/d\) repeat the length-\(t\) block for \(j(10^t-1)/d\). Consequently \(D\) and \(i\) for the chosen \(j\) are independent of \(m\).

## Uniform budget

Let \(h\) be the least nonnegative integer with \(d\le2^e10^h\). The inequality \(2^e c<10^k-1\) implies \(k\ge m-h+1\), since \(2^e c\ge10^{m-h}-10^{-h}\). The shortest witness fits strictly below the guaranteed budget if
\[
Dm-i < 9(m-h+1)-e .
\]
The right side minus the left is nondecreasing in \(m\). Therefore a strict check at the first period proves the inequality at every period.

The accompanying script checks 1,596 denominator and shift families. It finds five equalities at the first period, all for \(e=0\). For \(d=11,101,111\), the core at that period equals the lower benchmark \(10^{m-h+1}-1\), forcing \(k\) one higher. The strict comparison then follows, and for later periods the inequality becomes strict even at the lower budget. For \(d=103,139\), a witness can use exactly \(9m-18\) positions. At that width the full set would give at least eight ones per column, while the prescribed repeated block has a zero. The constructed set of positions is therefore a proper subset, as required.

Run the exact finite checks from the repository root.

```sh
scripts/capped.sh python3 problems/a004290/check_repunit_divisors.py
```

An independent shortest-word search on the remainder graph checked all positive coprime cores and shifts \(0\le e\le3\) satisfying \(2^e c<10^k-1\) for \(1\le k\le5\). It found no failure among the 83,328 core and shift cases across these five bounds. The greatest shifted length at \(k=5\) was 43, attained for \(c=76,923=(10^6-1)/13\).
