# A248044 finite prime-counting obligation

The [merged R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/140657) asks in H1 for a positive witness (m\) for each index (1\le n\le500\) such that (m+n\) divides (\pi(m)^2+\pi(n)^2\). The [OEIS entry](https://oeis.org/A248044) links the witness table.

An independent Eratosthenes sieve verified every published witness in the finite range. The largest is (m=419500\) at (n=166\). Direct prime counting separately for each argument would inspect about 3.46 million integers. A proof should share the count across all queries, for example by verifying cumulative counts once in segments. Checker feasibility for that shared certificate has yet to be established.
