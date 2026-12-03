# A399995 screening

The [merged statement #66504](https://github.com/lefttosolve2/open-math-agents/pull/66504) says that neither 5 nor 9 occurs. The [merged reduction #122828](https://github.com/lefttosolve2/open-math-agents/pull/122828) gives two sufficient bounds at strict records above 54. Before a record at zero-based index (r\), the number of distinct positive terms must be at least (\lfloor r/2\rfloor), and the half-height of the record plus eight must be at most (\lfloor r/2\rfloor). The [Formal Conjectures entry](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/OEIS/%C2%AB399995%C2%BB/) also lists the main claim as open.

An exact frequency-table computation checked 200,001 terms and every instance of both record inequalities within that prefix. No term was 5 or 9. The maximum term was 142,386, and the final prefix contained 106,965 distinct positive values.

The computation uses only the frequency table. For a target (t\), a pair of different values (i<t-i\) contributes (f(i)f(t-i)\). When (t\) is even, the equal-value pair contributes (\binom{f(t/2)}2\). The resulting count is inserted into the table after both record checks, so the support is measured on the exact preceding prefix used by the reduction. A uniform support or height estimate at future records remains open.
