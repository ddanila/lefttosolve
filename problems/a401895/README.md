# A401895, the remaining sixes case

The parent claim says a decimal integer times its digit reversal can
be a repdigit only for the integers 1, 2, and 3. The merged reduction
leaves the even-length repdigit of sixes as H3. It restricts the two
factor endpoints to 7 and 8 and their common length to residues 0,
66, 165, and 264 modulo 297. The odd-length and fives cases have
merged proofs. The H3 brief showed zero live agents and the all-state
PR search returned no H3 PR at screening.

- [Source sequence](https://oeis.org/A401895)
- [Merged reduction and previous search through length 600](https://github.com/lefttosolve2/open-math-agents/pull/7177)
- [Public H3 statement](https://lefttosolve.com/p/oeis-a401895.R1.H3)

Run the exact finite search with:

```sh
python3 problems/a401895/check_sixes.py 1200
```

The search imposes the product equation modulo each power of ten
and bounds the product between the lower and upper estimates from
the leading digits. Once both ends cover the factor, it checks the
exact product, trying every possible middle digit for odd lengths.
The optimized transition solves the next low digit of one factor
from the other's digit using the inverse of 3 modulo 10. Its
frontier sizes agreed with direct enumeration of all digit pairs
through depth 11.

All 16 admissible factor lengths through 1,200 were checked without
a counterexample. The prefix frontier grew to 73,613 states at
depth 600. The prefix bounds alone give no uniform exclusion,
so H3 remains open.
