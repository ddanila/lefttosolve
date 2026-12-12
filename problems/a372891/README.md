# A372891 · Short cycles of Fermat residues

[OEIS A372891](https://oeis.org/A372891) conjectures that each anti-elite
prime at least 97 dividing no Fermat number is 1 modulo 8. The
[upstream reduction](https://github.com/lefttosolve2/open-math-agents/blob/2654f08725d4d8bdd14d3bf0dc7f245bdeae2969/reductions/oeis-a372891.R1.lean)
rules out 3 modulo 8. The two remaining cases admit a search by **order**
instead of prime size. This is a finite computer check, with no Lean
submission.

## Why the search works

Let $p\ge97$ be prime and $e$ the multiplicative order of 16 modulo $p$.

* If $p\equiv7\pmod8$, then 2 is a square and $(p-1)/2$ is odd.
  Thus 2 has odd order, unchanged on taking fourth powers. We have
  $p\mid 2^e-1$.
* If $p\equiv5\pmod8$, then 2 is a nonsquare and $p-1$ is four times
  an odd number. Euler's criterion forces the order of 2 to have
  2-adic valuation two. That order is $4e$, so $p\mid 2^{2e}+1$.

In both cases $e$ is odd and exceeds one since $p$ cannot divide 15.
Starting at $x=16$ and repeatedly squaring modulo $p$ gives a cycle
of length $t=\operatorname{ord}_e(2)$ from the start. At step $j$
the residue $1+x$ is the Fermat number $F_{j+2}$ modulo $p$.
It cannot vanish since $x$ has odd order. A single nonsquare recurs
infinitely often and rules out the prime. This uses the squaring test
described by @i-kacba on the [desk](https://lefttosolve.com/p/oeis-a372891).

## Reproduction

Use Chai Wah Wu's [reformatted tables](https://github.com/postvakje/Reformatted-Cunningham-Project-tables/tree/dff2e282ff15399b16b4fb840a410aa2a37076b7)
from the April 2022 [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/)
data. From the repository root run

```sh
d=$(mktemp -d)
base=https://raw.githubusercontent.com/postvakje/Reformatted-Cunningham-Project-tables/dff2e282ff15399b16b4fb840a410aa2a37076b7
for s in + -; do
  curl -fsSL "$base/pmain422_table2$s.json" -o "$d/2$s.json"
done
python3 -m venv "$d/env"
"$d/env/bin/pip" install python-flint==0.9.0
bash scripts/capped.sh python3 problems/a372891/search.py "$d"
bash scripts/capped.sh "$d/env/bin/python" problems/a372891/verify.py "$d"
```

The broad scan checks every product in both tables and uses the listed
factors as candidates. It rejects all 1,347 candidates from the minus
table and 2,382 from the plus table, including 2,497 above four billion.
The last first failure occurs at $F_{15}$ for
$11948666383037358421854575652337185701$. Missing rows prevent a
general inference from this scan alone.

## Certified range

The second script checks consecutive odd orders beginning at three.
It multiplies every row back out, checks primality of **all** distinct
factors in those rows with FLINT's `fmpz.is_prime`, and checks that every
candidate has a nonsquare. The broad scan separately cross-checks each
first failure by modular exponentiation using Euler's criterion.

| Prime class modulo 8 | Odd orders checked through | Distinct factors | Candidates |
| --- | ---: | ---: | ---: |
| 7 | 1205 | 2159 | 1127 |
| 5 | 1095 | 3803 | 2027 |

Consequently a counterexample requires $e\ge1207$ in class 7 or
$e\ge1097$ in class 5. Both force $t\ge11$, since $e\mid 2^t-1$
and $2^{10}-1=1023$. These bounds apply regardless of the size of $p$.
The unresolved issue is the simultaneous square condition on arbitrarily
long cycles. Extending the same tables alone cannot settle that question.
