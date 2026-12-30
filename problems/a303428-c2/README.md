# Two generalized octagonal numbers and two powers of three

[Corrected A303428](https://lefttosolve.com/p/oeis-a303428-c2) asks whether every integer larger than one has a representation
$$
 n=P(x)+P(y)+3^u+3^v,\qquad P(x)=x(3x-2),
$$
with signed integer arguments and nonnegative exponents. The [OEIS entry](https://oeis.org/A303428/internal) records a check through 300 million. This work concerns the corrected first conjecture only.

**The search found a representation for all 34,359,738,367 integers from 2 through $2^{35}$ inclusive.** The universal statement remains open. This computation is external. [The Lean file](Shifts.lean) proves the example below, its minimal shift and the obstruction to every finite cutoff.

## A sharp example within this interval

Order the distinct shifts $s=3^u+3^v$ by increasing numerical value. The latest first successful shift in this search has rank 161. Only one integer first uses that shift, namely
$$
 23{,}493{,}825{,}040 = P(-39075)+P(79129)+3^7+3^{17}.
$$
In particular a cutoff of 16 on both exponents fails at this integer. A cutoff of 17 works throughout the searched interval since even the smallest shift using exponent 18 exceeds the recorded maximum of 129,142,350.

* `record_witness` verifies the equality. `record_minimal` proves that every successful shift at this integer is at least 129,142,350. Lean checks the possibilities with $0\le u\le v\le17$ in the kernel. A necessary condition for a shift is that $3(n-s)+2$ be a sum of two squares. For each of the 160 smaller shifts, either the odd part is 3 modulo 4 or a prime 3 modulo 4 divides the residual exactly once.
* [Trial division](record.py) independently finds 13 successful shifts among 253 candidates at that integer. The [scan log](results.txt) counts integers by their first successful shift. The maximum in each row is the largest integer of that rank.

## Why extending a fixed list eventually fails

`finite_shifts` proves that for any finite set of nonnegative shifts there is an entire arithmetic progression that they miss. For each shift $s$, choose a different prime $p\equiv7\pmod{12}$ and impose
$$
 n\equiv s+2\lfloor p/3\rfloor\pmod{p^2}.
$$
Then $3n+2-3s\equiv2p\pmod{p^2}$. A representation would give a sum of two squares with a prime 3 modulo 4 to odd order. The Chinese remainder theorem combines all these constraints. Lean uses Mathlib's Dirichlet theorem to choose the next prime coprime to the modulus so far. The consequence `unbounded_exponents` gives arbitrarily large exceptions for each fixed exponent bound. It allows solutions with larger exponents.

## Two independent computations

Both programs build a table for $0\le j\le2^{35}$. The identity
$$
  3(P(x)+P(y))+2=(3x-1)^2+(3y-1)^2
$$
works in both directions. Each square in a representation of $3j+2$ is 1 modulo 3. Choose each sign to give a root congruent to 2 modulo 3 and recover the signed octagonal argument.

1. [check.cpp](check.cpp) enumerates 214,040 signed arguments through the bound. Disjoint output blocks avoid concurrent updates to the same word. The 17,990,792,701 unordered pairs within the sum bound give 7,085,029,127 distinct sums. Shift their bit set in increasing order and mark the first hit of each integer.
2. [sieve.cpp](sieve.cpp) builds the complement from the sum of two squares theorem. It rejects residuals with odd part 3 modulo 4. For every prime $p\equiv3\pmod4$ up to the square root of the largest residual, it strikes multiples of $p^{2k+1}$ except those divisible by $p^{2k+2}$. The prime 3 never divides $3j+2$. At most one larger prime can divide a given residual, and its obstruction would already be detected by the odd part once all smaller primes have even valuation. Each shift removes hits from a mask of integers still lacking witnesses.

The two methods agree on the number of octagonal sums, all 121 nonempty ranks with their counts and maxima, and the absence of exceptions. [Boundary tests](test.py) compare both against direct enumeration for 22 smaller limits including word boundaries. On December 30, 2026 the full runs took 16.30 and 24.03 seconds. Peak RSS was 4,199,920 and 4,198,840 KiB respectively, using four threads under the 7 GiB cap. Lean 4.33.1 took 4.29 seconds with 6,265,504 KiB peak and printed only standard axioms.

## Reproduction

Run from the repository root in an environment with the upstream Lean version and Mathlib on `LEAN_PATH`.

```sh
p=problems/a303428-c2
tmp=$(mktemp -d)
scripts/capped.sh timeout 1800 lean "$p/Shifts.lean"
scripts/capped.sh timeout 1800 python3 "$p/record.py"
scripts/capped.sh timeout 1800 python3 "$p/test.py"
export OMP_NUM_THREADS=4
for f in check sieve
do
  g++ -O3 -march=native -Wall -Wextra -fopenmp -std=c++17 "$p/$f.cpp" -o "$tmp/$f"
  scripts/capped.sh timeout 1800 "$tmp/$f" 34359738368 > "$tmp/$f.txt"
done
diff "$p/results.txt" "$tmp/check.txt"
sed '1s/pairs [0-9]* distinct /norms /; $s/ first 0 last 0//' "$p/results.txt" | diff - "$tmp/sieve.txt"
```
