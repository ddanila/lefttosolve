"""Generate separately checked rational factor bounds for the Lean submission."""
from fractions import Fraction
from math import isqrt, prod
import re
import sys
from pathlib import Path

from check_enclosure import CUTOFF, ETA_TERMS, SCALE, eta_weights

TABLE_SCALE = 10**120


def rounded(value, upper):
    return Fraction(value * SCALE // 1 + upper, SCALE)


def factor_bounds(s, n, weights, primes):
    if n == 0:
        return Fraction(1), Fraction(1)
    scaled_sum = sum(w * SCALE // k**s for k, w in enumerate(weights, 1))
    divisor = SCALE * (1 << ETA_TERMS) * (1 - Fraction(2, 2**s))
    correction = prod(1 - Fraction(1, p**s) for p in primes)
    low = scaled_sum / divisor * correction
    high = (scaled_sum + ETA_TERMS + SCALE) / divisor * correction
    assert low > 0
    if n < 0:
        low, high = 1 / high, 1 / low
    a, b = rounded(low, False), rounded(high, True)
    low = high = Fraction(1)
    for _ in range(abs(n)):
        low = rounded(low * a, False)
        high = rounded(high * b, True)
    return low, high


def main():
    source = Path(sys.argv[1]).read_text()
    exponents = [int(x) for x in re.search(r'exponents : List ℤ := \[([^\]]+)\]', source)[1].split(',')]
    primes = [p for p in range(2, CUTOFF)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    weights = eta_weights()
    table = [(TABLE_SCALE, TABLE_SCALE)] * 2
    for s, n in enumerate(exponents[2:], 2):
        low, high = factor_bounds(s, n, weights, primes)
        table.append((low * TABLE_SCALE // 1, -(-high * TABLE_SCALE // 1)))
    print('namespace A335319\n')
    print('def factorTable : List (ℕ × ℕ) := [')
    print(',\n'.join(f'  ({lo}, {hi})' for lo, hi in table))
    print(']\n')
    print('''def tableLower (s : ℕ) : ℚ := ((factorTable[s]?.getD (0, 0)).1 : ℚ) / 10^120

def tableUpper (s : ℕ) : ℚ := ((factorTable[s]?.getD (0, 0)).2 : ℚ) / 10^120

def FactorCheck (s : ℕ) : Prop :=
  (exponentAt s ≠ 0 → 0 < smallZetaLower s) ∧
  tableLower s ≤ targetFactorLower s ∧ targetFactorUpper s ≤ tableUpper s

instance (s : ℕ) : Decidable (FactorCheck s) := by
  unfold FactorCheck
  infer_instance
''')
    for s in range(2, 81):
        print(f'''set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem factorCheck{s} : FactorCheck {s} := by decide +kernel
''')
    print('''theorem factorCheck_all {s : ℕ} (hs : s ∈ Finset.Icc 2 80) : FactorCheck s := by
  obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hs
  interval_cases s''')
    for s in range(2, 81):
        print(f'  · exact factorCheck{s}')
    print('\nend A335319')


if __name__ == '__main__':
    main()
