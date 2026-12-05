#!/usr/bin/env python3
"""Propose one packed Bernoulli certificate for a group of primes."""

import argparse
from math import gcd, prod
from pathlib import Path
import re

from flint import fmpz_mod_poly_ctx

from generate_bernoulli_certificate import lean_natural, pack
from generate_prime_range import prime_factors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('degree', type=int)
    parser.add_argument('output', type=Path, help='Lean module path under the output directory')
    parser.add_argument('primes', type=int, nargs='+')
    options = parser.parse_args()
    degree, output, primes = options.degree, options.output, options.primes
    if degree < 0 or len(primes) < 2 or len(set(primes)) != len(primes):
        parser.error('require a nonnegative degree and at least two distinct primes')
    if any(p <= degree + 1 or prime_factors(p) != [p] for p in primes):
        parser.error('each prime must exceed degree + 1')
    if output.suffix != '.lean' or not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', output.stem):
        parser.error('output must be a Lean module with a simple identifier as its stem')

    modulus = prod(primes)
    base = 1 << ((degree + 1) * (modulus - 1)**2).bit_length()
    invfactorials = []
    factorial = 1
    for k in range(1, degree + 2):
        factorial = factorial * k % modulus
        invfactorials.append(pow(factorial, -1, modulus))
    inverse = fmpz_mod_poly_ctx(modulus)(invfactorials).inverse_series_trunc(degree + 1)
    if gcd(int(inverse[degree]), modulus) != 1:
        parser.error('the Bernoulli coefficient is zero modulo at least one requested prime')

    f = lean_natural(pack([int(inverse[i]) for i in range(degree + 1)], base), 4096)
    g = lean_natural(pack(invfactorials, base), 4096)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(f'''import BatchBernoulliCertificate

namespace OMA.A284760.{output.stem}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def M : ℕ := {modulus}
def base : ℕ := {base}
def f : ℕ := {f}
def g : ℕ := {g}
instance : NeZero M := ⟨by decide⟩

private theorem baseBound : {degree + 1} * (M - 1) ^ 2 < base := by decide
private theorem fLength : f < base ^ {degree + 1} := by decide +kernel
private theorem gLength : g < base ^ {degree + 1} := by decide +kernel
private theorem fDigits : packedDigitsBounded M base {degree + 1} f = true := by decide +kernel
private theorem gDigits : packedDigitsBounded M base {degree + 1} g = true := by decide +kernel
private theorem gFirst : g % base % M = 1 := by decide +kernel
private theorem steps : packedFactorialSteps M base {degree} 2 g = true := by decide +kernel
private theorem first : f * g % base % M = 1 := by decide +kernel
private theorem zeros : zeroDigitRows M base {degree} 1 (f * g / base) = List.range' 1 {degree} := by
  decide +kernel
private theorem topCoprime : (f / base ^ {degree} % base).Coprime M := by decide +kernel

theorem excluded (q : ℕ) [Fact q.Prime] (hq : q ∣ M) (hlarge : {degree + 1} < q) :
    ¬ (q : ℤ) ∣ (bernoulli {degree}).num :=
  bernoulli_num_not_dvd_of_batch_packed_inputs M q {degree} base f g hq hlarge
    (by decide) baseBound fLength gLength fDigits gDigits gFirst steps first zeros topCoprime

#print axioms excluded

end OMA.A284760.{output.stem}
''', encoding='utf-8')
    print(output)


if __name__ == '__main__':
    main()
