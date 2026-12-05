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
    parser.add_argument('--split', action='store_true',
                        help='emit separate data and replay modules in build order')
    parser.add_argument('--product-window', type=int, default=0,
                        help='maximum number of product digits to replay per module (requires --split)')
    options = parser.parse_args()
    degree, output, primes = options.degree, options.output, options.primes
    if options.product_window < 0 or (options.product_window and not options.split):
        parser.error('require a nonnegative product window and --split when using windows')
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

    f = pack([int(inverse[i]) for i in range(degree + 1)], base)
    g = pack(invfactorials, base)
    output.parent.mkdir(parents=True, exist_ok=True)
    name = output.stem

    def emit(suffix, imports, body):
        path = output.with_name(f'{name}{suffix}.lean')
        header = ''.join(f'import {module}\n' for module in imports)
        path.write_text(f"""{header}
namespace OMA.A284760.{name}

set_option maxHeartbeats 0
set_option maxRecDepth 100000

{body}
end OMA.A284760.{name}
""", encoding='utf-8')
        print(path)

    params = f"""def M : ℕ := {modulus}
def base : ℕ := {base}
instance : NeZero M := ⟨by decide⟩

theorem baseBound : {degree + 1} * (M - 1) ^ 2 < base := by decide
theorem basePositive : 0 < base := by decide
"""
    def data_def(label, value):
        return f'def {label} : ℕ := {lean_natural(value, 4096)}\n'

    def emit_data(label, value):
        suffix = f'{label.upper()}Data'
        part_bits = 4096 * 384
        if value.bit_length() <= part_bits:
            emit(suffix, [f'{name}Parameters'], data_def(label, value))
            return
        parts = []
        mask = (1 << part_bits) - 1
        while value:
            part = f'{label}Part{len(parts)}'
            emit(f'{suffix}Part{len(parts)}', [f'{name}Parameters'], data_def(part, value & mask))
            parts.append(part)
            value >>= part_bits
        joined = parts[-1]
        for part in reversed(parts[:-1]):
            joined = f'{part} + 2 ^ {part_bits} * ({joined})'
        imports = [f'{name}{suffix}Part{i}' for i in range(len(parts))]
        emit(suffix, imports, f'def {label} : ℕ := {joined}\n')

    f_check = f"""theorem fLength : f < base ^ {degree + 1} := by decide +kernel
theorem fDigits : packedDigitsBounded M base {degree + 1} f = true := by decide +kernel
theorem topCoprime : (f / base ^ {degree} % base).Coprime M := by decide +kernel
"""
    g_check = f"""theorem gLength : g < base ^ {degree + 1} := by decide +kernel
theorem gDigits : packedDigitsBounded M base {degree + 1} g = true := by decide +kernel
theorem gFirst : g % base % M = 1 := by decide +kernel
theorem steps : packedFactorialSteps M base {degree} 2 g = true := by decide +kernel
"""
    product_check = f"""theorem first : f * g % base % M = 1 := by decide +kernel
theorem zeros : zeroDigitRows M base {degree} 1 (f * g / base) = List.range' 1 {degree} := by
  decide +kernel
"""
    excluded = f"""theorem excluded (q : ℕ) [Fact q.Prime] (hq : q ∣ M) (hlarge : {degree + 1} < q) :
    ¬ (q : ℤ) ∣ (bernoulli {degree}).num :=
  bernoulli_num_not_dvd_of_batch_packed_inputs M q {degree} base f g hq hlarge
    basePositive baseBound fLength gLength fDigits gDigits gFirst steps first zeros topCoprime

#print axioms excluded
"""
    def emit_product_windows():
        emit('ProductData', [f'{name}FData', f'{name}GData'], """def productTail : ℕ := f * g / base
theorem first : f * g % base % M = 1 := by decide +kernel
""")
        blocks = [(start, min(options.product_window, degree - start))
                  for start in range(0, degree, options.product_window)]
        names = []
        for start, count in blocks:
            suffix = f'ProductWindow{start}'
            names.append(f'{name}{suffix}')
            emit(suffix, [f'{name}ProductData'], f"""theorem zeros{start} :
    zeroDigitRows M base {count} {start + 1} (productTail / base ^ {start}) =
      List.range' {start + 1} {count} := by
  rw [← zeroDigitRows_mod_pow]
  decide +kernel
""")
        if not blocks:
            emit('ProductCheck', [f'{name}ProductData'], """theorem zeros :
    zeroDigitRows M base 0 1 (f * g / base) = List.range' 1 0 := rfl
""")
            return
        start, count = blocks[-1]
        proof = f'zeros{start}'
        for start, size in reversed(blocks[:-1]):
            proof = (f'zeroDigitRows_join_at M base {start} {size} {count} {start + size} '
                     f'{size + count} 1 productTail rfl rfl zeros{start} ({proof})')
            count += size
        emit('ProductCheck', names, f"""theorem zeros :
    zeroDigitRows M base {degree} 1 (f * g / base) = List.range' 1 {degree} :=
  zeroDigitRows_at_zero M base {degree} productTail ({proof})
""")

    if options.split:
        emit('Parameters', ['BatchBernoulliCertificate'], params)
        emit_data('f', f)
        emit_data('g', g)
        emit('FCheck', [f'{name}FData'], f_check)
        emit('GCheck', [f'{name}GData'], g_check)
        if options.product_window:
            emit_product_windows()
        else:
            emit('ProductCheck', [f'{name}FData', f'{name}GData'], product_check)
        emit('', [f'{name}FCheck', f'{name}GCheck', f'{name}ProductCheck'], excluded)
    else:
        body = (params, data_def('f', f), data_def('g', g), f_check, g_check, product_check, excluded)
        emit('', ['BatchBernoulliCertificate'], '\n'.join(body))


if __name__ == '__main__':
    main()
