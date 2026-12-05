#!/usr/bin/env python3
"""Propose one packed Bernoulli certificate for a group of primes."""

import argparse
from math import gcd, prod
from pathlib import Path
import re

from flint import fmpz, fmpz_mod_poly_ctx

from generate_bernoulli_certificate import lean_natural, pack
from generate_prime_range import prime_factors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('degree', type=int)
    parser.add_argument('output', type=Path, help='Lean module path under the output directory')
    parser.add_argument('primes', type=int, nargs='*',
                        help='primes in the modulus, inferred from --affine-window if omitted')
    parser.add_argument('--split', action='store_true',
                        help='emit separate data and replay modules in build order')
    parser.add_argument('--input-window', type=int, default=0,
                        help='maximum input digits to replay per module (requires --split)')
    parser.add_argument('--product-window', type=int, default=0,
                        help='maximum number of product digits to replay per module (requires --split)')
    parser.add_argument('--cache-product', action='store_true',
                        help='check and reuse a proposed product tail (requires --product-window)')
    parser.add_argument('--affine-window', type=int, nargs=4,
                        metavar=('OFFSET', 'STEP', 'START', 'STOP'),
                        help='certify coverage of an indexed arithmetic progression, excluding STOP')
    options = parser.parse_args()
    degree, output, primes = options.degree, options.output, options.primes
    windows = (options.input_window, options.product_window)
    if min(windows) < 0 or (any(windows) and not options.split):
        parser.error('require nonnegative window sizes and --split when using windows')
    if options.cache_product and not options.product_window:
        parser.error('--cache-product requires --product-window')
    if degree < 0:
        parser.error('require a nonnegative degree')
    if output.suffix != '.lean' or not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', output.stem):
        parser.error('output must be a Lean module with a simple identifier as its stem')

    coverage = ''
    if options.affine_window:
        offset, step, start, stop = options.affine_window
        if not (offset >= 0 and step > 0 and 0 <= start < stop and offset + step * start > degree + 1):
            parser.error('require a nonempty increasing affine window above degree + 1')
        entries = [offset + step * i for i in range(start, stop)]
        divisors = [prime_factors(q)[0] for q in entries]
        window_primes = [q for q, d in zip(entries, divisors) if d == q]
        if not primes:
            primes = window_primes
        missing = sorted(set(window_primes) - set(primes))
        if missing:
            parser.error(f'prime {missing[0]} is missing from the batch')
        factors = [0 if q == d else d for q, d in zip(entries, divisors)]
        length = stop - start
        coverage = f"""
private def coverageFactors : List ℕ := {factors}
private theorem coverageChecked :
    affinePrimeWindowCheck M {offset} {step} {start} coverageFactors = true := by
  decide +kernel

theorem excludedInWindow (i : Fin {length})
    (hp : ({offset} + {step} * ({start} + i.val)).Prime) :
    ¬ (({offset} + {step} * ({start} + i.val) : ℕ) : ℤ) ∣ (bernoulli {degree}).num := by
  let q := {offset} + {step} * ({start} + i.val)
  let : Fact q.Prime := ⟨hp⟩
  apply excluded q _ (by dsimp [q]; omega)
  exact dvd_of_prime_of_affinePrimeWindowCheck M {offset} {step} {start} coverageFactors
    coverageChecked ⟨i.val, i.isLt⟩ hp

#print axioms excludedInWindow
"""
    if len(primes) < 2 or len(set(primes)) != len(primes):
        parser.error('require at least two distinct primes')
    if any(p <= degree + 1 or prime_factors(p) != [p] for p in primes):
        parser.error('each prime must exceed degree + 1')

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
""" + coverage
    def emit_windows(suffix, label, value, count, size, operation, imports):
        blocks = [(start, min(size, count - start)) for start in range(0, count, size)]
        modules = []
        prefix, extra, result = operation
        for start, width in blocks:
            window = f'{suffix}Window{start}'
            modules.append(f'{name}{window}')
            emit(window, imports, f"""theorem {label}{start} :
    {prefix} M base {width}{extra(start)} ({value} / base ^ {start}) =
      {result(start, width)} := by
  rw [← {prefix}_mod_pow]
  decide +kernel
""")
        if not blocks:
            return imports, f"""theorem {label} :
    {prefix} M base 0{extra(0)} {value} = {result(0, 0)} := rfl
"""
        start, total = blocks[-1]
        proof = f'{label}{start}'
        join_extra = extra(0)
        for start, width in reversed(blocks[:-1]):
            proof = (f'{prefix}_join_at M base {start} {width} {total} {start + width} '
                     f'{width + total}{join_extra} {value} rfl rfl {label}{start} ({proof})')
            total += width
        return modules, f"""theorem {label} :
    {prefix} M base {count}{extra(0)} {value} = {result(0, count)} :=
  {prefix}_at_zero M base {count} {value} ({proof})
"""

    digits = ('packedDigitsBounded', lambda _start: '', lambda _start, _width: 'true')
    steps = ('packedFactorialSteps', lambda start: f' {2 + start}', lambda _start, _width: 'true')
    zeros = ('zeroDigitRows', lambda start: f' {1 + start}', lambda start, width: f"List.range' {1 + start} {width}")

    def emit_input_windows():
        f_imports, f_replay = emit_windows('FDigits', 'fDigits', 'f', degree + 1,
                                          options.input_window, digits, [f'{name}FData'])
        g_imports, g_replay = emit_windows('GDigits', 'gDigits', 'g', degree + 1,
                                          options.input_window, digits, [f'{name}GData'])
        step_imports, step_replay = emit_windows('Steps', 'steps', 'g', degree,
                                                options.input_window, steps, [f'{name}GData'])
        emit('FCheck', f_imports, f_replay + f"""theorem fLength : f < base ^ {degree + 1} := by decide +kernel
theorem topCoprime : (f / base ^ {degree} % base).Coprime M := by decide +kernel
""")
        emit('GCheck', list(dict.fromkeys(g_imports + step_imports)), g_replay + step_replay + f"""theorem gLength :
    g < base ^ {degree + 1} := by decide +kernel
theorem gFirst : g % base % M = 1 := by decide +kernel
""")

    def emit_product_windows():
        imports = [f'{name}FData', f'{name}GData']
        first = 'theorem first : f * g % base % M = 1 := by decide +kernel\n'
        product = 'def productTail : ℕ := f * g / base\n'
        if options.cache_product:
            digit_bits = base.bit_length() - 1
            packed_product = int(fmpz(f) * fmpz(g))
            low_product = packed_product & ((1 << (digit_bits * (degree + 1))) - 1)
            emit_data('productLow', low_product)
            imports.append(f'{name}PRODUCTLOWData')
            product = f"""private theorem productLow_spec :
    (f * g) % base ^ {degree + 1} = productLow := by decide +kernel

def productTail : ℕ := productLow / base

theorem productTail_spec :
    (f * g / base) % base ^ {degree} = productTail := by
  rw [productTail, ← productLow_spec,
    show base ^ {degree + 1} = base * base ^ {degree} from pow_succ' base {degree},
    Nat.mod_mul_right_div_self]

theorem first : f * g % base % M = 1 := by
  have hdiv : base ∣ base ^ {degree + 1} := dvd_pow_self base (by decide)
  rw [← Nat.mod_mod_of_dvd (f * g) hdiv, productLow_spec]
  decide +kernel
"""
            first = ''
        emit('ProductData', imports, product + first)
        label = 'tailZeros' if options.cache_product else 'zeros'
        imports, body = emit_windows('Product', label, 'productTail', degree,
                                     options.product_window, zeros, [f'{name}ProductData'])
        if options.cache_product:
            body += f"""
theorem zeros : zeroDigitRows M base {degree} 1 (f * g / base) = List.range' 1 {degree} := by
  rw [← zeroDigitRows_mod_pow, productTail_spec]
  exact tailZeros
"""
        emit('ProductCheck', imports, body)

    if options.split:
        emit('Parameters', ['BatchBernoulliCertificate'], params)
        emit_data('f', f)
        emit_data('g', g)
        if options.input_window:
            emit_input_windows()
        else:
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
