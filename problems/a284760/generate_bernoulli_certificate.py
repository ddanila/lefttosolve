#!/usr/bin/env python3
"""Propose packed Bernoulli convolution data using python-flint.

Compile PackedBernoulliInput first. Add the output directory to LEAN_PATH
and compile the printed Lean modules in order.
"""

import argparse
from pathlib import Path

from flint import nmod_poly


def pack(values, base):
    result = 0
    for value in reversed(values):
        result = value + base * result
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prime', type=int)
    parser.add_argument('degree', type=int)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    q, n = args.prime, args.degree
    if not 0 <= n < q - 1:
        parser.error('require 0 <= degree and degree + 1 < prime')
    args.output.mkdir(parents=True, exist_ok=True)
    name = f'BernoulliMod{q}_{n}'
    base = 1 << ((n + 1) * (q - 1)**2).bit_length()
    invfactorials = []
    factorial = 1
    for k in range(1, n + 2):
        factorial = factorial * k % q
        invfactorials.append(pow(factorial, -1, q))
    inverse = nmod_poly(invfactorials, q).inverse_series_trunc(n + 1)
    f = pack([int(inverse[i]) for i in range(n + 1)], base)
    g = pack(invfactorials, base)

    def emit(suffix, imports, body):
        module = name + suffix
        source = args.output / f'{module}.lean'
        source.write_text(
            ''.join(f'import {dependency}\n' for dependency in imports)
            + f'\nnamespace OMA.A284760.{name}\nopen Finset\n'
            + 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
            + body + f'\nend OMA.A284760.{name}\n',
            encoding='utf-8',
        )
        print(source)
        return module

    data = emit('Data', ['PackedBernoulliInput'], f'''def f : ℕ := {f:#x}
def g : ℕ := {g:#x}
''')
    fcheck = emit('Numerator', [data], f'''theorem fLength : f < {base} ^ ({n} + 1) := by decide +kernel
theorem fDigits : packedDigitsBounded {q} {base} ({n} + 1) f = true := by decide +kernel
theorem fLast : f / {base} ^ {n} % {base} % {q} ≠ 0 := by decide +kernel
''')
    gcheck = emit('Factorials', [data], f'''theorem gLength : g < {base} ^ ({n} + 1) := by decide +kernel
theorem gDigits : packedDigitsBounded {q} {base} ({n} + 1) g = true := by decide +kernel
theorem gFirst : g % {base} % {q} = 1 := by decide +kernel
''')
    steps = emit('Steps', [data], f'''theorem factorialSteps :
    packedFactorialSteps {q} {base} {n} 2 g = true := by decide +kernel
''')
    product = emit('Product', [data], f'''theorem productFirst : f * g % {base} % {q} = 1 := by decide +kernel
theorem productZeros :
    zeroDigitRows {q} {base} {n} 1 (f * g / {base}) = List.range' 1 {n} := by decide +kernel
''')
    emit('', [fcheck, gcheck, steps, product, 'Mathlib.Tactic.NormNum.Prime'], f'''theorem not_dvd :
    ¬ ({q} : ℤ) ∣ (bernoulli {n}).num := by
  let : Fact (Nat.Prime {q}) := ⟨by norm_num⟩
  exact bernoulli_num_not_dvd_of_packed_inputs {q} {n} {base} f g
    (by decide) (by decide) (by decide) fLength gLength fDigits gDigits fLast gFirst
    factorialSteps productFirst productZeros

#print axioms not_dvd
''')


if __name__ == '__main__':
    main()
