#!/usr/bin/env python3
"""Propose packed Bernoulli convolution data using python-flint.

Compile PackedBernoulliInput first. Add the output directory to LEAN_PATH
and compile the printed Lean modules in order.
"""

import argparse
import subprocess
import sys
from math import gcd
from pathlib import Path

from flint import nmod_poly


def pack(values, base):
    result = 0
    for value in reversed(values):
        result = value + base * result
    return result


def lean_natural(value, limb_bits):
    if not limb_bits or value.bit_length() <= limb_bits:
        return f'{value:#x}'
    mask = (1 << limb_bits) - 1
    limbs = []
    while value:
        limbs.append(f'{value & mask:#x}')
        value >>= limb_bits
    digits = ',\n  '.join(limbs)
    return f'Nat.ofDigits (2 ^ {limb_bits}) [\n  {digits}]'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prime', type=int)
    parser.add_argument('degree', type=int)
    parser.add_argument('output', type=Path)
    parser.add_argument('--block-size', type=int, default=0,
                        help='check packed inputs and product in blocks of this length')
    parser.add_argument('--cube-block-size', type=int, default=0,
                        help='check cube-test power sums in blocks of this length')
    parser.add_argument('--limb-bits', type=int, default=0,
                        help='write large packed values as lists of limbs of this bit length')
    parser.add_argument('--prime-screen', action='store_true',
                        help='certify prime-factor exclusion from the whole vector')
    parser.add_argument('--coprime-rows', action='store_true',
                        help='certify prime-factor exclusion assuming n is coprime to prime minus one')
    args = parser.parse_args()
    q, n = args.prime, args.degree
    if min(args.block_size, args.cube_block_size, args.limb_bits) < 0:
        parser.error('block and limb sizes must be nonnegative')
    if not 0 <= n < q - 1:
        parser.error('require 0 <= degree and degree + 1 < prime')
    if args.prime_screen and (q < 5 or n != q - 3):
        parser.error('the prime screen requires degree equal to prime minus three')
    if args.coprime_rows and not args.prime_screen:
        parser.error('--coprime-rows requires --prime-screen')
    args.output.mkdir(parents=True, exist_ok=True)
    name = f'BernoulliMod{q}_{n}'+('Coprime' if args.coprime_rows else '')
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

    data = emit('Data', ['PackedBernoulliInput'], f'''def f : ℕ := {lean_natural(f, args.limb_bits)}
def g : ℕ := {lean_natural(g, args.limb_bits)}
''')
    def blocked(label, value, count, kind, extra):
        modules = []
        blocks = []

        def equation(start, length, offset_value):
            suffix = f'({offset_value})'
            if kind == 'digits':
                return f'packedDigitsBounded {q} {base} {length} {suffix} = true'
            if kind == 'steps':
                return f'packedFactorialSteps {q} {base} {length} (2 + {start}) {suffix} = true'
            return (f"zeroDigitRows {q} {base} {length} (1 + {start}) {suffix} = "
                    f"List.range' (1 + {start}) {length}")

        if args.block_size:
            for start in range(0, max(1, count), args.block_size):
                length = min(args.block_size, count - start)
                lemma = f'{label}Block{start}'
                window = f'({value}) / {base} ^ {start}'
                if kind == 'digits':
                    reduce = f'packedDigitsBounded_mod_pow {q} {base} {length} ({window})'
                elif kind == 'steps':
                    reduce = f'packedFactorialSteps_mod_pow {q} {base} {length} (2 + {start}) ({window})'
                else:
                    reduce = f'zeroDigitRows_mod_pow {q} {base} {length} (1 + {start}) ({window})'
                modules.append(emit(f'{label}Part{start}', [data],
                                    f'theorem {lemma} : {equation(start, length, window)} :=\n'
                                    f'  ({reduce}).symm.trans (by decide +kernel)\n'))
                blocks.append((start, length, lemma))

            level = 0
            while len(blocks) > 1:
                level += 1
                joined = []
                joins = []
                for i in range(0, len(blocks) - 1, 2):
                    start, lo, lo_name = blocks[i]
                    _, hi, hi_name = blocks[i + 1]
                    lemma = f'{label}Join{level}_{start}'
                    args_lean = f'{q} {base} {start} {lo} {hi} {start + lo} {lo + hi}'
                    if kind == 'digits':
                        join = f'packedDigitsBounded_join_at {args_lean} ({value})'
                    elif kind == 'steps':
                        join = f'packedFactorialSteps_join_at {args_lean} 2 ({value})'
                    else:
                        join = f'zeroDigitRows_join_at {args_lean} 1 ({value})'
                    window = f'({value}) / {base} ^ {start}'
                    joins.append(f'theorem {lemma} : {equation(start, lo + hi, window)} :=\n'
                                 f'  {join} rfl rfl {lo_name} {hi_name}\n')
                    joined.append((start, lo + hi, lemma))
                if len(blocks) % 2:
                    joined.append(blocks[-1])
                modules = [emit(f'{label}Level{level}', modules, '\n'.join(joins))]
                blocks = joined

        proof = 'decide +kernel'
        if blocks:
            lemma = {'digits': 'packedDigitsBounded_at_zero',
                     'steps': 'packedFactorialSteps_at_zero',
                     'zeros': 'zeroDigitRows_at_zero'}[kind]
            proof = f'exact {lemma} {q} {base} {count} ({value}) {blocks[0][2]}'
        body = f'theorem {label} : {equation(0, count, value)} := by\n  {proof}\n'
        suffixes = {'fDigits': 'Numerator', 'gDigits': 'Factorials',
                    'factorialSteps': 'Steps', 'productZeros': 'Product'}
        return emit(suffixes[label], modules or [data], body + extra)

    last = '' if args.prime_screen else (
        f'theorem fLast : f / {base} ^ {n} % {base} % {q} ≠ 0 := by decide +kernel\n')
    fcheck = blocked('fDigits', 'f', n + 1, 'digits',
                     f'theorem fLength : f < {base} ^ ({n} + 1) := by decide +kernel\n' + last)
    gcheck = blocked('gDigits', 'g', n + 1, 'digits',
                     f'theorem gLength : g < {base} ^ ({n} + 1) := by decide +kernel\n'
                     f'theorem gFirst : g % {base} % {q} = 1 := by decide +kernel\n')
    steps = blocked('factorialSteps', 'g', n, 'steps', '')
    product = blocked('productZeros', f'f * g / {base}', n, 'zeros',
                      f'theorem productFirst : f * g % {base} % {q} = 1 := by decide +kernel\n')
    if args.prime_screen:
        rows = [r for r in range(2, n + 1, 2) if int(inverse[r]) == 0]
        row_imports = [data, 'BernoulliPrimeScreen']
        row_declarations = []
        row_proof = 'decide +kernel'
        if args.block_size:
            windows = []
            for start in range(0, n + 1, args.block_size):
                length = min(args.block_size, n + 1 - start)
                hit = [r for r in rows if start <= r < start + length]
                lemma = f'screenedWindow{start}'
                body = f'''theorem {lemma} :
    bernoulliCandidateWindow {q} {base} {start} {length} f = {hit} := by decide +kernel
'''
                row_imports.append(emit(f'ScreenedRowsPart{start}', [data, 'BernoulliPrimeScreen'], body))
                windows.append((start, length, hit, lemma))
            level = 0
            while len(windows) > 1:
                level += 1
                joined = []
                for i in range(0, len(windows) - 1, 2):
                    start, lo, low_hits, lo_name = windows[i]
                    _, hi, high_hits, hi_name = windows[i + 1]
                    hit = low_hits + high_hits
                    lemma = f'screenedJoin{level}_{start}'
                    row_declarations.append(f'''private theorem {lemma} :
    bernoulliCandidateWindow {q} {base} {start} ({lo} + {hi}) f = {hit} :=
  bernoulliCandidateWindow_join {q} {base} {start} {lo} {hi} f _ _ {lo_name} {hi_name}
''')
                    joined.append((start, lo + hi, hit, lemma))
                if len(windows) % 2:
                    joined.append(windows[-1])
                windows = joined
            row_proof = (f'exact (bernoulliCandidateWindow_at_zero {q} {base} f).symm.trans '
                         f'{windows[0][3]}')
        row_declarations.append(f'''theorem screenedRows :
    bernoulliCandidateRows {q} {base} f = {rows} := by
  {row_proof}
''')
        check_name, rows_theorem = 'bernoulliPrimeCheck', 'screenedRows'
        exclusion, extra_hypothesis, extra_argument = 'not_quartic_zero_of_bernoulli_prime_check', '', ''
        if args.coprime_rows:
            rows = [r for r in rows if gcd(r + 3, q - 1) == 1]
            row_declarations.append(f'''theorem coprimeRows :
    bernoulliPrimeCoprimeRows {q} {base} f = {rows} := by
  unfold bernoulliPrimeCoprimeRows
  rw [screenedRows]
  decide +kernel
''')
            check_name, rows_theorem = 'bernoulliPrimeCoprimeCheck', 'coprimeRows'
            exclusion = 'not_quartic_zero_of_bernoulli_prime_coprime_check'
            extra_hypothesis = f' (hcop : n.Coprime ({q} - 1))'
            extra_argument = ' hcop'
        screen = emit('ScreenedRows', row_imports, '\n'.join(row_declarations))
        row_modules = []
        for r in rows:
            imports = [data, 'BernoulliPrimeScreen']
            proof = 'by decide +kernel'
            if args.cube_block_size:
                modulus = q**3
                exponent = q * ((r + 3) % (q - 1)) - 3
                script = Path(__file__).with_name('generate_modular_sum.py')
                generated = subprocess.run(
                    [sys.executable, str(script), str(modulus), str(exponent), str(q),
                     str(args.output), '--block-size', str(args.cube_block_size)],
                    check=True, capture_output=True, text=True,
                )
                print(generated.stdout, end='')
                modular_sum = f'ModularSum{modulus}_{exponent}_{q}'
                imports.append(modular_sum)
                proof = f'''by
  unfold bernoulliCubeRowCheck
  apply decide_eq_true
  rw [show ({q} : ℕ) ^ 3 = {modulus} by decide,
    show bernoulliCubeExponent {q} {r} = {exponent} by decide,
    {modular_sum}.residue]
  decide'''
            row_modules.append(emit(f'CubeRow{r}', imports,
                                    f'theorem cubeRow{r} : bernoulliCubeRowCheck {q} {r} = true := {proof}\n'))

        if rows:
            cases = ' | '.join(['rfl'] * len(rows))
            proofs = ''.join(f'  · exact cubeRow{r}\n' for r in rows)
            check = f'''  unfold {check_name}
  rw [{rows_theorem}]
  apply List.all_eq_true.mpr
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with {cases}
{proofs}'''
        else:
            check = f'  simp [{check_name}, {rows_theorem}]\n'
        screen = emit('Screen', [screen, *row_modules], f'''theorem cubeCheck :
    {check_name} {q} {base} f = true := by
{check}''')
        emit('', [fcheck, gcheck, steps, product, screen, 'Mathlib.Tactic.NormNum.Prime'],
             f'''theorem excluded (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) (hpn : {q} ∣ n){extra_hypothesis} :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime {q}) := ⟨by norm_num⟩
  have he := eq_bernoulliModCoeff_of_packed_inputs {q} {n} {base} f g
    (by decide) (by decide) (by decide) fLength gLength fDigits gDigits gFirst
    factorialSteps productFirst productZeros
  apply {exclusion} n {q} {base} f hn ho (by decide) hpn{extra_argument} _ cubeCheck
  intro i hi
  exact he ⟨i, hi⟩

#print axioms excluded
''')
        return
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
