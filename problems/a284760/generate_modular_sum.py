#!/usr/bin/env python3
"""Emit a kernel-checkable certificate for a modular power sum.

Compile ModularSumBlocks first, add the output directory to LEAN_PATH,
then compile the printed modules in order.
"""

import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modulus', type=int)
    parser.add_argument('exponent', type=int)
    parser.add_argument('count', type=int)
    parser.add_argument('output', type=Path)
    parser.add_argument('--block-size', type=int, default=2048)
    parser.add_argument('--blocks-per-module', type=int, default=2)
    args = parser.parse_args()
    modulus, exponent, count = args.modulus, args.exponent, args.count
    if modulus < 1 or exponent < 0 or count < 0 or min(args.block_size, args.blocks_per_module) < 1:
        parser.error('require positive modulus and block sizes, and nonnegative exponent and count')
    args.output.mkdir(parents=True, exist_ok=True)
    name = f'ModularSum{modulus}_{exponent}_{count}'

    def emit(module, imports, declarations):
        source = args.output / f'{module}.lean'
        source.write_text(
            ''.join(f'import {dependency}\n' for dependency in imports)
            + f'\nnamespace OMA.A284760.{name}\nopen Finset\n'
            + 'set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n'
            + '\n'.join(declarations) + f'\nend OMA.A284760.{name}\n',
            encoding='utf-8',
        )
        print(source)

    blocks = []
    declarations = []
    for start in range(0, max(1, count), args.block_size):
        length = min(args.block_size, count - start)
        residue = sum(pow(i, exponent, modulus) for i in range(start, start + length)) % modulus
        lemma = f'block{start}'
        blocks.append((start, length, residue, lemma))
        declarations.append(f'theorem {lemma} : modularSumBlock {modulus} {exponent} '
                            f'{start} {length} = {residue} := by decide +kernel\n')

    modules = []
    for offset in range(0, len(blocks), args.blocks_per_module):
        module = f'{name}_Part{offset // args.blocks_per_module}'
        emit(module, ['ModularSumBlocks'], declarations[offset:offset + args.blocks_per_module])
        modules.append(module)

    joins = []
    level = 0
    while len(blocks) > 1:
        level += 1
        joined = []
        for i in range(0, len(blocks) - 1, 2):
            start, n, low, lo = blocks[i]
            _, m, high, hi = blocks[i + 1]
            residue = (low + high) % modulus
            lemma = f'join{level}_{start}'
            joined.append((start, n + m, residue, lemma))
            joins.append(f'private theorem {lemma} : modularSumBlock {modulus} {exponent} '
                         f'{start} ({n} + {m}) = {residue} :=\n'
                         f'  modularSumBlock_join {modulus} {exponent} {start} {n} {m} '
                         f'{low} {high} {residue} {lo} {hi} (by decide +kernel)\n')
        if len(blocks) % 2:
            joined.append(blocks[-1])
        blocks = joined

    _, _, residue, root = blocks[0]
    joins.append(f'''theorem residue :
    (∑ i ∈ range {count}, modularPower {modulus} i {exponent}) % {modulus} = {residue} := by
  rw [← modularSumBlock_at_zero]
  exact {root}

#print axioms residue
''')
    emit(name, modules, joins)


if __name__ == '__main__':
    main()
