#!/usr/bin/env python3
"""Emit Lean modules for the 6263 square certificate in dependency order.

Compile the tracked Lean prerequisites first. Put the output directory on
LEAN_PATH and compile each printed source to a same-named .olean there.
The integers proposed here are all checked by the generated Lean proofs.
"""

import argparse
from pathlib import Path

P, M, G = 6263, 3131, 5
Q = P**2
BASE = 2 * M * (Q - 1)**2 + 1
BLOCK_SIZE = 128
BLOCKS_PER_MODULE = 6


def coefficients():
    root = pow(G, 2 * P, Q)
    inverse = pow(root, -1, Q)

    def left(i):
        j = M - 1 - i
        x = pow(G, j, P)
        weight = pow(x, 3 * (P - 1), Q) + pow(P - x, 3 * (P - 1), Q)
        return weight * pow(inverse, j * (j - 1) // 2, Q) % Q

    def right(i):
        return pow(root, i * (i - 1) // 2, Q)

    return {'left': [left(i) for i in range(M)], 'right': [right(i) for i in range(2 * M - 1)]}


def packed(digits):
    value = 0
    for digit in reversed(digits):
        value = digit + BASE * value
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    output = parser.parse_args().output
    output.mkdir(parents=True, exist_ok=True)

    def emit(name, imports, body):
        source = output / f'{name}.lean'
        source.write_text(
            ''.join(f'import {module}\n' for module in imports)
            + '\nopen OMA.A284760 Finset\nnamespace Packed6263\n'
            + 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'
            + body + '\nend Packed6263\n',
            encoding='utf-8',
        )
        print(source)
        return name

    data = emit('Certificate6263Data', ['SquareScreen'], '''
abbrev u : (ZMod (6263 ^ 2))ˣ :=
  npowBinRec (2 * 6263) (ZMod.unitOfCoprime 5 (by decide))

def left (i : ℕ) : ZMod (6263 ^ 2) :=
  let j := 3131 - (i + 1)
  let x := (npowBinRec j (5 : ZMod 6263)).val
  let w := npowBinRec (3 * (6263 - 1)) (x : ZMod (6263 ^ 2)) +
    npowBinRec (3 * (6263 - 1)) ((6263 - x : ℕ) : ZMod (6263 ^ 2))
  w * npowBinRec (j * (j - 1) / 2) (↑u⁻¹ : ZMod (6263 ^ 2))

def right (i : ℕ) : ZMod (6263 ^ 2) :=
  npowBinRec (i * (i - 1) / 2) (↑u : ZMod (6263 ^ 2))

theorem joinWindow (q base : ℕ) (f : ℕ → ZMod q) (start n m a b c : ℕ)
    (ha : packCoefficientWindow q base f start n = a)
    (hb : packCoefficientWindow q base f (start + n) m = b)
    (hc : a + base ^ n * b = c) :
    packCoefficientWindow q base f start (n + m) = c := by
  rw [packCoefficientWindow_add, ha, hb, hc]
''')
    roots = {}
    for side, digits in coefficients().items():
        window = f'packCoefficientWindow (6263 ^ 2) (primeSquareBase 6263 3131) {side}'
        groups = []
        proofs = []
        for start in range(0, len(digits), BLOCK_SIZE):
            block = digits[start:start + BLOCK_SIZE]
            name = f'{side}{start}'
            value = packed(block)
            groups.append((start, len(block), value, name))
            proofs.append(f'theorem {name} : {window} {start} {len(block)} =\n'
                          f'    {value:#x} := by decide +kernel\n')
        imports = [
            emit(f'Certificate6263{side.title()}Blocks{start // BLOCKS_PER_MODULE:02}', [data],
                 '\n'.join(proofs[start:start + BLOCKS_PER_MODULE]))
            for start in range(0, len(proofs), BLOCKS_PER_MODULE)
        ]
        depth = 0
        while len(groups) > 1:
            depth += 1
            joined = []
            proofs = []
            for i in range(0, len(groups) - 1, 2):
                start, n, low, lo = groups[i]
                _, m, high, hi = groups[i + 1]
                value = low + BASE**n * high
                name = f'{side}Join{depth}_{start}'
                joined.append((start, n + m, value, name))
                proofs.append(f'theorem {name} : {window} {start} ({n} + {m}) =\n'
                              f'    {value:#x} := by\n'
                              f'  exact joinWindow (6263 ^ 2) (primeSquareBase 6263 3131) {side}\n'
                              f'    {start} {n} {m} _ _ _ {lo} {hi} (by decide +kernel)\n')
            if len(groups) % 2:
                joined.append(groups[-1])
            imports = [emit(f'Certificate6263{side.title()}Level{depth}', imports, '\n'.join(proofs))]
            groups = joined
        roots[side] = (imports[0], groups[0][3])

    left_module, left_proof = roots['left']
    right_module, right_proof = roots['right']
    emit('Certificate6263', [left_module, right_module, 'Prime6263', 'Squared6263'], '''
theorem shortlist : primeSquareRows 6263 3131 5 (by decide) = [1643, 2113] :=
  primeSquareRows_of_packed_operands 6263 3131 5 (by decide) _ _ _
    LEFT_PROOF RIGHT_PROOF (by decide +kernel)

theorem quartic_zero_6263_class (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : 6263 ∣ n) (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    n ≡ 3289 [MOD 6262] :=
  quartic_zero_6263_class_of_rows n hn ho hp hd shortlist

theorem not_quartic_zero_of_6263_square_dvd (n : ℕ) (hn : 7 ≤ n) (ho : Odd n)
    (hp : 6263 ^ 2 ∣ n) : ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  intro hd
  have hp' : 6263 ∣ n := (pow_dvd_pow _ (by decide : 1 ≤ 2)).trans hp
  exact not_quartic_zero_of_6263_square_dvd_in_class n hn ho hp
    (quartic_zero_6263_class n hn ho hp' hd) hd

#print axioms shortlist
#print axioms quartic_zero_6263_class
#print axioms not_quartic_zero_of_6263_square_dvd
'''.replace('LEFT_PROOF', left_proof).replace('RIGHT_PROOF', right_proof))


if __name__ == '__main__':
    main()
