"""Verify the finite mixed-order quartic counterexample over Z/128Z."""

from collections import defaultdict
from itertools import product

MODULUS = 128
DEGREE = 3
EXPONENTS = sorted(
    (powers for powers in product(range(DEGREE + 1), repeat=3) if sum(powers) <= DEGREE),
    key=lambda powers: (sum(powers), powers),
)
ONE = {(0, 0, 0): 1}
VARIABLES = [{powers: 1} for powers in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
FUNCTIONAL = (
    (64, 48, 96, 0, 64, 96, 36, 28, 92, 32, 119, 106, 31, 96, 95, 0, 55, 55, 42, 63),
    (0, 48, 0, 0, 64, 4, 32, 64, 124, 96, 96, 105, 0, 87, 32, 87, 0, 0, 41, 32),
    (0, 0, 0, 0, 64, 68, 28, 4, 0, 0, 105, 32, 65, 118, 33, 22, 105, 9, 0, 1),
    (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 127, 0, 127, 0, 0, 1, 0),
)


def normalize(poly):
    return {powers: coeff % MODULUS for powers, coeff in poly.items() if coeff % MODULUS}


def add(*polynomials):
    result = defaultdict(int)
    for poly in polynomials:
        for powers, coeff in poly.items():
            result[powers] += coeff
    return normalize(result)


def multiply(left, right):
    result = defaultdict(int)
    for left_powers, left_coeff in left.items():
        for right_powers, right_coeff in right.items():
            powers = tuple(a + b for a, b in zip(left_powers, right_powers))
            if sum(powers) <= DEGREE:
                result[powers] += left_coeff * right_coeff
    return normalize(result)


def power(poly, exponent):
    result = ONE
    for _ in range(exponent):
        result = multiply(result, poly)
    return result


# The fourth divided variable follows from the product relation.
fourth = {
    powers: (-1) ** sum(powers) * 4 ** (sum(powers) - 1)
    for powers in EXPONENTS
    if sum(powers)
}
shift_variables = (*VARIABLES[1:], fourth)
substitution = {}
for powers in EXPONENTS:
    result = ONE
    for variable, exponent in zip(shift_variables, powers):
        result = multiply(result, power(variable, exponent))
    substitution[powers] = result


def shift(poly):
    return add(*({key: coeff * value for key, value in substitution[powers].items()}
                 for powers, coeff in poly.items()))


def orbit(poly):
    values = [poly]
    for _ in range(3):
        values.append(shift(values[-1]))
    assert shift(values[-1]) == poly
    return values


def pairings(norm, right_powers, right_shift):
    # Right-multiply the norm by one basis element, then evaluate
    # after each left multiplication in the span of the acting group.
    shifted_right = rotations[right_powers]
    blocks = [orbit(multiply(poly, shifted_right[i])) for i, poly in enumerate(norm)]
    result = []
    for left_powers in EXPONENTS:
        left = {left_powers: 4 ** sum(left_powers)}
        for left_shift in range(4):
            value = 0
            for i, block in enumerate(blocks):
                block = multiply(left, block[left_shift])
                row = FUNCTIONAL[(left_shift + i + right_shift) % 4]
                value += sum(coeff * block.get(powers, 0) for powers, coeff in zip(EXPONENTS, row))
            result.append(value % MODULUS)
    return tuple(result)


rotations = {powers: orbit({powers: 1}) for powers in EXPONENTS}
action = add(ONE, {(1, 0, 0): 4})
prefix = [ONE]
for conjugate in orbit(action):
    assert power(conjugate, 32) == ONE
    prefix.append(multiply(prefix[-1], conjugate))
assert prefix[-1] == ONE

images = []
for k in range(4):
    norm = [power(poly, k) for poly in prefix[:4]]
    image = {
        pairings(norm, powers, shift_index)
        for powers in EXPONENTS
        for shift_index in range(4)
    }
    images.append(image)

zero = (0,) * (4 * len(EXPONENTS))
assert all(image == {zero} for image in images[1:])
assert len(images[0]) == 2 and zero in images[0]
nonzero = next(iter(images[0] - {zero}))
assert all(value in (0, 64) for value in nonzero)
print("Norm image orders 2, 1, 1, 1. Quartic passing density 7/8.")
