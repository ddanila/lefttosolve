"""Check the top-3, socle-2 case over F₂ for three radical generators.

Encode a map from the radical to the socle by its two three-bit rows.
A module is a subspace of these matrices, with zero omitted.
"""

from collections import Counter
from itertools import combinations, permutations, product


def subspaces(dimension, rank):
    result = set()
    for basis in combinations(range(1, 1 << dimension), rank):
        span = {0}
        for vector in basis:
            span |= {member ^ vector for member in span}
        if len(span) == 1 << rank:
            result.add(tuple(sorted(span - {0})))
    return sorted(result)


SOCLE_MAPS = tuple(product(range(4), repeat=2))
SOCLE_AUTOMORPHISMS = tuple((a, b) for a, b in SOCLE_MAPS if a and b and a != b)


def compose(socle_map, matrix):
    first_row, second_row = matrix & 7, matrix >> 3
    a, b = socle_map
    return ((first_row if a & 1 else 0) ^ (second_row if b & 1 else 0)
            ^ (first_row << 3 if a & 2 else 0) ^ (second_row << 3 if b & 2 else 0))


def change_basis(socle_map, space):
    return tuple(sorted(compose(socle_map, matrix) for matrix in space))


def canonical(space):
    return min(change_basis(g, space) for g in SOCLE_AUTOMORPHISMS)


def mask(space):
    return sum(1 << matrix for matrix in space)


def annihilator(matrix):
    rows = (matrix & 7, matrix >> 3)
    return sum(1 << vector for vector in range(8)
               if all((vector & row).bit_count() % 2 == 0 for row in rows))


def cyclic_profile(space):
    kernels = [annihilator(matrix) for matrix in space]
    return tuple(sum(test & ~kernel == 0 for kernel in kernels) for test in CYCLIC_TESTS)


CYCLIC_TESTS = tuple(mask(space) for rank in (1, 2, 3) for space in subspaces(3, rank))


def image_tests():
    for rank in (1, 2):
        for space in subspaces(6, rank):
            if canonical(space) == space:
                yield Counter(mask({compose(g, matrix) for matrix in space} - {0})
                              for g in SOCLE_MAPS)


def hom_profile(space, tests):
    target = mask(space)
    thresholds = [0] * 4
    for i, images in enumerate(tests):
        count = sum(multiplicity for image, multiplicity in images.items() if image & ~target == 0)
        # Compatible socle maps form a vector space. Record its dimension in bitsets.
        assert count and count & (count - 1) == 0
        for threshold in range(count.bit_length() - 1):
            thresholds[threshold] |= 1 << i
    return thresholds


def split_targets(space):
    """Split off a socle line with either zero or one retained top generator."""
    a, b, _ = space
    result = {space}
    for g in SOCLE_AUTOMORPHISMS:
        first, second = compose(g, a) & 56, compose(g, b) & 56
        if first and second and first != second:
            result.add(canonical((first, second, first ^ second)))
        for retained, quotient in permutations(space, 2):
            first, second = compose(g, retained), compose(g, quotient) & 56
            if first & 56 == 0 and second:
                result.add(canonical((first, second, first ^ second)))
    return result


def split_reachability():
    edges = {space: split_targets(space) for space in {canonical(w) for w in subspaces(6, 2)}}
    reach = {}
    for space in edges:
        reached = {space}
        agenda = [space]
        while agenda:
            next_targets = edges[agenda.pop()] - reached
            reached.update(next_targets)
            agenda.extend(next_targets)
        reach[space] = reached
    return reach


def coatoms(space):
    return {tuple(sorted((a, b, a ^ b))) for a, b in combinations(space, 2)}


def main():
    source = (1, 10, 11, 20, 21, 30, 31)
    target = (1, 10, 11, 32, 33, 42, 43)
    coatom = (1, 20, 21)
    assert all(x <= y for x, y in zip(cyclic_profile(source), cyclic_profile(target)))
    assert not any(all(x <= y for x, y in zip(cyclic_profile(coatom), cyclic_profile(h)))
                   for h in coatoms(target))
    assert sum(all(compose(g, matrix) in (*source, 0) for matrix in coatom)
               for g in SOCLE_MAPS) == 2
    assert sum(all(compose(g, matrix) in (*target, 0) for matrix in coatom)
               for g in SOCLE_MAPS) == 1

    tests = tuple(image_tests())
    modules = subspaces(6, 3)
    profiles = [hom_profile(space, tests) for space in modules]
    coatom_classes = [{canonical(h) for h in coatoms(space)} for space in modules]
    reach = split_reachability()
    count = 0
    for source_profile, source_coatoms in zip(profiles, coatom_classes):
        for target_profile, target_coatoms in zip(profiles, coatom_classes):
            if all(a & ~b == 0 for a, b in zip(source_profile, target_profile)):
                count += 1
                assert all(reach[h] & target_coatoms for h in source_coatoms)
    print(f"{len(tests)} tests, {len(modules)} modules, {count} ordered pairs verified")


if __name__ == "__main__":
    main()
