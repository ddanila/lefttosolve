"""Screen the dimension-five case over F₂ with socle dimensions two and three."""

from collections import Counter
from itertools import product

import check_radical_square_zero as equal


def compose(socle_map, matrix):
    image = 0
    for i, column in enumerate(socle_map):
        row = (matrix >> (3 * i)) & 7
        for j in range(3):
            if column & (1 << j):
                image ^= row << (3 * j)
    return image


def socle_three_representatives(rank):
    automorphisms = [
        (a, b, c) for a, b, c in product(range(1, 8), repeat=3)
        if a != b and c not in (a, b, a ^ b)
    ]
    spaces = set(equal.subspaces(9, rank))
    while spaces:
        representative = min(spaces)
        yield representative
        spaces.difference_update(
            tuple(sorted(compose(g, matrix) for matrix in representative))
            for g in automorphisms
        )


def image_tests(test_spaces, target_socle_dim):
    linear_maps = {size: tuple(product(range(1 << target_socle_dim), repeat=size))
                   for size in (2, 3)}
    for top_dimension, socle_dimension, space in test_spaces:
        images = Counter(equal.mask({compose(g, matrix) for matrix in space} - {0})
                         for g in linear_maps[socle_dimension])
        yield top_dimension, images


def profile(space, socle_dimension, tests):
    target = equal.mask(space)
    result = []
    for top_dimension, images in tests:
        count = sum(multiplicity for image, multiplicity in images.items() if image & ~target == 0)
        assert count and count & (count - 1) == 0
        result.append(socle_dimension * top_dimension + count.bit_length() - 1)
    return result


def radical_dimension(space):
    image = {0}
    for matrix in space:
        for i in range(3):
            column = sum(((matrix >> (3 * row + i)) & 1) << row for row in range(3))
            image |= {value ^ column for value in image}
    return len(image).bit_length() - 1


def hom_le(source, target):
    return all(a <= b for a, b in zip(source, target))


def main():
    test_spaces = [
        (rank, 2, space) for rank in (1, 2) for space in equal.subspaces(6, rank)
        if equal.canonical(space) == space
    ]
    test_spaces.extend(
        (rank, 3, space) for rank in (1, 2) for space in socle_three_representatives(rank)
    )
    source_tests = tuple(image_tests(test_spaces, 2))
    target_tests = tuple(image_tests(test_spaces, 3))
    sources = equal.subspaces(6, 3)
    targets = list(socle_three_representatives(2))
    target_profiles = [profile(space, 3, target_tests) for space in targets]
    target_radicals = [radical_dimension(space) for space in targets]
    coatom_profiles = {space: profile(space, 2, source_tests) for space in equal.subspaces(6, 2)}
    line_profiles = {line: profile((line,), 3, target_tests) for space in targets for line in space}

    reach = equal.split_reachability()
    source_kernels = {
        space: {equal.annihilator(matrix) for other in reach[equal.canonical(space)] for matrix in other}
        for space in coatom_profiles
    }
    target_kernels = {
        space: [sum(1 << vector for vector in range(8)
                    if all((vector & ((matrix >> shift) & 7)).bit_count() % 2 == 0
                           for shift in (0, 3, 6)))
                for matrix in space]
        for space in targets
    }

    surviving_pairs = certified_pairs = excluded_by_radical_test = 0
    constant_rank_coatoms = 0
    for source in sources:
        source_profile = profile(source, 2, source_tests)
        source_coatoms = equal.coatoms(source)
        source_radical = radical_dimension(source)
        for target, target_profile, target_radical in zip(targets, target_profiles, target_radicals):
            if not hom_le(source_profile, target_profile):
                continue
            if target_radical > source_radical:
                excluded_by_radical_test += 1
                continue
            surviving_pairs += 1
            for coatom in source_coatoms:
                if all(equal.annihilator(matrix).bit_count() == 2 for matrix in coatom):
                    constant_rank_coatoms += 1
                    assert any(equal.annihilator(matrix) & ~kernel == 0
                               for matrix in coatom for kernel in target_kernels[target])
                assert any(hom_le(coatom_profiles[coatom], line_profiles[line]) for line in target)
            if all(any(a & ~b == 0 for a in source_kernels[coatom] for b in target_kernels[target])
                   for coatom in source_coatoms):
                certified_pairs += 1
    print(f"{len(sources)} sources, {len(targets)} target classes, {len(test_spaces)} tests")
    print(f"{excluded_by_radical_test} additional exclusions by the three-generator radical test")
    print(f"{surviving_pairs} surviving pairs, {certified_pairs} certified by splits and cyclic comparisons")
    assert certified_pairs == surviving_pairs
    print(f"{constant_rank_coatoms} constant-rank coatoms verified by direct cyclic matches")


if __name__ == "__main__":
    main()
