#!/usr/bin/env python3
"""Compute the arity-five colored quotient by extending the prefix and suffix ideals."""

import argparse
from dataclasses import dataclass
from functools import cache, lru_cache
from itertools import combinations, groupby, permutations, product
from math import comb, factorial


def change_count(counts, index, change):
    return counts[:index] + (counts[index] + change,) + counts[index + 1:]


def words(counts):
    if not any(counts):
        yield ()
        return
    for i, count in enumerate(counts):
        if count:
            for suffix in words(change_count(counts, i, -1)):
                yield (i,) + suffix


@cache
def polarization_orders(n):
    rows = []
    for order in permutations(range(n)):
        descents = sum(a > b for a, b in zip(order, order[1:]))
        if descents <= 2 and comb(n - 1 - descents, 2 - descents) % 2:
            rows.append(order)
    return rows


def set_bits(value):
    while value:
        lowest = value & -value
        yield lowest.bit_length() - 1
        value ^= lowest


@dataclass
class Quotient:
    basis: tuple
    basis_slots: tuple
    offsets: tuple
    pivots: dict
    normal: tuple


@cache
def color_layout(counts):
    active = tuple(i for i, count in enumerate(counts) if count)
    compact = tuple(counts[i] for i in active)
    names = [0] * len(counts)
    for index, color in enumerate(active):
        names[color] = index
    return active, compact, tuple(names)


def project(word, counts):
    if not word:
        return 1
    active, compact, names = color_layout(counts)
    if len(active) != len(counts):
        return project(tuple(names[color] for color in word), compact)
    state = quotient(counts)
    color = word[0]
    suffix_coordinates = project(word[1:], change_count(counts, color, -1))
    value = 0
    for i in set_bits(suffix_coordinates):
        value ^= state.normal[state.offsets[color] + i]
    return value


@cache
def append_images(counts, color):
    """Project the right extension of each basis word by a single letter."""
    if not any(counts):
        return (1,)
    target_counts = change_count(counts, color, 1)
    active, _, names = color_layout(target_counts)
    if len(active) != len(counts):
        return append_images(tuple(counts[i] for i in active), names[color])

    target = quotient(target_counts)
    images = []
    for first, suffix_index in quotient(counts).basis_slots:
        suffix_counts = change_count(counts, first, -1)
        value = 0
        for index in set_bits(append_images(suffix_counts, color)[suffix_index]):
            value ^= target.normal[target.offsets[first] + index]
        images.append(value)
    return tuple(images)


@cache
def quotient(counts):
    n = sum(counts)
    if n == 0:
        return Quotient(((),), (), (), {}, (1,))

    active, compact, _ = color_layout(counts)
    if len(active) != len(counts):
        # Order-preserving renaming keeps the pivot and coordinate order.
        source = quotient(compact)
        basis = tuple(tuple(active[i] for i in word) for word in source.basis)
        slots = tuple((active[first], index) for first, index in source.basis_slots)
        offsets = [0] * len(counts)
        for i, color in enumerate(active):
            offsets[color] = source.offsets[i]
        return Quotient(basis, slots, tuple(offsets), source.pivots, source.normal)

    smaller = {color: quotient(change_count(counts, color, -1))
               for color, count in enumerate(counts) if count}
    offsets = [0] * len(counts)
    columns = []
    column_slots = []
    for color, state in smaller.items():
        offsets[color] = len(columns)
        columns.extend((color,) + word for word in state.basis)
        column_slots.extend((color, i) for i in range(len(state.basis)))

    def left_project(word):
        color = word[0]
        suffix = change_count(counts, color, -1)
        return project(word[1:], suffix) << offsets[color]

    pivots = {}

    def insert(row):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                return
            row ^= pivots[pivot]

    # A previous relation with a left context still has a left context
    # after appending a letter. The left projection already kills it.
    for color, state in smaller.items():
        previous = change_count(counts, color, -1)
        extended = []
        for first, occurrences in enumerate(previous):
            if occurrences:
                suffix = change_count(previous, first, -1)
                extended.extend(value << offsets[first] for value in append_images(suffix, color))
        for relation in state.pivots.values():
            row = 0
            for i in set_bits(relation):
                row ^= extended[i]
            insert(row)

    if 3 <= n <= 5:
        for word in words(counts):
            row = 0
            for order in polarization_orders(n):
                row ^= left_project(tuple(word[i] for i in order))
            insert(row)

    basis = []
    basis_slots = []
    normal = []
    for column, word in enumerate(columns):
        if column in pivots:
            value = 0
            for i in set_bits(pivots[column] ^ (1 << column)):
                value ^= normal[i]
        else:
            value = 1 << len(basis)
            basis.append(word)
            basis_slots.append(column_slots[column])
        normal.append(value)
    return Quotient(tuple(basis), tuple(basis_slots), tuple(offsets), pivots, tuple(normal))


def reduce_row(value, pivots):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in pivots:
            break
        value ^= pivots[pivot]
    return value


def insert_row(value, pivots):
    value = reduce_row(value, pivots)
    if value:
        pivots[value.bit_length() - 1] = value


def equal_color_relations(counts):
    """Generate the coinvariant relations for permutations preserving multiplicities."""
    pivots = {}
    basis = quotient(counts).basis
    for multiplicity in sorted(set(counts)):
        colors = [i for i, count in enumerate(counts) if count == multiplicity]
        for a, b in zip(colors, colors[1:]):
            for i, word in enumerate(basis):
                renamed = tuple(b if c == a else a if c == b else c for c in word)
                insert_row((1 << i) ^ project(renamed, counts), pivots)
    return pivots


def block_relations(counts, pivots, *, contexts=False, folded=False):
    """Add sampled polarizations on words with one run per color."""
    @lru_cache(maxsize=32768)
    def coordinate(word):
        return project(word, counts)

    def is_canonical(order):
        last = {}
        for color in order:
            previous = last.get(counts[color], -1)
            if color < previous:
                return False
            last[counts[color]] = color
        return True

    degree = sum(counts)
    widths = range(6, degree + 1) if contexts else (degree,)
    for order in permutations(range(len(counts))):
        if folded and not is_canonical(order):
            continue
        word = tuple(color for color in order for _ in range(counts[color]))
        for width in widths:
            for start in range(degree - width + 1):
                end = start + width
                chunks = []
                for color, run in groupby(word[start:end]):
                    remaining = sum(1 for _ in run)
                    while remaining:
                        size = 1 << (remaining.bit_length() - 1)
                        chunks.append((color,) * size)
                        remaining -= size
                terms = set()
                for assignment in product(range(3), repeat=len(chunks)):
                    if len(set(assignment)) != 3:
                        continue
                    middle = tuple(c for bucket in range(3)
                                   for chunk, destination in zip(chunks, assignment)
                                   if destination == bucket for c in chunk)
                    terms.symmetric_difference_update((word[:start] + middle + word[end:],))
                row = 0
                for term in terms:
                    row ^= coordinate(term)
                insert_row(row, pivots)


def screen_products(counts, pivots):
    pairs = tuple(combinations(range(len(counts)), 2))
    examined = 0
    survivors = 0

    @cache
    def transition(prefix, a, b):
        extended = change_count(change_count(prefix, a, 1), b, 1)
        return tuple(project(word + (a, b), extended) ^ project(word + (b, a), extended)
                     for word in quotient(prefix).basis)

    @cache
    def completions(remaining):
        if not any(remaining):
            return 1
        return sum(completions(change_count(change_count(remaining, a, -1), b, -1))
                   for a, b in pairs if remaining[a] and remaining[b])

    def visit(prefix, remaining, coordinates, chosen):
        nonlocal examined, survivors
        if not coordinates:
            examined += completions(remaining)
            return
        if not any(remaining):
            examined += 1
            if reduce_row(coordinates, pivots):
                if survivors == 0:
                    print('First surviving pairs:', *chosen)
                survivors += 1
            return
        for a, b in pairs:
            if not (remaining[a] and remaining[b]):
                continue
            value = 0
            images = transition(prefix, a, b)
            for i in set_bits(coordinates):
                value ^= images[i]
            visit(change_count(change_count(prefix, a, 1), b, 1),
                  change_count(change_count(remaining, a, -1), b, -1),
                  value, chosen + ((a, b),))

    visit((0,) * len(counts), counts, 1, ())
    print(f'Surviving orders: {survivors} of {examined}')
    return survivors, examined


def commutator_coordinates(left_counts, left, right_counts, right, word_image):
    value = 0
    if left and right:
        left_basis = quotient(left_counts).basis
        right_basis = quotient(right_counts).basis
        for i in set_bits(left):
            for j in set_bits(right):
                value ^= word_image(left_basis[i], right_basis[j])
    return value


def balanced_bracket(leaves, colors):
    """Evaluate the balanced derived bracket in the arity-five quotient."""
    def bracket(left, right):
        left_counts, left_coordinates = left
        right_counts, right_coordinates = right
        counts = tuple(a + b for a, b in zip(left_counts, right_counts))
        value = commutator_coordinates(
            left_counts, left_coordinates, right_counts, right_coordinates,
            lambda a, b: project(a + b, counts) ^ project(b + a, counts),
        )
        return counts, value

    level = [(tuple(int(i == color) for i in range(colors)), 1) for color in leaves]
    while len(level) > 1:
        level = [bracket(a, b) for a, b in zip(level[::2], level[1::2])]
    return level[0][1]


def splits(counts, size):
    if not counts:
        if size == 0:
            yield ()
        return
    lower = max(0, size - sum(counts[1:]))
    for count in range(lower, min(counts[0], size) + 1):
        for suffix in splits(counts[1:], size - count):
            yield (count,) + suffix


@cache
def balanced_span(counts):
    """Return a basis of all balanced-bracket images of this multidegree."""
    degree = sum(counts)
    if degree == 1:
        return (1,)

    # Reuse the span for the same multiplicities with canonical color names.
    colors = tuple(sorted((i for i, count in enumerate(counts) if count),
                          key=lambda i: -counts[i]))
    canonical = tuple(counts[i] for i in colors)
    if canonical != counts:
        source = balanced_span(canonical)
        if not source:
            return ()
        basis = quotient(canonical).basis
        images = [project(tuple(colors[i] for i in word), counts) for word in basis]
        result = []
        for coordinate in source:
            value = 0
            for i in set_bits(coordinate):
                value ^= images[i]
            result.append(value)
        return tuple(result)

    pivots = {}

    @lru_cache(maxsize=16384)
    def word_image(a, b):
        return project(a + b, counts) ^ project(b + a, counts)

    for left_counts in splits(counts, degree // 2):
        right_counts = tuple(total - left for total, left in zip(counts, left_counts))
        if left_counts > right_counts:
            continue
        left = balanced_span(left_counts)
        right = balanced_span(right_counts)
        for i, a in enumerate(left):
            for b in right[i + 1:] if left_counts == right_counts else right:
                row = commutator_coordinates(left_counts, a, right_counts, b, word_image)
                insert_row(row, pivots)
    return tuple(pivots.values())


def streamed_coordinates(counts, folded):
    predecessors = [None] * len(counts)
    if folded:
        previous = {}
        for color, multiplicity in enumerate(counts):
            predecessors[color] = previous.get(multiplicity)
            previous[multiplicity] = color

    def visit(prefix, remaining, coordinates):
        if not any(remaining):
            yield coordinates
            return
        for color, count in enumerate(remaining):
            predecessor = predecessors[color]
            if not count:
                continue
            if (count == counts[color] and predecessor is not None
                    and remaining[predecessor] == counts[predecessor]):
                continue
            value = 0
            if coordinates:
                images = append_images(prefix, color)
                for i in set_bits(coordinates):
                    value ^= images[i]
            yield from visit(change_count(prefix, color, 1),
                             change_count(remaining, color, -1), value)

    yield from visit((0,) * len(counts), counts, 1)


def folded_coordinates(counts):
    pivots = equal_color_relations(counts)
    images = []
    dimension = 0
    for i in range(len(quotient(counts).basis)):
        if i in pivots:
            value = 0
            for j in set_bits(pivots[i] ^ (1 << i)):
                value ^= images[j]
        else:
            value = 1 << dimension
            dimension += 1
        images.append(value)
    return dimension, images


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('counts', nargs='+', type=int, help='positive color multiplicities')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true', help='write coordinates for the C++ checker')
    mode.add_argument('--screen-products', action='store_true', help='test products in this quotient')
    mode.add_argument('--balanced-bracket', metavar='COLORS',
                      help='evaluate a balanced bracket with comma-separated color labels')
    mode.add_argument('--balanced-span', action='store_true',
                      help='compute the span of all balanced brackets of this multidegree')
    parser.add_argument('--fold-equal-colors', action='store_true',
                        help='identify permutations of colors with equal multiplicity')
    samples = parser.add_mutually_exclusive_group()
    samples.add_argument('--top-block-rows', action='store_true',
                         help='sample top relations on words with one run per color')
    samples.add_argument('--block-context-rows', action='store_true',
                         help='sample every higher arity on words with one run per color')
    options = parser.parse_args()
    counts = tuple(options.counts)
    if min(counts) <= 0:
        parser.error('multiplicities must be positive')
    if options.emit and (len(counts) not in (4, 5) or sum(counts) > (16 if len(counts) == 5 else 15)):
        parser.error('coordinate export supports four colors through degree 15 or five through degree 16')
    if options.emit and len(counts) == 5 and not options.fold_equal_colors:
        parser.error('the five-color checker requires --fold-equal-colors')
    if (options.top_block_rows or options.block_context_rows) and not options.screen_products:
        parser.error('sampling block rows requires --screen-products')
    if options.fold_equal_colors and not (options.emit or options.screen_products):
        parser.error('--fold-equal-colors requires --emit or --screen-products')
    if options.screen_products and sum(counts) % 2:
        parser.error('pair products require even degree')
    if options.balanced_bracket:
        try:
            leaves = tuple(map(int, options.balanced_bracket.split(',')))
        except ValueError:
            parser.error('bracket colors must be comma-separated integers')
        n = len(leaves)
        if n < 2 or n & (n - 1) or len(leaves) != sum(counts) or (
            tuple(leaves.count(i) for i in range(len(counts))) != counts
        ):
            parser.error('bracket length must be a power of two and match the color counts')
        print(f'Arity-five bracket coordinates: {balanced_bracket(leaves, len(counts)):#x}')
        return


    if options.balanced_span:
        degree = sum(counts)
        if degree & (degree - 1):
            parser.error('the balanced span requires total degree a power of two')
        print(f'Arity-five balanced span dimension: {len(balanced_span(counts))}')
        return

    dimension = len(quotient(counts).basis)
    if options.emit:
        fold = options.fold_equal_colors
        if fold:
            dimension, images = folded_coordinates(counts)
        if dimension > 512:
            parser.error('coordinate export supports at most 512 free columns')
        print(*counts, dimension)
        mask = (1 << 64) - 1
        for coordinates in streamed_coordinates(counts, fold):
            if fold:
                folded = 0
                for i in set_bits(coordinates):
                    folded ^= images[i]
                coordinates = folded
            print(*(coordinates >> shift & mask for shift in range(0, dimension, 64)))
    else:
        columns = factorial(sum(counts))
        for count in counts:
            columns //= factorial(count)
        print(f'Counts {counts}, {columns} columns, arity-five dimension {dimension}.')
        if options.screen_products:
            pivots = equal_color_relations(counts) if options.fold_equal_colors else {}
            if options.fold_equal_colors:
                print(f'Dimension after equal-color renaming: {dimension - len(pivots)}')
            if options.top_block_rows or options.block_context_rows:
                old_rank = len(pivots)
                block_relations(counts, pivots, contexts=options.block_context_rows,
                                folded=options.fold_equal_colors)
                print(f'Sampled block rows add rank {len(pivots) - old_rank}.')
            screen_products(counts, pivots)


if __name__ == '__main__':
    main()
