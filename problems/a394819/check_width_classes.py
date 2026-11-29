"""Compare the canonical expression classes at widths six and seven."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product

from check import canonical, faro, patterns


@cache
def tree_images(blocks):
    """Evaluate the same ordered tree at both widths, before normalization."""
    if blocks == 1:
        return [(bytes(6), bytes(7))]
    result = []
    for left_size in range(1, blocks):
        right_size = blocks - left_size
        shift = bytes((label + left_size) % 256 for label in range(256))
        allow_faro = left_size % right_size == 0 or right_size % left_size == 0
        for left, right in product(tree_images(left_size), tree_images(right_size)):
            shifted = tuple(word.translate(shift) for word in right)
            result.append(tuple(a + b for a, b in zip(left, shifted, strict=True)))
            if allow_faro:
                result.append(tuple(faro(a, b) for a, b in zip(left, shifted, strict=True)))
    return result


def component_sizes(forward, backward):
    """Count component sizes by the number of classes on each side."""
    components = Counter()
    while forward:
        _, pending = forward.popitem()
        pending = list(pending)
        left_count, right_count = 1, 0
        while pending:
            incoming = backward.pop(pending.pop(), None)
            if incoming is None:
                continue
            right_count += 1
            for left in incoming:
                neighbors = forward.pop(left, None)
                if neighbors is not None:
                    left_count += 1
                    pending.extend(neighbors)
        components[left_count, right_count] += 1
    return components


def rotation_images(blocks):
    """Move a constant end block across a shuffle with a one-block input."""
    shift = bytes((label + 2) % 256 for label in range(256))
    for middle in tree_images(blocks - 3):
        pair = []
        for width, word in zip((6, 7), middle, strict=True):
            first, short, last = (bytes([label]) * width for label in (0, 1, blocks - 1))
            inner = word.translate(shift)
            prepend = first + faro(short, inner + last)
            append = faro(first + inner, short) + last
            pair.append((canonical(prepend), canonical(append)))
        yield pair


def split_context_images():
    """Extend the width-six eight-block rotation by one constant block."""
    for pair in rotation_images(8):
        alternatives = []
        for width, words in zip((6, 7), pair, strict=True):
            extra = bytes([8]) * width
            alternatives.append(tuple(
                (canonical(extra + word), canonical(word + extra),
                 canonical(faro(extra, word)), canonical(faro(word, extra)))
                for word in words
            ))
        for index in range(4):
            yield tuple(tuple(outputs[index] for outputs in words) for words in alternatives)


def nested_rotation_images():
    """Move a constant block across two consecutive single-block shuffles."""
    shift = bytes((label + 3) % 256 for label in range(256))
    for middle in tree_images(5):
        pair = []
        for width, word in zip((6, 7), middle, strict=True):
            first, outer, inner, last = (bytes([label]) * width for label in (0, 1, 2, 8))
            body = word.translate(shift)
            prepend = first + faro(outer, faro(inner, body + last))
            append = faro(faro(first + body, inner), outer) + last
            if width == 6:
                assert prepend == faro(faro(first + body, outer), inner) + last
            pair.append((canonical(prepend), canonical(append)))
        yield pair


def verify_splits(forward):
    expected = {word: others for word, others in forward.items() if len(others) > 1}

    def check_family(images):
        observed = set()
        for (left, right), (split_left, split_right) in images:
            assert left == right
            assert split_left != split_right
            assert expected[left] == {split_left, split_right}
            observed.add(left)
        return observed

    context = check_family(split_context_images())
    nested = check_family(nested_rotation_images())
    assert context.isdisjoint(nested)
    assert context | nested == expected.keys()
    return len(context), len(nested)


def compare(blocks):
    forward, backward = defaultdict(set), defaultdict(set)
    for left, right in tree_images(blocks):
        left, right = canonical(left), canonical(right)
        forward[left].add(right)
        backward[right].add(left)
    assert forward.keys() == patterns(blocks, 6)
    assert backward.keys() == patterns(blocks, 7)
    collisions = forward if blocks == 8 else backward
    unchanged = backward if blocks == 8 else forward
    same_width = blocks - 8
    rotation = defaultdict(set)
    for pair in rotation_images(blocks):
        a, b = pair[same_width]
        assert a == b
        c, d = pair[1 - same_width]
        assert c != d
        assert a in unchanged[c] and a in unchanged[d]
        rotation[a].update((c, d))
    assert dict(rotation) == {word: others for word, others in collisions.items()
                              if len(others) > 1}
    splits = verify_splits(forward) if blocks == 9 else None
    return component_sizes(forward, backward), len(rotation), splits


if __name__ == "__main__":
    for blocks in (8, 9):
        components, rotations, splits = compare(blocks)
        print(blocks, sorted(components.items()), "rotation collisions", rotations)
        if splits is not None:
            print("nine-block splits from extensions and nested rotations", splits)
