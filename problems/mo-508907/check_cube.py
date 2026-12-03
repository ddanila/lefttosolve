"""Enumerate the rank-preserving cube maps and test their generated submonoid."""

from collections import deque
from functools import reduce
from itertools import permutations
from operator import or_
import sys


def rank_maps(n, max_rank=None):
    count = 1 << n
    order = sorted(
        (x for x in range(1, count - 1) if max_rank is None or x.bit_count() <= max_rank),
        key=int.bit_count,
    )
    levels = [[x for x in range(count) if x.bit_count() == k] for k in range(n + 1)]
    table = [0] * count
    table[-1] = count - 1

    def search(i):
        if i == len(order):
            yield bytes(table)
            return
        x = order[i]
        lower = 0
        for bit in range(n):
            if x >> bit & 1:
                lower |= table[x ^ (1 << bit)]
        for y in levels[x.bit_count()]:
            if y & lower == lower:
                table[x] = y
                yield from search(i + 1)

    return list(search(0))


def faces(n):
    for variables in range(1 << n):
        for fixed_ones in range(1 << n):
            if fixed_ones & variables:
                continue
            vertices = [fixed_ones | x for x in range(1 << n) if x & variables == x]
            atoms = [fixed_ones | 1 << bit for bit in range(n) if variables >> bit & 1]
            yield vertices, fixed_ones, atoms


def preserves_face_orders(mapping, cube_faces):
    for vertices, base, atoms in cube_faces:
        if len({mapping[x] for x in vertices}) != len(vertices):
            continue
        additions = [mapping[x] ^ mapping[base] for x in atoms]
        if additions != sorted(additions):
            return False
    return True


def symmetries(n):
    for p in permutations(range(n)):
        yield bytes(sum((x >> i & 1) << p[i] for i in range(n)) for x in range(1 << n))


def compose(f, g):
    return bytes(f[x] for x in g)


def generated(generators):
    seen = set(generators)
    queue = deque(seen)
    while queue:
        h = queue.popleft()
        for g in generators:
            r = compose(h, g)
            if r not in seen:
                seen.add(r)
                queue.append(r)
    return seen


def refines_fibres(g, f):
    values = {}
    for y, z in zip(g, f):
        if values.setdefault(y, z) != z:
            return False
    return True


def check(n):
    maps = rank_maps(n)
    cube_faces = list(faces(n))
    wide_maps = [f for f in maps if preserves_face_orders(f, cube_faces)]
    perms = list(symmetries(n))
    closure = generated(wide_maps + perms)
    missing = set(maps) - closure
    print(f"{n}: {len(maps)} cotransverse, {len(wide_maps)} wide, {len(closure)} generated")
    if not missing:
        return
    witness = min(missing)
    print("first missing:", list(witness))
    squares = [face for face in cube_faces if len(face[0]) == 4]
    candidates = [
        f for f in maps if len(set(f)) < len(f) and preserves_face_orders(f, squares)
    ]
    tested = [
        refines_fibres(g, compose(witness, p)) for p in perms for g in candidates
    ]
    print(f"{sum(tested)} fibre refinements among {len(tested)} tests for the first factor")
    if n == 4:
        check_reduced(witness)


def check_reduced(witness):
    """Test only the part of a first factor on ranks zero, one and two."""
    n = 4
    atoms = [1 << i for i in range(n)]
    pairs = [x for x in range(1 << n) if x.bit_count() == 2]
    triples = [x for x in range(1 << n) if x.bit_count() == 3]
    squares = [face for face in faces(n) if len(face[0]) == 4 and face[1].bit_count() <= 1]
    maps = rank_maps(n, max_rank=2)
    perms = list(symmetries(n))
    tested = survivors = 0
    for g in maps:
        if len({g[x] for x in atoms}) == n or not preserves_face_orders(g, squares):
            continue
        if any(
            reduce(or_, (g[x] for x in pairs if x & t == x)).bit_count() > 3
            for t in triples
        ):
            continue
        tested += 1
        for p in perms:
            if all(g[x] != g[y] or witness[p[x]] == witness[p[y]] for x in pairs for y in pairs):
                survivors += 1
    print(f"Reduced check: {len(maps)} partial tables, {tested} noninjective candidates, {survivors} refinements")


if __name__ == "__main__":
    for n in map(int, sys.argv[1:] or ("1", "2", "3", "4")):
        check(n)
