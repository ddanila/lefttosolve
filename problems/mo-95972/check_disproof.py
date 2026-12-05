"""Finite exact regressions for the universal matrix proof in README.md."""

from itertools import product


def rank(vectors):
    basis = {}
    for vector in vectors:
        while vector:
            pivot = vector.bit_length()
            if pivot not in basis:
                basis[pivot] = vector
                break
            vector ^= basis[pivot]
    return len(basis)


def action(radical, top, covectors):
    return sum((sum((row[i] & radical).bit_count() for i in range(len(row)) if top >> i & 1) % 2)
               << index for index, row in enumerate(covectors))


SOURCE = ((1, 4, 6), (2, 8, 0))
TARGET = ((6, 11), (0, 0), (0, 0))


def relation_rank(relations, covectors):
    columns = len(relations[0])
    top_dimension, socle_dimension = len(covectors[0]), len(covectors)
    return rank(
        sum(action(row[column], 1 << top, covectors) << (i * socle_dimension)
            for i, row in enumerate(relations))
        for column in range(columns) for top in range(top_dimension)
    )


def main():
    for a, b, c, d in product(range(16), repeat=4):
        relations = ((a, b), (c, d))
        assert relation_rank(relations, SOURCE) >= relation_rank(relations, TARGET)

    witness = ((1, 4), (2, 8))
    assert relation_rank(witness, tuple(row[:2] for row in SOURCE)) == 1
    # In N, use the low two bits for the top and the next three for the socle.
    # A hyperplane is a submodule exactly when its covector kills the action image,
    # which is the socle direction at bit 2.
    coatoms = [f for f in range(1, 32) if f & 4 == 0]
    for functional in coatoms:
        vectors = [v for v in range(32) if (functional & v).bit_count() % 2 == 0]
        assert len(vectors) == 16
        columns = (
            sum(action(row[j], v & 3, TARGET) << (3 * i) for i, row in enumerate(witness))
            for j in range(2) for v in vectors
        )
        assert rank(columns) == 2

    print(f"65,536 relation matrices and all {len(coatoms)} target coatoms checked")


if __name__ == "__main__":
    main()
