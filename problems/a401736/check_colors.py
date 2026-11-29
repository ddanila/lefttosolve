"""Check first appearances in the greedy square coloring."""

from argparse import ArgumentParser


def diagonal_records(last):
    rows = [[0] * (last + 1) for _ in range(last + 1)]
    records = [0]
    diagonal_max = 0
    for x in range(1, last + 1):
        for y in range(x + 1):
            excluded = set()
            row = rows[x]
            for side in range(1, y + 1):
                earlier = rows[x - side]
                c = earlier[y]
                if c == row[y - side] == earlier[y - side]:
                    excluded.add(c)
            c = 0
            while c in excluded:
                c += 1
            rows[x][y] = rows[y][x] = c
            if c > diagonal_max:
                if y != x or c != diagonal_max + 1:
                    raise AssertionError((x, y, c, diagonal_max))
                diagonal_max = c
                records.append(x)
    return records


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int, nargs="?", default=512)
    args = parser.parse_args()
    if args.last < 0:
        parser.error("last must be nonnegative")
    records = diagonal_records(args.last)
    print(f"Checked every cell through coordinate {args.last}.")
    print(f"First appearances by color: {records}")


if __name__ == "__main__":
    main()
