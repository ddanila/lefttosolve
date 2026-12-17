"""Certify a non-dyadic eventual period directly from the square recurrence."""


def rectangle(last_row, width):
    rows = []
    for x in range(last_row + 1):
        row = []
        for y in range(width):
            excluded = set()
            for d in range(1, min(x, y) + 1):
                c = row[y - d]
                if rows[x - d][y] == c == rows[x - d][y - d]:
                    excluded.add(c)
            color = 0
            while color in excluded:
                color += 1
            row.append(color)
        rows.append(row)
    return rows


def certify(rows, period, prime_divisors):
    # The state is the last h complete columns, h = maximum side length.
    h = len(rows) - 1
    end = len(rows[0]) - period
    start = end - h
    assert start >= 0
    assert all(r[start:end] == r[start + period:end + period] for r in rows)
    while start and all(r[start-1] == r[start-1 + period] for r in rows):
        start -= 1
    print(f'Rows 0..{h} repeat from column {start} with period {period}')
    for p in prime_divisors:
        step = period // p
        r = rows[-1]
        j = next(j for j in range(start, start + period)
                 if r[j] != r[start + (j - start + step) % period])
        print(f'  row {h}, shift {step}, column {j}: '
              f'{r[j]} vs {r[start + (j - start + step) % period]}')


if __name__ == '__main__':
    grid = rectangle(79, 14000)
    certify(grid[:79], 2048, [2])
    certify(grid, 6144, [2, 3])
    assert [grid[79][j] for j in (6575, 9647, 6579, 8627)] == [2, 3, 2, 4]
