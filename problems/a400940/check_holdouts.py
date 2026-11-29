"""Reproduce the early holdout records of the halving Recamán walk."""


def main():
    position = 1
    seen = {position}
    holdout = 2
    records = [(1, 1)]
    for index in range(2, 1_000_001):
        half = position // 2
        position = half if position % 2 == 0 and half not in seen else position + index
        seen.add(position)
        if position == holdout:
            records.append((position, index))
            while holdout in seen:
                holdout += 1
    assert records == [(1, 1), (2, 102), (12, 333), (13, 122524)]
    assert holdout == 51
    print(f"First occurrence records: {records}")
    print(f"Least missing integer after one million terms: {holdout}")


if __name__ == "__main__":
    main()
