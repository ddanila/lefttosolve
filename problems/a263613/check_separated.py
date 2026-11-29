"""Check two-block roots with bounded coefficients and arbitrarily large gaps."""

from flint import fmpz

from check import reverse_base4


def is_power_of_four(value):
    while value % 4 == 0:
        value //= 4
    return value == 1


def main():
    max_coefficient = 1_000_000
    pairs = 0
    accepted = 0
    for front in range(1, max_coefficient + 1):
        front_cube = front**3
        width = (front_cube.bit_length() + 1) // 2
        back_cube = reverse_base4(front_cube, width)
        if back_cube % 2 == 0:
            continue
        back = int(fmpz(back_cube).root(3))
        if back > max_coefficient or back**3 != back_cube:
            continue
        pairs += 1
        front_middle = 3 * front**2 * back
        back_middle = 3 * front * back**2
        if max(front_middle, back_middle) >= 4**width:
            continue
        if reverse_base4(front_middle, width) != back_middle:
            continue
        if back != 1 or not is_power_of_four(front):
            raise SystemExit(f"Unexpected separated-block coefficients: {front}, {back}")
        accepted += 1
    print(f"{pairs} pairs with reversed terminal cubes, {accepted} surviving middle blocks.")
    print("Every surviving pair yields a root of the form 4^j + 1.")


if __name__ == "__main__":
    main()
