"""Generate the Lean witness table for A248036 R1.H1."""


def main():
    bound = 130_253
    divisor_sums = [0] * (bound + 1)
    for divisor in range(1, bound + 1):
        for multiple in range(divisor, bound + 1, divisor):
            divisor_sums[multiple] += divisor

    squares = [value * value for value in divisor_sums]
    witnesses = []
    for n in range(1, 901):
        witness = next(
            m for m in range(1, bound + 1)
            if (squares[m] + squares[n]) % (m + n) == 0
        )
        witnesses.append(witness)

    print("private def witnesses : Array ℕ := #[")
    for start in range(0, len(witnesses), 20):
        row = ", ".join(map(str, witnesses[start:start + 20]))
        suffix = "," if start + 20 < len(witnesses) else "]"
        print(f"  {row}{suffix}")


if __name__ == "__main__":
    main()
