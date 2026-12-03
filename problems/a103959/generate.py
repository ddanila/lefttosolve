"""Generate a Lean certificate from the OEIS A103959 b-file."""
from math import factorial, isqrt
from pathlib import Path
import sys

LIMIT = 27_449
BLOCK_SIZE = 250
PRIMALITY_LIMIT = 6_101_321


def primes_and_counts():
    sieve = bytearray(b"\x01") * (LIMIT + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(LIMIT) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((LIMIT - p * p) // p + 1)
    primes = [p for p, flag in enumerate(sieve) if flag]
    counts = [0]
    for flag in sieve:
        counts.append(counts[-1] + flag)
    return primes, counts


def main(source):
    table = dict(
        tuple(map(int, line.split()))
        for line in source.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    )
    primes, counts = primes_and_counts()
    if len(primes) != 3000 or primes[-1] != LIMIT:
        raise ValueError("Unexpected prime-count cutoff")
    witnesses = {prime: table[index] for index, prime in enumerate(primes, 1)}
    sys.set_int_max_str_digits(10_000)
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    template = template.replace("SMALL_FACTORIAL_LITERAL", str(factorial(isqrt(LIMIT))))
    print(template.replace("LARGE_FACTORIAL_LITERAL", str(factorial(isqrt(PRIMALITY_LIMIT)))))
    print("private theorem p0 : Nat.primeCounting' 0 = 0 := rfl")
    previous = 0
    for end in (*range(1000, LIMIT + 1, 1000), LIMIT + 1):
        print(f"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem p{end} : Nat.primeCounting' {end} = {counts[end]} :=
  step p{previous} (by decide)""")
        previous = end

    print("\nprivate def rows : ℕ → List (ℕ × ℕ)")
    for block in range(110):
        start = BLOCK_SIZE * block
        entries = [
            f"({x - start}, {witnesses[x]})"
            for x in range(start, start + BLOCK_SIZE)
            if x in witnesses
        ]
        print(f"  | {block} => [{', '.join(entries)}]")
    print("  | _ => []")
    print("""
private def pick (b i : ℕ) : ℕ := ((rows b).lookup i).getD 0

private def blockOK (b : ℕ) : Bool :=
  (List.range 250).all (fun i => valid (250 * b + i) (pick b i))""")
    for block in range(110):
        print(f"""
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem b{block} : blockOK {block} = true := by decide""")
    for group in range(11):
        first = 10 * group
        last = first + 9
        print(f"""
private theorem g{group} (b : ℕ) (hl : {first} ≤ b) (hu : b ≤ {last}) :
    blockOK b = true := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact b{block}")
    print("""
private theorem blocks (b : ℕ) (hb : b < 110) : blockOK b = true := by
  let g := b / 10
  have hg : g < 11 := by dsimp [g]; omega
  have hl : 10 * g ≤ b := by dsimp [g]; omega
  have hu : b ≤ 10 * g + 9 := by dsimp [g]; omega
  clear_value g
  interval_cases g""")
    for group in range(11):
        print(f"  · exact g{group} b (by omega) (by omega)")

    print("""
theorem OMA.solution : OMA.R_oeis_a103959_R1.H1 := by
  intro n hn hmax
  let x := OMA.S_oeis_a103959.prime n
  have hx : x ≤ 27449 := by
    have hc : n - 1 < Nat.count Nat.Prime 27450 :=
      (show n - 1 < Nat.primeCounting' 27450 by rw [p27450]; omega)
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hc)
  have hp : x.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  let b := x / 250
  let i := x % 250
  have hb : b < 110 := by dsimp [b]; omega
  have hi : i ∈ List.range 250 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 250 * b + i = x := by dsimp [b, i]; omega
  have hv := List.all_eq_true.mp (blocks b hb) i hi
  change valid (250 * b + i) (pick b i) = true at hv
  rw [he] at hv
  exact ⟨_, valid_sound hx hp hv⟩""")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
