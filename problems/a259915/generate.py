"""Generate the Lean certificate from the OEIS A259915 b-file."""
from math import isqrt, prod
from pathlib import Path
import sys


def factor(n):
    factors = []
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
        p += 1
    if n > 1:
        factors.append((n, 1))
    return factors


def square_root(n):
    root = isqrt(n)
    if root * root != n:
        raise ValueError(f"{n} is not square")
    return root


def row(n, k):
    witness = factor(k)
    product = factor(n * k)
    phi_root = square_root(prod(p ** (e - 1) * (p - 1) for p, e in witness))
    sigma_root = square_root(prod(sum(p ** i for i in range(e + 1)) for p, e in product))
    return f"⟨{witness}, {product}, {phi_root}, {sigma_root}⟩"


def main(source):
    witnesses = dict(
        tuple(map(int, line.split()))
        for line in source.read_text().splitlines()
        if line.strip() and not line.lstrip().startswith("#")
    )
    primes = sorted({
        p for n in range(1, 141) for m in (witnesses[n], n * witnesses[n])
        for p, _ in factor(m)
    })
    alternatives = " | ".join(["h"] * len(primes))
    prime_table = f"""private def primeTable : List ℕ := {primes}

private theorem primeTable_sound {{p : ℕ}} (h : p ∈ primeTable) : p.Prime := by
  simp only [primeTable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with {alternatives} <;> subst p <;> norm_num"""
    template = Path(__file__).with_name("certificate-prefix.lean.in").read_text()
    print(template.replace("-- PRIME TABLE", prime_table))
    print("private def rows : ℕ → List Row")
    for block in range(14):
        entries = [row(n, witnesses[n]) for n in range(10 * block + 1, 10 * block + 11)]
        print(f"  | {block} => [")
        print(",\n".join(f"      {entry}" for entry in entries))
        print("    ]")
    print("  | _ => []")
    for block in range(14):
        print(f"""
private theorem chunk_{block} :
    (List.range 10).all (fun i => validRow (10 * {block} + 1 + i)
      ((rows {block}).getD i ⟨[], [], 0, 0⟩)) = true := by decide""")
    print("""
private theorem blocks (b : ℕ) (hb : b < 14) :
    (List.range 10).all (fun i => validRow (10 * b + 1 + i)
      ((rows b).getD i ⟨[], [], 0, 0⟩)) = true := by
  interval_cases b""")
    for block in range(14):
        print(f"  · exact chunk_{block}")
    print("""
theorem OMA.solution : OMA.R_oeis_a259915_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 10
  let i := (n - 1) % 10
  have hb : b < 14 := by dsimp [b]; omega
  have hi : i ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 10 * b + 1 + i = n := by dsimp [b, i]; omega
  have hv := List.all_eq_true.mp (blocks b hb) i hi
  change validRow (10 * b + 1 + i) ((rows b).getD i ⟨[], [], 0, 0⟩) = true at hv
  rw [he] at hv
  exact rowResult hv""")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
