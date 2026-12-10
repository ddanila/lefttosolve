"""Generate a sliced Lean residue certificate for one prime base."""

import argparse
from math import prod

from check_residue_cover import primes_up_to


def generate(base, limit):
    primes = primes_up_to(limit)
    if base < 29 or base not in primes:
        raise ValueError("the base must be a prime at least 29 within the sieve")
    modulus = base * base
    bound = min(limit, prod(p for p in primes if p < base))
    values = [0] * modulus
    for p in primes:
        if p + modulus > bound:
            break
        residue = p % modulus
        if residue % base and not values[residue]:
            values[residue] = p
    if any(residue % base and not p for residue, p in enumerate(values)):
        raise ValueError("the sieve did not cover all reduced residues")

    print("import A394500MediumCover\n\nnamespace A394500")
    starts = list(range(0, modulus, 120))
    for start in starts:
        chunk = values[start:start + 120]
        rows = [", ".join(map(str, chunk[i:i + 17])) for i in range(0, len(chunk), 17)]
        print(f"\nprivate theorem checked{start} : verifySlice {base} {bound} {start} #["
              + ",\n  ".join(rows) + "] = true := by\n  decide +kernel")

    print(f"""
set_option maxRecDepth 4096 in
theorem cover{base} (a : ℕ) (ha : a < {base} ^ 2) (hd : ¬ {base} ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p % {base} ^ 2 = a ∧ p + {base} ^ 2 ≤ primorial {base - 1} := by
  suffices ∃ p : ℕ, p.Prime ∧ p % {base} ^ 2 = a ∧ p + {base} ^ 2 ≤ {bound} by
    obtain ⟨p, hp, hm, hb⟩ := this
    exact ⟨p, hp, hm, hb.trans (by decide : {bound} ≤ primorial {base - 1})⟩""")
    for start in starts[:-1]:
        end = start + 120
        print(f"  by_cases h{start} : a < {end}\n"
              f"  · exact witness_of_slice checked{start} (by omega) (by change a < {end}; omega) hd")
    print(f"  exact witness_of_slice checked{starts[-1]} (by omega) "
          f"(by change a < {modulus}; omega) hd\n\n"
          f"#print axioms cover{base}\n\nend A394500")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("--limit", type=int, default=100_000)
    args = parser.parse_args()
    generate(args.base, args.limit)
