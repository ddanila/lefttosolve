"""Generate the block certificate for OEIS A332018 R1.H1."""
from pathlib import Path


def main():
    print(Path(__file__).with_name("certificate-prefix.lean.in").read_text())
    for block in range(100):
        print(f"""
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem b{block} : checkedBlock {block} = true := by decide""")

    for group in range(10):
        first = 10 * group
        last = first + 9
        print(f"""
private theorem g{group} (b : ℕ) (hl : {first} ≤ b) (hu : b ≤ {last}) :
    checkedBlock b = true := by
  interval_cases b""")
        for block in range(first, last + 1):
            print(f"  · exact b{block}")

    print("""
private theorem blocks (b : ℕ) (hb : b < 100) : checkedBlock b = true := by
  let g := b / 10
  have hg : g < 10 := by dsimp [g]; omega
  have hl : 10 * g ≤ b := by dsimp [g]; omega
  have hu : b ≤ 10 * g + 9 := by dsimp [g]; omega
  clear_value g
  interval_cases g""")
    for group in range(10):
        print(f"  · exact g{group} b (by omega) (by omega)")
    print("""
theorem OMA.solution : OMA.R_oeis_a332018_R1.H1 := by
  intro n hn hmax
  let b := (n - 1) / 100
  let i := (n - 1) % 100
  have hb : b < 100 := by dsimp [b]; omega
  have hi : i ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he : 100 * b + 1 + i = n := by dsimp [b, i]; omega
  have hv := List.all_eq_true.mp (blocks b hb) i hi
  change settles 36 (100 * b + 1 + i) = true at hv
  rw [he] at hv
  obtain ⟨k, hk⟩ := settles_sound 36 n hv
  exact ⟨k, 1, by decide, by rw [Function.iterate_succ_apply', hk, fixed]⟩""")


if __name__ == "__main__":
    main()
