import Expansion
import Seed
import Exponents

/- Compare the prime count in the cited paper with the finite sample in the
   authors' code. The endpoints exclude m and include the floor of shortEnd. -/
open GoldenExpansion

theorem sample_eq_pi_difference (m : ℕ) :
    (sample m).card = Nat.primeCounting ⌊shortEnd m⌋₊ - Nat.primeCounting m := by
  have large : m ≤ ⌊shortEnd m⌋₊ := by
    apply Nat.le_floor
    exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have incl : Nat.primesLE m ⊆ Nat.primesLE ⌊shortEnd m⌋₊ := by
    intro q hq
    obtain ⟨le, hp⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨le.trans large, hp⟩
  have eq : sample m = Nat.primesLE ⌊shortEnd m⌋₊ \ Nat.primesLE m := by
    ext q
    simp only [sample, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · exact fun ⟨p, h⟩ => ⟨p, fun q' => (not_le_of_gt h) q'.1⟩
    · exact fun ⟨p, h⟩ => ⟨p, lt_of_not_ge fun le => h ⟨le, p.2⟩⟩
  rw [eq, Finset.card_sdiff_of_subset incl,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

theorem check_exponent :
    (5 / 4 : ℝ) - 2 * (3 / 8) + 1 / 100 = 51 / 100 := by norm_num

theorem h2_check : Matomaki10 → OMA.R_oeis_a382261_R1.H2 :=
  expansion_of_matomaki

theorem root_check (h : Matomaki10) : type_of% @OMA.S_oeis_a382261.main :=
  OMA.R_oeis_a382261_R1.main OMA.solution (h2_check h)

#print axioms sample_eq_pi_difference
#print axioms check_exponent
#print axioms GoldenExpansion.expansion_of_matomaki
#print axioms h2_check
#print axioms OMA.solution
#print axioms root_check
#print axioms band_exponents
