import QuarticPairing
import Mathlib.Tactic.NormNum.Prime

namespace OMA.A284760

open Finset

set_option maxRecDepth 32768 in
private theorem repeated_6263_upper_sum :
    (∑ i ∈ range 6263, modularPower (6263 ^ 4) i 129011580838) % (6263 ^ 4) = 193094445489342 := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem repeated_6263_lower_sum :
    (∑ i ∈ range 6263, modularPower (6263 ^ 2) i 129011580836) % (6263 ^ 2) = 3200393 := by
  decide +kernel

private theorem repeated_6263_residue_nonzero :
    (6 : ZMod (6263 ^ 5)) * rangeMoment (ZMod (6263 ^ 5)) (6263 ^ 2) 129011580838 ≠ 0 := by
  let : Fact (Nat.Prime 6263) := ⟨by norm_num⟩
  let R := ZMod (6263 ^ 5)
  have hc := square_prime_moment_mod_fifth 6263 129011580838 (by decide) (by decide) (by decide)
  have hu := scaled_moment_eq_of_modular_sum 6263 1 4 129011580838 193094445489342 repeated_6263_upper_sum
  have hl := scaled_moment_eq_of_modular_sum 6263 3 2 129011580836 3200393 repeated_6263_lower_sum
  change (6263 : R) ^ 1 * rangeMoment R 6263 129011580838 = _ at hu
  rw [pow_one] at hu
  change (6263 : R) ^ 3 * rangeMoment R 6263 129011580836 = _ at hl
  have he : (6 : R) * rangeMoment R (6263 ^ 2) 129011580838 = (4847 : R) * (6263 : R) ^ 4 := by
    change (6 : R) * rangeMoment R (6263 ^ 2) 129011580838 = _ at hc
    calc
      _ = 6 * ((6263 : R) * rangeMoment R 6263 129011580838) +
          (129011580838 : R) * (129011580837 : R) * ((6263 : R) ^ 2 - 1) *
          ((6263 : R) ^ 3 * rangeMoment R 6263 129011580836) := by linear_combination hc
      _ = _ := by rw [hu, hl]; decide +kernel
  rw [he]
  decide +kernel

/-- An exact squared factor of 6263 cannot pass the quartic test in its
numerically surviving prime-cube class. -/
theorem not_quartic_zero_of_exact_6263_square_in_class (n t : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (ht : 0 < t)
    (hfactor : n = 6263 ^ 2 * t) (htp : t.Coprime 6263) (hclass : n ≡ 3289 [MOD 6262]) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  let : Fact (Nat.Prime 6263) := ⟨by norm_num⟩
  have hleft : n ≡ 129011580841 [MOD 6263 ^ 2] := by
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨t, hfactor⟩).trans (by decide : 129011580841 ≡ 0 [MOD 6263 ^ 2]).symm
  have hright : n ≡ 129011580841 [MOD 6262] := hclass.trans (by decide)
  have hall := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (6263 ^ 2).Coprime 6262)).mp
    ⟨hleft, hright⟩
  have hsub := hall.sub (by omega : 3 ≤ n) (by decide : 3 ≤ 129011580841) (Nat.ModEq.refl 3)
  have hres : (n - 3) % (6263 ^ 2 * (6263 - 1)) = 129011580838 := by
    change (n - 3) % (6263 ^ 2 * 6262) = 129011580838 % (6263 ^ 2 * 6262) at hsub
    simpa only [Nat.mod_eq_of_lt (by decide : 129011580838 < 6263 ^ 2 * 6262)] using hsub
  apply not_quartic_zero_of_square_prime_fifth_residue n 6263 t hn ho (by decide) ht hfactor htp
  · rw [hres]; decide
  · rw [hres]; decide
  · rw [hres]; exact repeated_6263_residue_nonzero

end OMA.A284760
