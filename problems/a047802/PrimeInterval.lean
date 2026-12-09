import Mathlib

namespace OMA.A047802

private def Valid (bound : ℕ) (start : ℕ) : List ℕ → Prop
  | [] => bound ≤ start
  | p :: ps => p.Prime ∧ start < p ∧ 50 * p ≤ 51 * start ∧ Valid bound p ps

private theorem covers {bound start x : ℕ} {ps : List ℕ} (h : Valid bound start ps)
    (hx : start ≤ x) (hb : x < bound) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 50 * p ≤ 51 * x := by
  induction ps generalizing start with
  | nil =>
    have : bound ≤ start := h
    omega
  | cons p ps ih =>
    obtain ⟨hp, _, hratio, rest⟩ := h
    by_cases hxp : x < p
    · exact ⟨p, hp, hxp, by omega⟩
    · exact ih rest (by omega)

private def ladder : List ℕ :=
  [3637, 3709, 3779, 3853, 3929, 4007, 4079, 4159, 4241, 4297,
   4373, 4457, 4523, 4603, 4691, 4783, 4877, 4973, 5059, 5153,
   5237, 5333, 5437, 5531, 5641, 5749, 5861, 5953, 6067, 6173,
   6287, 6397, 6521, 6637, 6763, 6883, 7019, 7159, 7297, 7433,
   7577, 7727, 7879, 8017, 8171, 8329, 8467, 8629, 8783, 8951,
   9127, 9293, 9473, 9661, 9851, 10039, 10223, 10427, 10631, 10837,
   11047, 11261, 11483, 11701, 11933, 12163, 12401, 12647, 12899, 13151,
   13411, 13679, 13933, 14207, 14489, 14771, 15061, 15361, 15667, 15973,
   16273, 16573, 16903, 17239, 17581, 17929, 18287, 18637, 19009, 19387,
   19763, 20149, 20551, 20959, 21377, 21803, 22229, 22669, 23117, 23567,
   24029, 24509, 24989, 25471, 25969, 26479, 26993, 27529, 28069, 28627,
   29191, 29761, 30347, 30949, 31567, 32191, 32833, 33487, 34147, 34819,
   35509, 36217, 36931, 37663, 38393, 39157, 39937, 40709, 41521, 42349,
   43189, 44041, 44917, 45779, 46691, 47623, 48571, 49537, 50527, 51521,
   52543, 53593, 54647, 55733, 56843, 57977, 59123, 60293, 61493, 62701,
   63949, 65213, 66509, 67829, 69163, 70537, 71947, 73379, 74843, 76333,
   77849, 79399, 80963, 82571, 84221, 85903, 87613, 89363, 91141, 92959,
   94811, 96703, 98627, 100591, 102593, 104639, 106727, 108827, 110989, 113189,
   115429, 117731, 120079, 122477, 124919, 127403, 129937, 132533, 135181, 137873,
   140629, 143419, 146273, 149197, 152147, 155171, 158269, 161411, 164627, 167917,
   171271, 174679, 178169, 181729, 185363, 189067, 192847, 196699, 200609, 204613,
   208699, 212869, 217121, 221461, 225889, 230393, 234989, 239671, 244463, 249341,
   254299, 259381, 264559, 269791, 275183, 280681, 286289, 291997, 297833, 303781,
   309853, 316037, 322351, 328789, 335347, 342049, 348889, 355853, 362969, 370217,
   377617, 385159, 392857, 399989]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem ladder_valid : Valid 396738 3570 ladder := by
  norm_num [ladder, Valid]

theorem bounded_prime_interval {x : ℕ} (hx : 3570 ≤ x) (hb : x < 396738) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ 50 * p ≤ 51 * x :=
  covers ladder_valid hx hb

theorem prime_interval_of_dusart
    (tail : ∀ x : ℕ, 396738 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log (x : ℝ) ^ 2))) :
    ∀ x : ℕ, 3570 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 50 * p ≤ 51 * x := by
  intro x hx
  by_cases hb : x < 396738
  · exact bounded_prime_interval hx hb
  · obtain ⟨p, hp, hxp, hupper⟩ := tail x (by omega)
    have hlog : 5 < Real.log (x : ℝ) := by
      have hpow : (1024 : ℝ) = 2 ^ 10 := by norm_num
      have hbase : 5 < Real.log (1024 : ℝ) := by
        rw [hpow, Real.log_pow]
        have htwo : (1 : ℝ) / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        norm_num only [Nat.cast_ofNat]
        linarith only [htwo]
      exact hbase.trans (Real.log_lt_log (by norm_num) (by exact_mod_cast (show 1024 < x by omega)))
    have hdenom : (50 : ℝ) ≤ 25 * Real.log (x : ℝ) ^ 2 := by nlinarith
    have hfrac : 1 / (25 * Real.log (x : ℝ) ^ 2) ≤ (1 : ℝ) / 50 :=
      one_div_le_one_div_of_le (by norm_num) hdenom
    refine ⟨p, hp, hxp, ?_⟩
    have hxreal : 0 ≤ (x : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hfrac 1) hxreal
    exact_mod_cast (show 50 * (p : ℝ) ≤ 51 * (x : ℝ) by linarith)

theorem prime_interval_of_theta
    (tail : ∀ t : ℝ, 396738 ≤ t → |Chebyshev.theta t - t| ≤ (9 / 1000 : ℝ) * t) :
    ∀ x : ℕ, 3570 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ 50 * p ≤ 51 * x := by
  intro x hx
  by_cases hb : x < 396738
  · exact bounded_prime_interval hx hb
  · let y : ℝ := (51 / 50 : ℝ) * x
    have hx0 : (396738 : ℝ) ≤ x := by exact_mod_cast (show 396738 ≤ x by omega)
    have hxy : (x : ℝ) ≤ y := by dsimp [y]; linarith
    have hxθ := (abs_le.mp (tail x hx0)).2
    have hyθ := (abs_le.mp (tail y (hx0.trans hxy))).1
    have hθ : Chebyshev.theta x < Chebyshev.theta y := by
      dsimp [y] at *
      linarith
    by_contra! hnone
    have heq : Nat.primesLE ⌊y⌋₊ = Nat.primesLE x := by
      ext p
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle, hp⟩
        refine ⟨?_, hp⟩
        by_contra! hxp
        have hcast : (p : ℝ) ≤ y :=
          (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
        have hbound : 50 * p ≤ 51 * x := by
          exact_mod_cast (show 50 * (p : ℝ) ≤ 51 * (x : ℝ) by dsimp [y] at hcast; linarith)
        exact (not_lt_of_ge hbound) (hnone p hp hxp)
      · rintro ⟨hle, hp⟩
        exact ⟨hle.trans ((Nat.le_floor_iff (by linarith)).mpr hxy), hp⟩
    rw [Chebyshev.theta_eq_sum_primesLE_log x, Chebyshev.theta_eq_sum_primesLE y, heq] at hθ
    exact (lt_irrefl _) hθ

end OMA.A047802
