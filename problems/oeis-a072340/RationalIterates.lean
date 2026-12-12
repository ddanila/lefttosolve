import OMAReductions.R_oeis_a072340_R1
import TernaryLifts

namespace A072340

open OMA.S_oeis_a072340 (f)

/-- The rational and numerator iterates agree until the first integer is reached. -/
theorem rational_iterate_eq (n j : ℕ) (h : ∀ i < j, (g^[i] n) % 3 ≠ 0) :
    f^[j] ((n : ℚ) / 3) = ((g^[j] n : ℕ) : ℚ) / 3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (by omega)),
      Function.iterate_succ_apply']
    exact OMA.R_oeis_a072340_R1.f_third _ (h j (Nat.lt_succ_self j))

/-- The arithmetic condition used by the lifting argument is exactly
nonintegrality of all the rational iterates in the prefix. -/
theorem rational_prefix_iff (n j : ℕ) :
    (∀ i < j, (f^[i] ((n : ℚ) / 3)).den ≠ 1) ↔
      ∀ i < j, (g^[i] n) % 3 ≠ 0 := by
  have den_iff (a : ℕ) : (((a : ℚ) / 3).den = 1) ↔ a % 3 = 0 := by
    exact (Rat.den_div_natCast_eq_one_iff a 3 (by decide)).trans Nat.dvd_iff_mod_eq_zero
  induction j with
  | zero => simp
  | succ j ih =>
    constructor
    · intro h
      have hp := ih.mp (fun i hi => h i (by omega))
      intro i hi
      by_cases hij : i < j
      · exact hp i hij
      · have he : i = j := by omega
        subst i
        have hlast := h j (Nat.lt_succ_self j)
        rw [rational_iterate_eq n j hp] at hlast
        exact fun hz => hlast ((den_iff _).mpr hz)
    · intro h
      have hp := ih.mpr (fun i hi => h i (by omega))
      intro i hi
      by_cases hij : i < j
      · exact hp i hij
      · have he : i = j := by omega
        subst i
        rw [rational_iterate_eq n j (fun i hi => h i (by omega))]
        exact fun hz => h j (Nat.lt_succ_self j) ((den_iff _).mp hz)

/-- The termination conjecture can be expressed entirely in terms of the
integer numerator recurrence. -/
theorem reaches_integer_iff (n : ℕ) :
    (∃ i : ℕ, (f^[i] ((n : ℚ) / 3)).den = 1) ↔
      ∃ i : ℕ, (g^[i] n) % 3 = 0 := by
  constructor <;> rintro ⟨i, hi⟩ <;> by_contra! hnone
  · have hp := (rational_prefix_iff n (i + 1)).mpr (fun t _ => hnone t)
    exact hp i (Nat.lt_succ_self i) hi
  · have hp := (rational_prefix_iff n (i + 1)).mp (fun t _ => hnone t)
    exact hp i (Nat.lt_succ_self i) hi

/-- Within every class containing a surviving prefix there are inputs
whose rational stopping time exceeds any prescribed finite bound. -/
theorem rational_arbitrarily_long_in_class (n j : ℕ)
    (h : ∀ i < j, (f^[i] ((n : ℚ) / 3)).den ≠ 1) (extra : ℕ) :
    ∃ m ≥ n, m ≡ n [MOD 3 ^ j] ∧ ∀ i < j + extra, (f^[i] ((m : ℚ) / 3)).den ≠ 1 := by
  obtain ⟨m, hm, hc, hp⟩ := arbitrarily_long_in_class j n ((rational_prefix_iff n j).mp h) extra
  exact ⟨m, hm, hc, (rational_prefix_iff m (j + extra)).mpr hp⟩

end A072340
