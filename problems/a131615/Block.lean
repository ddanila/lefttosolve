import Mathlib.Tactic

namespace A131615

def suffixModulus : Nat := 10 ^ 208

def hasSeven (fuel value : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 => value % 10 == 7 || hasSeven fuel (value / 10)

def scan (length value : Nat) : Bool :=
  match length with
  | 0 => true
  | length + 1 =>
    if hasSeven 208 value then scan length ((3 * value) % suffixModulus) else false

private theorem hasSeven_sound (fuel value : Nat) (h : hasSeven fuel value = true) :
    ∃ i < fuel, value / 10 ^ i % 10 = 7 := by
  induction fuel generalizing value with
  | zero => simp [hasSeven] at h
  | succ fuel ih =>
    simp only [hasSeven, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with hd | ht
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using hd⟩
    · obtain ⟨i, hi, hd⟩ := ih _ ht
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hd

private theorem digit_of_suffix (value i : Nat) (hi : i < 208)
    (h : (value % suffixModulus) / 10 ^ i % 10 = 7) :
    7 ∈ Nat.digits 10 value := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 208 = i + (j + 1) := ⟨207 - i, by omega⟩
  unfold suffixModulus at h
  rw [hj, pow_add, Nat.mod_mul_right_div_self, pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10 ^ j))] at h
  have hd := (Nat.getD_digits value i (by decide : 2 ≤ 10)).trans h
  by_cases hn : i < (Nat.digits 10 value).length
  · simp only [List.getD_eq_getElem?_getD, getElem?_pos, hn, Option.getD_some] at hd
    exact hd ▸ List.getElem_mem hn
  · simp [List.getD_eq_getElem?_getD, getElem?_neg, hn] at hd

private theorem next_suffix (k : Nat) :
    (3 * (3 ^ k % suffixModulus)) % suffixModulus = 3 ^ (k + 1) % suffixModulus := by
  rw [pow_succ', Nat.mul_mod (3 : Nat) (3 ^ k), Nat.mul_mod (3 : Nat)
    (3 ^ k % suffixModulus), Nat.mod_mod]

/-- A checked block supplies the digit witness for every exponent it covers. -/
theorem scan_sound (length start : Nat)
    (h : scan length (3 ^ start % suffixModulus) = true) :
    ∀ offset < length, 7 ∈ Nat.digits 10 (3 ^ (start + offset)) := by
  induction length generalizing start with
  | zero => omega
  | succ length ih =>
    rw [scan] at h
    split at h
    next digit =>
      intro offset ho
      cases offset with
      | zero =>
        obtain ⟨i, hi, hd⟩ := hasSeven_sound _ _ digit
        simpa using digit_of_suffix (3 ^ start) i hi hd
      | succ offset =>
        rw [next_suffix] at h
        rw [show start + (offset + 1) = start + 1 + offset by omega]
        exact ih (start + 1) h offset (by omega)
    next => contradiction

end A131615
