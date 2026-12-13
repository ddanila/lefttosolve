import OMAReductions.R_oeis_a371511_R1
import Mathlib

/-!
The mandatory digits give a triangular lower bound. Doubling this bound
gives a multiple of the modulus n-1. Thus the only possible common prime
factor at either of the next two sums is 2. Parity decides between them.
-/

namespace DigitThreshold

lemma mandatory (n : ℕ) (l : List ℕ) (h : ∀ d < n-1, d ∈ l) :
    (n-2)*(n-1)/2 ≤ l.sum := by
  have sub : Finset.range (n-1) ⊆ l.toFinset := fun d hd =>
    List.mem_toFinset.mpr (h d (Finset.mem_range.mp hd))
  have le := Finset.sum_le_sum_of_subset sub (f := fun x => x)
  rw [Finset.sum_range_id, show n-1-1 = n-2 by omega, mul_comm] at le
  apply le.trans
  rw [Finset.sum, Multiset.map_id']
  obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le (l : Multiset ℕ))
  change (l : Multiset ℕ).dedup.sum ≤ (l : Multiset ℕ).sum
  exact le_trans (Nat.le_add_right _ u.sum) (by rw [← Multiset.sum_add, ← hu])

lemma coprime_sum {n p : ℕ} (hn : 3 < n) (hp : p.Prime)
    (h : ∀ d < n-1, d ∈ Nat.digits n p) :
    (Nat.digits n p).sum.Coprime (n-1) := by
  have big : n ≤ p := by
    by_contra! hlt
    have hz := h 0 (by omega)
    rw [Nat.digits_of_lt n p hp.ne_zero hlt, List.mem_singleton] at hz
    exact hp.ne_zero hz.symm
  apply Nat.coprime_of_dvd
  intro q hq hsum hd
  have hmod : n % q = 1 := by
    rw [show n = 1 + (n-1) by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
    simp [Nat.mod_eq_of_lt hq.one_lt]
  have hqp := (Nat.dvd_iff_dvd_digits_sum q n hmod p).mpr hsum
  have := (hp.dvd_iff_eq hq.ne_one).mp hqp
  have := Nat.le_of_dvd (by omega : 0 < n-1) hd
  omega

lemma threshold {n : ℕ} (hn : 3 < n) :
    let B := (n-2)*(n-1)/2
    IsLeast {s : ℕ | B ≤ s ∧ s.Coprime (n-1)}
      (if n % 4 = 3 then 2+B else 1+B) := by
  intro B
  have twice : B*2 = (n-2)*(n-1) := by
    have h := Finset.sum_range_id_mul_two (n-1)
    rw [Finset.sum_range_id, show n-1-1 = n-2 by omega, mul_comm (n-1)] at h
    exact h
  have div : n-1 ∣ B*2 := twice.symm ▸ dvd_mul_left _ _
  have parity : B % 2 = 1 ↔ n%4 = 0 ∨ n%4 = 3 := by
    have h := congrArg (fun x : ℕ => x%4) twice
    change B*2%4 = (n-2)*(n-1)%4 at h
    rw [Nat.mul_mod (n-2)] at h
    have upper := Nat.mod_lt n (by decide : 0 < 4)
    interval_cases r : n%4 <;>
      have h1 : (n-2)%4 = (n%4+2)%4 := by omega
    all_goals
      have h2 : (n-1)%4 = (n%4+3)%4 := by omega
      rw [h1,h2,r] at h
      norm_num at h
      omega
  constructor
  · refine ⟨by split <;> omega, ?_⟩
    apply Nat.coprime_of_dvd
    intro q hq hs hd
    have aux : q ∣ 2 := by
      split at hs
      · have h4 : q ∣ 2*2 := (Nat.dvd_add_left (hd.trans div)).mp
          (by rw [← add_mul]; exact dvd_mul_of_dvd_left hs _)
        exact (hq.dvd_mul.mp h4).elim id id
      · have h2 : q ∣ 1*2 := (Nat.dvd_add_left (hd.trans div)).mp
          (by rw [← add_mul]; exact dvd_mul_of_dvd_left hs _)
        simpa using h2
    have := (Nat.prime_two.dvd_iff_eq hq.ne_one).mp aux
    subst q
    split at hs <;> omega
  · rintro s ⟨hb,hc⟩
    have ne : s ≠ B := by
      rintro rfl
      have := Nat.le_of_dvd (by decide : 0 < 2) (hc.symm.dvd_of_dvd_mul_left div)
      omega
    split
    · by_contra! h
      have h2 : 2 ∣ Nat.gcd s (n-1) := Nat.dvd_gcd (by omega) (by omega)
      rw [hc.gcd_eq_one] at h2
      omega
    · omega

end DigitThreshold

theorem OMA.solution : OMA.R_oeis_a371511_R1.H1 := by
  intro n hn
  exact ⟨DigitThreshold.threshold hn, fun p hp h =>
    ⟨DigitThreshold.mandatory n _ h, DigitThreshold.coprime_sum hn hp h⟩⟩
