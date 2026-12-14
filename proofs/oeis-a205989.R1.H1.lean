import OMAReductions.R_oeis_a205989_R1
import Mathlib

namespace OMA.S_oeis_a205989

private def word (n : ℕ) (a : Fin (10^n)) (t : Fin n) : Fin 10 :=
  ⟨a.val / 10^(n-1-t.val) % 10, Nat.mod_lt _ (by decide)⟩

private theorem unique_digits (n a b : ℕ) (ha : a < 10^n) (hb : b < 10^n)
    (h : ∀ i < n, a / 10^i % 10 = b / 10^i % 10) : a = b := by
  induction n generalizing a b with
  | zero => simp at ha hb; omega
  | succ n ih =>
    rw [pow_succ] at ha hb
    have e : a / 10 = b / 10 := by
      apply ih _ _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr ha)
        ((Nat.div_lt_iff_lt_mul (by decide)).mpr hb)
      intro i hi
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (i+1) (by omega)
    have z := h 0 (by omega)
    simp at z
    have := Nat.mod_add_div a 10
    have := Nat.mod_add_div b 10
    omega

private theorem words (n : ℕ) : Function.Bijective (word n) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro a b eq
  apply Fin.ext
  apply unique_digits n _ _ a.isLt b.isLt
  intro i hi
  have e := congrArg Fin.val (congrFun eq (⟨n-1-i, by omega⟩ : Fin n))
  simp only [word, show n-1-(n-1-i) = i by omega] at e
  exact e

private def value (n k i : ℕ) (hk : 0 < k) : Fin (10^n) :=
  ⟨10^n * (10^i % k) / k, (Nat.div_lt_iff_lt_mul hk).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hk) (by positivity))⟩

private theorem block (n k i : ℕ) (hk : 0 < k) (t : Fin n) :
    (word n (value n k i hk) t).val = digit k (i+1+t.val) := by
  have key : 10^(i+n) / k % 10^n = (value n k i hk).val := by
    have decomp : 10^(i+n) = 10^n * (10^i % k) + k * (10^n * (10^i/k)) := by
      rw [add_comm, pow_add]
      linear_combination (10^n) * (Nat.mod_add_div (10^i) k).symm
    rw [decomp, Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (value n k i hk).isLt
  let e := n-1-t.val
  change (value n k i hk).val / 10^e % 10 = _
  rw [← key, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (show 10^e*10 ∣ 10^n by
    rw [← pow_succ]; exact Nat.pow_dvd_pow _ (by unfold e; omega)),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]
  have h : 10^(i+n) = 10^e * 10^(i+1+t.val) := by
    rw [← pow_add, show i+n = e+(i+1+t.val) by unfold e; omega]
  rw [h, mul_comm k, Nat.mul_div_mul_left _ _ (by positivity)]
  rfl

end OMA.S_oeis_a205989

open OMA.S_oeis_a205989

theorem OMA.solution : OMA.R_oeis_a205989_R1.H1 := by
  intro n k _ hk
  constructor
  · intro all a ha
    let x := (⟨a,ha⟩ : Fin (10^n))
    obtain ⟨j,hj,h⟩ := all (fun t => (word n x t).val) (fun t => (word n x t).isLt)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    refine ⟨i, ?_⟩
    have eq : value n k i hk = x := by
      apply (words n).injective
      funext t
      apply Fin.ext
      rw [block, add_comm i 1]
      exact h t
    exact congrArg Fin.val eq
  · intro covers b hb
    obtain ⟨x,hx⟩ := (words n).surjective (fun t => ⟨b t,hb t⟩)
    obtain ⟨i,hi⟩ := covers _ x.isLt
    refine ⟨i+1, by omega, fun t => ?_⟩
    rw [← block n k i hk, show value n k i hk = x from Fin.ext hi, hx]
