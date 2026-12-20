import Mathlib

/-! Local multiplicative loss budget. The minimizing index works for every horizon. -/
namespace Budget263
open Finset

def Low (H : ℕ → ℕ) (m : ℕ) := ∀ n ≥ m, H m ≤ H n

theorem late (H : ℕ → ℕ) (N : ℕ) : ∃ m ≥ N, Low H m := by
  classical
  have ex : ∃ x, ∃ m ≥ N, H m = x := ⟨H N,N,le_rfl,rfl⟩
  obtain ⟨m,hm,e⟩ := Nat.find_spec ex
  exact ⟨m,hm,fun n hn => e.symm ▸ (Nat.find_min' ex ⟨n,hm.trans hn,rfl⟩)⟩

structure Flow (H c : ℕ → ℕ) (r : ℕ → ℝ) : Prop where
  hp : ∀ i, 0 < H i
  cp : ∀ i, 0 < c i
  rp : ∀ i, 0 < r i
  step : ∀ i, (c i:ℝ)*H (i+1) = r i^2*H i

variable {H c : ℕ → ℕ} {r : ℕ → ℝ} (h : Flow H c r)
include h

theorem identity (m n : ℕ) (mn : m ≤ n) :
    ((∏ i ∈ Ico m n, c i : ℕ):ℝ)*H n = (∏ i ∈ Ico m n, r i)^2*H m := by
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ico_succ_top hn, prod_Ico_succ_top hn, Nat.cast_mul, mul_assoc,h.step]
    linear_combination (r n)^2*ih

theorem logs (m n : ℕ) (mn : m ≤ n) :
    Real.log ((H n:ℝ)/H m) =
      2 * (∑ i ∈ Ico m n, Real.log (r i)) -
      ∑ i ∈ Ico m n, Real.log (c i) := by
  have cp (i : ℕ) : (0:ℝ) < c i := by exact_mod_cast h.cp i
  have hp (i : ℕ) : (0:ℝ) < H i := by exact_mod_cast h.hp i
  have e := congrArg Real.log (identity h m n mn)
  rw [Nat.cast_prod, Real.log_mul (prod_pos (fun i _ => cp i)).ne' (hp n).ne',
    Real.log_mul (pow_pos (prod_pos (fun i _ => h.rp i)) 2).ne' (hp m).ne',
    Real.log_pow, Real.log_prod (fun i _ => (cp i).ne'),
    Real.log_prod (fun i _ => (h.rp i).ne')] at e
  rw [Real.log_div (hp n).ne' (hp m).ne']
  norm_num at e
  linarith

theorem bound {m n : ℕ} (low : Low H m) (mn : m ≤ n) :
    ((∏ i ∈ Ico m n, c i : ℕ):ℝ) ≤ (∏ i ∈ Ico m n, r i)^2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < H m by exact_mod_cast h.hp m)
  rw [← identity h m n mn]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast low n mn) (by positivity)

theorem power {m L : ℕ} (low : Low H m) {R : ℝ}
    (cap : ∀ i ∈ Ico m (m+L), r i ≤ R) :
    ((∏ i ∈ Ico m (m+L), c i : ℕ):ℝ) ≤ R^(2*L) := by
  have t := prod_le_prod (fun i _ => (h.rp i).le) cap
  rw [prod_const,Nat.card_Ico,Nat.add_sub_cancel_left] at t
  rw [mul_comm 2 L, pow_mul]
  exact (bound h low (by omega)).trans (pow_le_pow_left₀
    (prod_pos (fun i _ => h.rp i)).le t 2)

theorem events {m L D : ℕ} (low : Low H m) {R : ℝ}
    (cap : ∀ i ∈ Ico m (m+L), r i ≤ R) :
    (D:ℝ)^((Ico m (m+L)).filter fun i => D ≤ c i).card ≤ R^(2*L) := by
  apply le_trans _ (power h low cap)
  have est : D^((Ico m (m+L)).filter fun i => D ≤ c i).card ≤ ∏ i ∈ Ico m (m+L), c i := by
    rw [← prod_const]
    apply le_trans (b := ∏ i ∈ (Ico m (m+L)).filter (fun i => D ≤ c i), c i)
    · exact prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => (mem_filter.mp hi).2
    · exact Nat.le_of_dvd (prod_pos fun i _ => h.cp i) (prod_dvd_prod_of_subset _ _ c (filter_subset _ _))
  exact_mod_cast est

theorem clean {m L : ℕ} (low : Low H m) {R : ℝ}
    (cap : ∀ i ∈ Ico m (m+L), r i ≤ R) (small : R^(2*L) < 2) :
    ∀ i ∈ Ico m (m+L), c i = 1 := by
  intro i hi
  have t : (∏ j ∈ Ico m (m+L), c j) < 2 := by exact_mod_cast (power h low cap).trans_lt small
  have p := Nat.le_of_dvd (prod_pos (fun j _ => h.cp j)) (dvd_prod_of_mem c hi)
  have := h.cp i
  omega

omit h in
theorem threshold {R : ℝ} (hr : 1 < R) (L : ℕ) :
    R^(2*L) < 2 ↔ (L:ℝ) < Real.log 2 / (2*Real.log R) := by
  have rp : 0 < R := by linarith
  rw [← Real.log_lt_log_iff (pow_pos rp (2*L)) (by norm_num : (0:ℝ) < 2),
    Real.log_pow, lt_div_iff₀ (mul_pos (by norm_num) (Real.log_pos hr))]
  push_cast
  ring_nf

#print axioms late
#print axioms identity
#print axioms logs
#print axioms bound
#print axioms power
#print axioms events
#print axioms clean
#print axioms threshold
end Budget263
