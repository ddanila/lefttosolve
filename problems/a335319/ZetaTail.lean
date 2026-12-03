import Mathlib

open scoped BigOperators
namespace A335319

def smallPrimes : Finset Nat.Primes := (Nat.primesBelow 128).subtype Nat.Prime

abbrev TailPrime := {p : Nat.Primes // p ∉ smallPrimes}

theorem mem_smallPrimes (p : Nat.Primes) : p ∈ smallPrimes ↔ (p : ℕ) < 128 := by
  change (show Subtype Nat.Prime from p) ∈
    (Nat.primesBelow 128).subtype Nat.Prime ↔ (p : ℕ) < 128
  rw [Finset.mem_subtype, Nat.mem_primesBelow]
  exact and_iff_left p.property

theorem prod_smallPrimes (f : ℕ → ℝ) :
    (∏ p ∈ smallPrimes, f (p : ℕ)) = ∏ p ∈ Nat.primesBelow 128, f p := by
  exact Finset.prod_subtype_of_mem f (fun p hp => (Nat.mem_primesBelow.mp hp).2)

noncomputable def zetaTerm (s n : ℕ) : ℝ := 1/(n : ℝ)^s

theorem zeta_hasProd {s : ℕ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes => (1-zetaTerm s p)⁻¹) (∑' n, zetaTerm s n) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := zetaTerm s
      map_zero' := by simp [zetaTerm, zero_pow (show s ≠ 0 by omega)]
      map_one' := by simp [zetaTerm]
      map_mul' := by intro a b; simp [zetaTerm, mul_pow, mul_comm] }
  have hf : Summable (fun n => ‖f n‖) := by
    simpa only [Real.norm_eq_abs, show ∀ n : ℕ, |f n| = zetaTerm s n from
      fun n => abs_of_nonneg (by change 0 ≤ zetaTerm s n; unfold zetaTerm; positivity), zetaTerm]
      using (Real.summable_one_div_nat_pow.mpr hs)
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd hf

theorem zeta_factor_pos (s : ℕ) (hs : 1 < s) (p : Nat.Primes) :
    0 < 1-zetaTerm s p := by
  have hp : (1:ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  apply sub_pos.mpr
  rw [zetaTerm, div_lt_one (by positivity)]
  exact one_lt_pow₀ hp (by omega)

theorem remove_finite_factors {ι : Type*} (S : Finset ι) {f : ι → ℝ} {a : ℝ}
    (h : HasProd f a) (hn : ∀ i ∈ S, f i ≠ 0) :
    HasProd (fun i : {i // i ∉ S} => f i.1) (a * ∏ i ∈ S, (f i)⁻¹) := by
  classical
  let k (i : ι) : ℝ := if i ∈ S then (f i)⁻¹ else 1
  have hk : HasProd k (∏ i ∈ S, (f i)⁻¹) := by
    have H := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ι) (s := S) (f := k)
      (fun i hi => by simp [k, hi])
    simpa only [k, Finset.prod_congr rfl (fun i hi => if_pos hi)] using H
  apply (hasProd_subtype_iff_mulIndicator (s := {i | i ∉ S})).mpr
  apply (h.mul hk).congr_fun
  intro i
  by_cases hi : i ∈ S
  · simp [k, hi, Set.mulIndicator, mul_inv_cancel₀ (hn i hi)]
  · simp [k, hi, Set.mulIndicator]

theorem zeta_tail_hasProd {s : ℕ} (hs : 1 < s) :
    HasProd (fun p : TailPrime => (1-zetaTerm s (p.1 : ℕ))⁻¹)
      ((∑' n, zetaTerm s n) * ∏ p ∈ Nat.primesBelow 128, (1-zetaTerm s p)) := by
  have h := remove_finite_factors smallPrimes (zeta_hasProd hs)
    (fun p _ => inv_ne_zero (zeta_factor_pos s hs p).ne')
  rw [← prod_smallPrimes (fun p => 1-zetaTerm s p)]
  simpa only [inv_inv] using h

noncomputable def zetaTail (s : ℕ) : ℝ :=
  (∑' n, zetaTerm s n) * ∏ p ∈ Nat.primesBelow 128, (1-zetaTerm s p)

theorem zetaTail_pos {s : ℕ} (hs : 1 < s) : 0 < zetaTail s := by
  apply mul_pos
  · have hsum : Summable (zetaTerm s) := Real.summable_one_div_nat_pow.mpr hs
    have h := hsum.le_tsum 1 (fun n _ => by unfold zetaTerm; positivity)
    have h1 : zetaTerm s 1 = 1 := by simp [zetaTerm]
    rw [h1] at h
    linarith
  · exact Finset.prod_pos fun p hp =>
      zeta_factor_pos s hs ⟨p, (Nat.mem_primesBelow.mp hp).2⟩

theorem hasProd_zpow_real {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (h : HasProd f a) (ha : a ≠ 0) (e : ℤ) :
    HasProd (fun i => f i ^ e) (a ^ e) := by
  cases e with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow n
  | negSucc n =>
    simpa only [zpow_negSucc] using (h.pow (n+1)).inv₀ (pow_ne_zero _ ha)

theorem zeta_tail_product (w : ℕ → ℤ) (S : Finset ℕ) (hS : ∀ s ∈ S, 1 < s) :
    HasProd (fun p : TailPrime => ∏ s ∈ S, ((1-zetaTerm s (p.1 : ℕ))⁻¹)^w s)
      (∏ s ∈ S, zetaTail s ^ w s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert s S hs ih =>
    have h := hS s (Finset.mem_insert_self _ _)
    have ht : HasProd (fun p : TailPrime => (1-zetaTerm s (p.1 : ℕ))⁻¹) (zetaTail s) :=
      zeta_tail_hasProd h
    simp only [Finset.prod_insert hs]
    exact (hasProd_zpow_real ht (zetaTail_pos h).ne' (w s)).mul
      (ih fun t ht => hS t (Finset.mem_insert_of_mem ht))

end A335319
