import OMAStatements.S_gelfond_sum_of_digits_of_polynomial_values
import Mathlib

/-!
Comparison to Stefan Ringer, Theorem B (Hexagon 2612.02705v2, page 11).
Only one position in one base, sampled on the positive integers, is needed.
The analytic estimate remains an explicit input. No hypothesis is used for modulus one.
-/

namespace DigitComparison
open Asymptotics Filter Polynomial Finset
open OMA.S_gelfond_sum_of_digits_of_polynomial_values

/-- Either polynomial input from Theorem B, including its single-letter affine clause. -/
def Allowed (F : ℝ → ℝ) : Prop :=
  (∃ P : Polynomial ℝ, 2 ≤ P.natDegree ∧ 0 < P.leadingCoeff ∧ F = fun x => P.eval x) ∨
  (∃ (α : ℚ) (β : ℝ), 0 < α ∧ F = fun x => (α : ℝ) * x + β)

/-- Positive starts only. As in Theorem B, discard negative arguments before counting. -/
noncomputable def hits (q m : ℕ) (F : ℝ → ℝ) (a : ZMod m) (N : ℕ) : ℕ := by
  classical
  exact ((Icc 1 N).filter fun n : ℕ =>
    0 ≤ ⌊F n⌋ ∧ (digitSum q ⌊F n⌋.toNat : ZMod m) = a).card

def OnePosition : Prop :=
  ∀ (q m : ℕ), 2 ≤ q → 2 ≤ m → Nat.Coprime m (q-1) →
    ∀ F : ℝ → ℝ, Allowed F →
      ∃ (η C : ℝ) (N₀ : ℕ), 0 < η ∧ 0 < C ∧ 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ a : ZMod m,
        |(hits q m F a N : ℝ) - (N : ℝ) * (m : ℝ)⁻¹| ≤ C * Real.rpow N (1 - η)

noncomputable def liftP (P : Polynomial ℤ) := P.map (Int.castRingHom ℝ)

theorem deg (P : Polynomial ℤ) : (liftP P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective P

theorem atNat (P : Polynomial ℤ) (n : ℕ) :
    (liftP P).eval (n : ℝ) = ((P.eval (n : ℤ) : ℤ) : ℝ) := by
  simpa only [liftP, Int.coe_castRingHom, Int.cast_natCast] using
    (eval_map_apply (p := P) (Int.castRingHom ℝ) (n : ℤ))

theorem positive (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hp : ∀ n : ℕ, 0 ≤ P.eval (n : ℤ)) : 0 < (liftP P).leadingCoeff := by
  by_contra! h
  have hdeg : 0 < (liftP P).degree := natDegree_pos_iff_degree_pos.mp (by rw [deg]; exact hd)
  have he := ((liftP P).tendsto_atBot_of_leadingCoeff_nonpos hdeg h).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n, hn⟩ := (he.eventually (eventually_lt_atBot (0 : ℝ))).exists
  change (liftP P).eval (n : ℝ) < 0 at hn
  rw [atNat] at hn
  have hb : (0 : ℝ) ≤ ((P.eval (n : ℤ) : ℤ) : ℝ) := by exact_mod_cast hp n
  exact (not_lt.mpr hb) hn

theorem allowed (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hp : ∀ n : ℕ, 0 ≤ P.eval (n : ℤ)) : Allowed (fun x => (liftP P).eval x) := by
  have h := positive P hd hp
  rcases Nat.eq_or_lt_of_le hd with h1 | h2
  · have hd1 := (deg P).trans h1.symm
    right
    refine ⟨(P.leadingCoeff : ℚ), (liftP P).coeff 0, ?_, ?_⟩
    · have hlead : (liftP P).leadingCoeff = (P.leadingCoeff : ℝ) :=
        leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective P
      rw [hlead] at h
      exact_mod_cast h
    · funext x
      have hlead : (liftP P).coeff 1 = (P.leadingCoeff : ℝ) := by
        rw [← hd1, coeff_natDegree]
        exact leadingCoeff_map_of_injective (f := Int.castRingHom ℝ) Int.cast_injective P
      have eq := congrArg (eval x) (eq_X_add_C_of_natDegree_le_one hd1.le)
      simpa only [eval_add, eval_mul, eval_C, eval_X, hlead, Rat.cast_intCast] using eq
  · left
    exact ⟨liftP P, by rw [deg]; exact h2, h, rfl⟩

/-- Exchanging 0 for N changes any count by at most one. -/
theorem ends (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    |(((range N).filter p).card : ℝ) - (((Icc 1 N).filter p).card : ℝ)| ≤ 1 := by
  let s := (range N).filter p
  let t := (Icc 1 N).filter p
  have ha : s ⊆ insert 0 t := by
    intro x hx
    simp only [s, t, mem_filter, mem_range, mem_Icc, mem_insert] at *
    exact or_iff_not_imp_left.mpr fun h => ⟨⟨by omega, le_of_lt hx.1⟩, hx.2⟩
  have hb : t ⊆ insert N s := by
    intro x hx
    simp only [s, t, mem_filter, mem_range, mem_Icc, mem_insert] at *
    exact or_iff_not_imp_left.mpr fun h => ⟨by omega, hx.2⟩
  have hs : (s.card : ℝ) ≤ t.card + 1 := by
    exact_mod_cast (card_le_card ha).trans (card_insert_le _ _)
  have ht : (t.card : ℝ) ≤ s.card + 1 := by
    exact_mod_cast (card_le_card hb).trans (card_insert_le _ _)
  change |(s.card : ℝ) - t.card| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem floor_eq (P : Polynomial ℤ) (n : ℕ) :
    ⌊(liftP P).eval (n : ℝ)⌋ = P.eval (n : ℤ) := by
  rw [atNat, Int.floor_intCast]

theorem compare_hits (q m : ℕ) (P : Polynomial ℤ) (hp : ∀ n : ℕ, 0 ≤ P.eval (n : ℤ))
    (a : ℤ) (N : ℕ) :
    hits q m (fun x => (liftP P).eval x) (a : ZMod m) N =
    ((Icc 1 N).filter fun n : ℕ =>
      (digitSum q (P.eval (n : ℤ)).toNat : ℤ) ≡ a [ZMOD (m : ℤ)]).card := by
  classical
  unfold hits
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, floor_eq, hp, true_and, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast]

theorem one (q : ℕ) (P : Polynomial ℤ) (a : ℤ) :
    (fun x : ℝ => (gelfondCount q P 1 a x : ℝ)) ~[atTop] (fun x => x / (1 : ℝ)) := by
  have e (x : ℝ) : gelfondCount q P 1 a x = ⌈x⌉₊ := by
    simp [gelfondCount, Int.modEq_one]
  simp only [e, div_one]
  exact isEquivalent_nat_ceil

theorem power_small {m : ℕ} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    (fun N : ℕ => (N : ℝ) ^ (1-η)) =o[atTop] (fun N => (N : ℝ) / m) := by
  have hn : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 0)
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [hn] with n h hn
    exact (ne_of_gt (show (0:ℝ) < n / (m : ℝ) by positivity) hn).elim)]
  have he := ((tendsto_rpow_neg_atTop hη).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (m : ℝ)
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [hn] with n hn
  change (n : ℝ) ^ (-η) * m = (n : ℝ) ^ (1-η) / ((n : ℝ) / m)
  rw [div_div_eq_mul_div, mul_div_right_comm, ← Real.rpow_sub_one hn.ne', sub_right_comm,
    sub_self, zero_sub]

theorem replace_cutoff {a b : ℕ → ℝ} {m : ℕ} (hm : 0 < m)
    (hb : ∀ N, |a N - b N| ≤ 1) {η C : ℝ} (he : 0 < η)
    (h : ∀ᶠ N in atTop, |b N - (N : ℝ) * (m : ℝ)⁻¹| ≤ C * (N : ℝ) ^ (1-η)) :
    (fun x : ℝ => a ⌈x⌉₊) ~[atTop] (fun x => x / m) := by
  let d := fun N : ℕ => (N : ℝ) / m
  have hd : Tendsto d atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hc : (fun _ : ℕ => (1 : ℝ)) =o[atTop] d :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hd))
  have h₁ : (a - b) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    IsBigO.of_bound' (Eventually.of_forall fun n => by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_one] using hb n)
  have h₂ : (b - d) =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1-η)) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [h] with n hn
    simpa only [Pi.sub_apply, d, Real.norm_eq_abs, div_eq_mul_inv,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1-η))] using hn
  have ae : a ~[atTop] d := by
    apply IsLittleO.isEquivalent
    rw [← sub_add_sub_cancel a b d]
    exact (h₁.trans_isLittleO hc).add (h₂.trans_isLittleO (power_small hm he))
  have hceil : (fun x : ℝ => (⌈x⌉₊ : ℝ)) ~[atTop] (fun x => x) := isEquivalent_nat_ceil
  have heq : (fun _ : ℝ => (m : ℝ)) ~[atTop] (fun _ => (m : ℝ)) := IsEquivalent.refl
  exact (ae.comp_tendsto tendsto_nat_ceil_atTop).trans (hceil.div heq)

theorem transfer (h : OnePosition) :
    type_of% @OMA.S_gelfond_sum_of_digits_of_polynomial_values.main := by
  intro q P m a hq hd hp hm hcop
  rcases Nat.eq_or_lt_of_le hm with e | h₂
  · subst m
    simpa only [Nat.cast_one] using one q P a
  obtain ⟨η, C, N₀, hη, _, _, hN⟩ :=
    h q m hq h₂ hcop _ (allowed P hd hp)
  let p := fun n : ℕ => (digitSum q (P.eval (n : ℤ)).toNat : ℤ) ≡ a [ZMOD (m : ℤ)]
  let A := fun N : ℕ => (((range N).filter p).card : ℝ)
  let B := fun N : ℕ => (((Icc 1 N).filter p).card : ℝ)
  refine replace_cutoff (a := A) (b := B) (C := C) hm (ends p) hη ?_
  filter_upwards [eventually_ge_atTop N₀] with N hle
  have he := hN N hle (a : ZMod m)
  rw [compare_hits q m P hp] at he
  exact he

#print axioms positive
#print axioms allowed
#print axioms ends
#print axioms compare_hits
#print axioms one
#print axioms power_small
#print axioms replace_cutoff
#print axioms transfer

end DigitComparison
