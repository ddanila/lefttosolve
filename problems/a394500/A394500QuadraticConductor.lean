import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic

namespace A394500

/-- A unit reducing to 1 modulo q has exponent dividing q modulo q². -/
private theorem kernel_unit_pow {q : ℕ} (hq : 1 < q) (u : (ZMod (q ^ 2))ˣ)
    (hu : u ∈ (ZMod.unitsMap (dvd_pow_self q (by decide : 2 ≠ 0))).ker) :
    u ^ q = 1 := by
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  let : Fact (1 < q) := ⟨hq⟩
  let v := (u : ZMod (q ^ 2)).val
  have hc : (v : ZMod q) = 1 := by
    have h := congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) (MonoidHom.mem_ker.mp hu)
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val, Units.val_one] at h
    exact h
  have hv : v % q = 1 := by
    simpa only [ZMod.val_natCast, ZMod.val_one q] using congrArg ZMod.val hc
  let b : ZMod (q ^ 2) := (q : ZMod (q ^ 2)) * (v / q : ℕ)
  have hqzero : (q : ZMod (q ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hb : b ^ 2 = 0 := by
    dsimp [b]
    rw [mul_pow, hqzero, zero_mul]
  have hu' : (u : ZMod (q ^ 2)) = 1 + b := by
    have h := Nat.mod_add_div v q
    rw [hv] at h
    rw [← ZMod.natCast_zmod_val (u : ZMod (q ^ 2))]
    simpa only [b, Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
      congrArg (fun x : ℕ => (x : ZMod (q ^ 2))) h.symm
  have hpow (j : ℕ) : (1 + b) ^ j = 1 + (j : ZMod (q ^ 2)) * b := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (1 + b) j, ih, Nat.cast_succ]
      linear_combination (j : ZMod (q ^ 2)) * hb
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, hu', hpow]
  have hqb : (q : ZMod (q ^ 2)) * b = 0 := by
    rw [show b = (q : ZMod (q ^ 2)) * (v / q : ℕ) from rfl, ← mul_assoc, ← pow_two,
      hqzero, zero_mul]
  simp [hqb]

/-- Every quadratic character of odd square level is induced from the base level. -/
theorem quadratic_factorsThrough {q : ℕ} (hq : 1 < q) (hodd : Odd q)
    (χ : DirichletCharacter ℂ (q ^ 2)) (hχ : χ.IsQuadratic) :
    χ.FactorsThrough q := by
  let : NeZero (q ^ 2) := ⟨by positivity⟩
  let hd : q ∣ q ^ 2 := dvd_pow_self q (by decide)
  apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).mpr
  intro u hu
  rw [MonoidHom.mem_ker]
  apply Units.ext
  change χ (u : ZMod (q ^ 2)) = 1
  have h := hχ.pow_odd hodd
  calc
    χ (u : ZMod (q ^ 2)) = (χ ^ q) u := by rw [h]
    _ = 1 := by
      rw [MulChar.pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val,
        kernel_unit_pow hq u hu, Units.val_one, map_one]

/-- A nonprincipal real character modulo an odd prime square has conductor q. -/
theorem real_conductor_prime_square {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (χ : DirichletCharacter ℂ (q ^ 2)) (hne : χ ≠ 1)
    (hreal : ∀ a : ZMod (q ^ 2), (χ a).im = 0) : χ.conductor = q := by
  let : NeZero (q ^ 2) := ⟨by positivity [hq.pos]⟩
  have hstar : star χ = χ := by
    apply MulChar.ext
    intro u
    rw [MulChar.star_apply]
    exact Complex.conj_eq_iff_im.mpr (hreal u)
  have hinv : χ⁻¹ = χ := (MulChar.star_eq_inv χ).symm.trans hstar
  have hsquare : χ ^ 2 = 1 := by
    calc
      χ ^ 2 = χ * χ := pow_two _
      _ = χ * χ⁻¹ := congrArg (fun x => χ * x) hinv.symm
      _ = 1 := mul_inv_cancel _
  have hfactor := quadratic_factorsThrough hq.one_lt (hq.odd_of_ne_two hq2) χ
    (MulChar.isQuadratic_iff_sq_eq_one.mpr hsquare)
  have hdvd := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hfactor.dvd).mp hfactor
  exact ((Nat.dvd_prime hq).mp hdvd).resolve_left
    (fun h => hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))

#print axioms real_conductor_prime_square

#print axioms quadratic_factorsThrough

end A394500
