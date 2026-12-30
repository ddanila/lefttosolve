/-
PRSq from the statement credited to Sudharsan Rajendiran.
H2 from @stjordanis, open-math-agents mo-222646.R1, Apache 2.0.
The adjacent README identifies the exact revision and the external premise.

This is an implication. It does not formalize the weighted joining argument.
-/
import Mathlib

namespace OMA.S_mo_222646

def PRSq (s : ℕ) (c : Fin s → ℤ) : Prop :=
  ∀ (r : ℕ) (χ : ℕ → Fin r), ∃ y : Fin s → ℕ, (∀ i, 0 < y i) ∧
    (∀ i j, χ (y i ^ 2) = χ (y j ^ 2)) ∧ ∑ i, c i * ((y i : ℤ) ^ 2) = 0

end OMA.S_mo_222646

namespace OMA.R_mo_222646_R1

def H2 : Prop :=
  ∃ (r : ℕ) (χ : ℕ → Fin r), ∀ y₁ y₂ y₃ : ℕ, 0 < y₁ → 0 < y₂ → 0 < y₃ →
    y₁ ^ 2 + y₂ ^ 2 = y₃ ^ 2 → 2 * y₁ < y₂ →
    padicValNat 2 y₂ < padicValNat 2 y₁ →
    ¬ (χ (y₁ ^ 2) = χ (y₂ ^ 2) ∧ χ (y₂ ^ 2) = χ (y₃ ^ 2))

end OMA.R_mo_222646_R1

namespace Skew

open Filter Topology OMA.R_mo_222646_R1

/-- Monochromaticity on the three dilates, with the smaller leg listed first. -/
def Mono {r : ℕ} (c : ℚ → Fin r) (d : ℚ) (u v : ℕ) : Prop :=
  c (d * ↑(2 * u * v)) = c (d * ↑(u ^ 2 - v ^ 2)) ∧
  c (d * ↑(u ^ 2 - v ^ 2)) = c (d * ↑(u ^ 2 + v ^ 2))

/-- The support consequence used from §§4, 17–19, after correspondence on
positive rationals. Only values of c on positive rationals are used. -/
def GridRecurrence : Prop :=
  ∀ (r : ℕ) (c : ℚ → Fin r), ∃ (d : ℚ) (Q b m n : ℕ),
    0 < d ∧ 2 ∣ Q ∧ 2 ∣ b ∧ b < Q ∧ 0 < m ∧ 0 < n ∧
    9 ≤ Real.log ((m : ℝ) / n) ∧ Mono c d (Q * m + 1) (Q * n + b)

/-- A sufficiently far sector in the iterated limit forces u ≥ 5v. -/
theorem sector {Q b m n : ℕ} (hb : b < Q) (hm : 0 < m) (hn : 0 < n)
    (hs : 9 ≤ Real.log ((m : ℝ) / n)) : 5 * (Q * n + b) ≤ Q * m + 1 := by
  have hm' : 10 * n ≤ m := by
    have h := Real.add_one_le_exp (Real.log ((m : ℝ) / n))
    rw [Real.exp_log (by positivity)] at h
    have h' : (10 : ℝ) * n ≤ m := (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp
      (by linarith)
    exact_mod_cast h'
  have hu := Nat.mul_le_mul_left Q hm'
  have hv : b < Q * n := lt_of_lt_of_le hb (by simpa using Nat.mul_le_mul_left Q hn)
  nlinarith

/-- Euclid's parametrization at any common positive integral scale. -/
theorem geometry {u v t : ℕ} (hv : 0 < v) (hu : 5 * v ≤ u)
    (ho : Odd u) (he : Even v) (ht : 0 < t) :
    let a := t * (2 * u * v)
    let b := t * (u ^ 2 - v ^ 2)
    let c := t * (u ^ 2 + v ^ 2)
    0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      2 * a < b ∧ padicValNat 2 b < padicValNat 2 a := by
  have hu' : 0 < u := by omega
  have hsub : v ^ 2 < u ^ 2 := by nlinarith
  have ha : 0 < 2 * u * v := by positivity
  have hb : 0 < u ^ 2 - v ^ 2 := Nat.sub_pos_of_lt hsub
  have hshort : 2 * (2 * u * v) < u ^ 2 - v ^ 2 := by
    apply Nat.lt_sub_of_add_lt
    nlinarith [Nat.mul_le_mul_right u hu, Nat.mul_le_mul_left v hu]
  have hodd : ¬ 2 ∣ u ^ 2 - v ^ 2 := by
    have h₁ := Nat.odd_iff.mp (ho.pow : Odd (u ^ 2))
    have h₂ : v ^ 2 % 2 = 0 := by rw [Nat.pow_mod, Nat.even_iff.mp he]
    omega
  have hval : padicValNat 2 (2 * u * v) ≠ 0 := by
    rw [ne_eq, padicValNat.eq_zero_iff]
    have hdiv : 2 ∣ 2 * u * v := ⟨u * v, by ring⟩
    omega
  refine ⟨by positivity, Nat.mul_pos ht hb, by positivity, ?_, ?_, ?_⟩
  · zify [hsub.le]
    ring
  · rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hshort ht
  · rw [padicValNat.mul ht.ne' hb.ne', padicValNat.mul ht.ne' ha.ne',
        padicValNat.eq_zero_of_not_dvd hodd]
    omega

/-- Every natural colouring has a pointwise factorial-dilate limit.
After a rational dilation d is chosen, a single factorial simultaneously
clears its denominator and realizes all three stabilized colours. -/
theorem liftColour {r : ℕ} (χ : ℕ → Fin r) :
    ∃ c : ℚ → Fin r, ∀ d : ℚ, 0 < d → ∀ x y z : ℕ, ∃ t : ℕ, 0 < t ∧
      χ (t * x) = c (d * x) ∧ χ (t * y) = c (d * y) ∧ χ (t * z) = c (d * z) := by
  let f (k : ℕ) (a : ℚ) := χ ⌊(k.factorial : ℚ) * a⌋₊
  obtain ⟨c, φ, hφ, hc⟩ := CompactSpace.tendsto_subseq f
  have stable (a : ℚ) : ∀ᶠ i in atTop, f (φ i) a = c a :=
    (tendsto_pi_nhds.mp hc a).eventually
      ((isOpen_discrete ({c a} : Set (Fin r))).eventually_mem (Set.mem_singleton _))
  refine ⟨c, ?_⟩
  intro d hd x y z
  obtain ⟨i, hi, hx, hy, hz⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop d.den)).and
    ((stable (d * x)).and ((stable (d * y)).and (stable (d * z))))).exists
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Rat.den_pos d) hi
  let t := d.num.toNat * k
  have ht : (t : ℚ) = ((φ i).factorial : ℚ) * d := by
    dsimp [t]
    rw [hk, Nat.cast_mul, Nat.cast_mul, mul_right_comm (d.den : ℚ),
        Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd.le)]
  have heq (a : ℕ) : f (φ i) (d * a) = χ (t * a) := by
    dsimp [f]
    rw [← mul_assoc, ← ht, ← Nat.cast_mul, Nat.floor_natCast]
  refine ⟨t, ?_, (heq x).symm.trans hx, (heq y).symm.trans hy, (heq z).symm.trans hz⟩
  have ht' : 0 < (t : ℚ) := by rw [ht]; positivity
  exact_mod_cast ht'

theorem triple (h : GridRecurrence) {r : ℕ} (χ : ℕ → Fin r) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧
      2 * a < b ∧ padicValNat 2 b < padicValNat 2 a ∧
      χ (a ^ 2) = χ (b ^ 2) ∧ χ (b ^ 2) = χ (c ^ 2) := by
  obtain ⟨c, lift⟩ := liftColour (fun x => χ (x ^ 2))
  obtain ⟨d, Q, b, m, n, hd, hQ, hb, hbQ, hm, hn, hs, equal⟩ := h r c
  let u := Q * m + 1
  let v := Q * n + b
  have hv : 0 < v := by
    have hq : 0 < Q := by omega
    dsimp [v]
    positivity
  have ho : Odd u := by
    obtain ⟨k, hk⟩ := hQ
    exact ⟨k * m, by dsimp [u]; rw [hk]; ring⟩
  have he : Even v := by
    rw [even_iff_two_dvd]
    exact dvd_add (dvd_mul_of_dvd_left hQ n) hb
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := lift d hd (2 * u * v) (u ^ 2 - v ^ 2) (u ^ 2 + v ^ 2)
  obtain ⟨ha, ha', hc, heq, hlt, hval⟩ := geometry hv (sector hbQ hm hn hs) ho he ht
  exact ⟨_, _, _, ha, ha', hc, heq, hlt, hval,
    h₁.trans (equal.1.trans h₂.symm), h₂.trans (equal.2.trans h₃.symm)⟩

theorem incompatible (h : GridRecurrence) : ¬ H2 := by
  rintro ⟨r, χ, avoid⟩
  obtain ⟨a, b, c, ha, hb, hc, heq, hlt, hval, hχ⟩ := triple h χ
  exact avoid a b c ha hb hc heq hlt hval hχ

/-- Minimal consequence of positive weighted monochromatic probability on
the dilation orbit closure. A point of the closure need not itself be a
rational shift, so this is deliberately weaker than GridRecurrence. -/
def WeightedSupport : Prop :=
  ∀ (r : ℕ) (c : ℚ → Fin r), ∃ (y : ℚ → Fin r) (Q b q₁ m n : ℕ),
    y ∈ closure {z : ℚ → Fin r | ∃ d : ℚ, 0 < d ∧ z = fun a => c (d * a)} ∧
    2 ∣ Q ∧ 4 ∣ q₁ ∧ b ≡ q₁ / 2 [MOD q₁ ^ 2 / 2] ∧ b < Q ∧
    0 < m ∧ 0 < n ∧ 9 ≤ Real.log ((m : ℝ) / n) ∧ Mono y 1 (Q * m + 1) (Q * n + b)

theorem grid_of_support (h : WeightedSupport) : GridRecurrence := by
  intro r c
  obtain ⟨y, Q, b, q, m, n, hy, hQ, hq, hcong, hlt, hm, hn, hs, hmono⟩ := h r c
  have hb : 2 ∣ b := by
    obtain ⟨k, rfl⟩ := hq
    have hu : 2 ∣ (4 * k) ^ 2 / 2 := by
      rw [mul_pow, show (4 : ℕ) ^ 2 = 2 * 8 by decide, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      omega
    have h' := Nat.ModEq.of_dvd hu hcong
    change b % 2 = (4 * k / 2) % 2 at h'
    omega
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_seq_limit.mp hy
  have stable (a : ℚ) : ∀ᶠ i in atTop, z i a = y a :=
    (tendsto_pi_nhds.mp hz' a).eventually
      ((isOpen_discrete ({y a} : Set (Fin r))).eventually_mem (Set.mem_singleton _))
  let u := Q * m + 1
  let v := Q * n + b
  obtain ⟨i, hx, hw, ht⟩ := ((stable ↑(2 * u * v)).and
    ((stable ↑(u ^ 2 - v ^ 2)).and (stable ↑(u ^ 2 + v ^ 2)))).exists
  obtain ⟨d, hd, heq⟩ := hz i
  refine ⟨d, Q, b, m, n, hd, hQ, hb, hlt, hm, hn, hs, ?_⟩
  rw [heq] at hx hw ht
  simp only [Mono, one_mul] at hmono
  exact ⟨hx.trans (hmono.1.trans hw.symm), hw.trans (hmono.2.trans ht.symm)⟩

theorem obstruction (h : WeightedSupport) : ¬ H2 :=
  incompatible (grid_of_support h)

/-- The witness proposed in R1 fails, even after scalar multiplication. -/
theorem excluded (h : WeightedSupport) (k : ℤ) :
    OMA.S_mo_222646.PRSq 3 ![k, k, -k] := by
  intro r χ
  obtain ⟨a, b, c, ha, hb, hc, heq, _, _, h₁, h₂⟩ := triple (grid_of_support h) χ
  refine ⟨![a, b, c], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ha, hb, hc]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h₁, h₂]
  · zify at heq
    simp [Fin.sum_univ_succ]
    linear_combination k * heq

end Skew

#print axioms Skew.sector
#print axioms Skew.geometry
#print axioms Skew.liftColour
#print axioms Skew.incompatible
#print axioms Skew.grid_of_support
#print axioms Skew.obstruction
#print axioms Skew.excluded
