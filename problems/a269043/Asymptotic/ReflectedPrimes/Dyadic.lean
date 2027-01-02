module

public import ReflectedPrimes.Uniform
public import ReflectedPrimes.Pairs

@[expose] public section

open Filter Asymptotics Finset
open Real (log exp sqrt)
open scoped Topology
noncomputable section
namespace Reflected

/-! Add disjoint bands. There are order sqrt(log n) of them. -/

variable {n R t : ℕ} {b : ℝ}

theorem pairs_mono {s t : Finset ℕ} (h : s ⊆ t) : pairs n s ⊆ pairs n t := by
  intro a ha
  obtain ⟨⟨x,y⟩,e,l⟩ := mem_pairs.mp ha
  exact mem_pairs.mpr ⟨⟨h x,h y⟩,e,l⟩

/-- Use t consecutive scales, starting at R and doubling it. -/
theorem dyadic (ready : ∀ r : ℕ, 4096 ≤ r → (r:ℝ) ≤ scale b n →
      Window n (n/r) r) (hr : 4096 ≤ R)
    (ht : R * (2:ℝ)^t ≤ scale b n) :
    t*n ≤ 308 * (pairs n (Ico 1 (2 * (n/R)))).card := by
  induction t generalizing R with
  | zero => simp
  | succ t ih =>
    have hR : (R:ℝ) ≤ scale b n :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))).trans ht
    have H := ready R hr hR
    have step : (↑(R*2):ℝ) * (2:ℝ)^t ≤ scale b n := by
      push_cast
      rw [pow_succ] at ht
      linarith
    have prev := ih (R := R*2) (by omega) step
    let L := n/R
    let U := 2 * (n/(R*2))
    have hu : U ≤ L := by
      dsimp [L,U]
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le _ _
    have sep : Disjoint (pairs n (Ico 1 U)) (pairs n (shifts L)) := by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_Ico.mp (mem_pairs.mp ha).1.1).2.not_ge
        (hu.trans (mem_Ico.mp (mem_pairs.mp hb).1.1).1)
    have sub : pairs n (Ico 1 U) ∪ pairs n (shifts L) ⊆ pairs n (Ico 1 (2*L)) := by
      apply union_subset
      · apply pairs_mono
        intro i hi
        have := mem_Ico.mp hi
        exact mem_Ico.mpr ⟨this.1,by omega⟩
      · apply pairs_mono
        intro i hi
        have := mem_Ico.mp hi
        have : 0 < L := H.pos.1
        exact mem_Ico.mpr ⟨by omega,(mem_Ico.mp hi).2⟩
    have card := card_le_card sub
    rw [card_union_of_disjoint sep] at card
    rw [Nat.succ_mul]
    exact (Nat.add_le_add prev H.many_pairs).trans
      ((Nat.mul_add _ _ _).symm.le.trans (Nat.mul_le_mul_left _ card))

theorem scales {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, 4096 * (2:ℝ)^t ≤ scale b n ∧
        b * sqrt (log n) ≤ 4 * (t:ℝ) := by
  have large : Tendsto (fun n : ℕ => b * sqrt (log n)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hb
  filter_upwards [large.eventually_ge_atTop 8192] with n hn
  let t := ⌊b * sqrt (log n) / 2⌋₊
  have lo : (t:ℝ) ≤ b * sqrt (log n) / 2 := Nat.floor_le (by positivity)
  have hi : b * sqrt (log n) / 2 < (t:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨t,?_,by linarith⟩
  apply (Real.log_le_log_iff (by positivity) (scale_pos _ _)).mp
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, scale, Real.log_exp]
  have lt := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4096 by norm_num)
  have l2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith [mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg t)]

/-- Unordered pairs of *distinct* offsets with equal sums. -/
def collisions (n : ℕ) := (pairs n (Ico 1 n)).card

theorem pair_growth : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * n * sqrt (log n) ≤ (collisions n : ℝ) := by
  obtain ⟨b,hb,h⟩ := eventually_window
  refine ⟨b/1232,by positivity,?_⟩
  filter_upwards [h, scales hb] with n hn hh
  obtain ⟨t,h1,h2⟩ := hh
  have u1 : (↑(4096:ℕ):ℝ) * (2:ℝ)^t ≤ scale b n := by norm_num; exact h1
  have p := dyadic hn le_rfl u1
  have w := hn 4096 le_rfl
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))).trans u1)
  have big : t*n ≤ 308 * collisions n := by
    refine p.trans (Nat.mul_le_mul_left _ (card_le_card (pairs_mono ?_)))
    intro i hi
    have := (mem_Ico.mp hi).2
    have := w.span
    exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1, by omega⟩
  have b' : (t:ℝ)*n ≤ 308 * (collisions n:ℝ) := by exact_mod_cast big
  linarith only [b', mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)]

#print axioms Reflected.pair_growth

end Reflected
