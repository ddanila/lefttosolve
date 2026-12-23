import Interleave

/-! A seven-height propagation test over one entering denominator. -/
namespace SevenTest263
open Filter Topology EventRank263 EventBarrier263 EventGrowth263
open Joint263 HankelOrbit263 OrbitBudget263 ReducedSeries263 OriginResidue263

def defect (x : ℕ → ℤ) (i : ℕ) := d x i*d x (i+2)-d x (i+1)^2

lemma zero {m : ℕ} {a z : ℤ} (e : a ≡ z [ZMOD m]) (sm : |z| < (m:ℤ)) :
    ((m:ℤ) ∣ a ↔ z = 0) := by
  have t := Int.modEq_iff_dvd.mp e
  constructor
  · intro l
    have q : (m:ℤ) ∣ z := by simpa using dvd_add t l
    by_contra ne
    have b := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (Int.natAbs_dvd_natAbs.mpr q)
    have c := Int.ofNat_le.mpr b
    simp only [Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg m)] at c
    exact sm.not_ge c
  · intro l
    rw [l,zero_sub] at t
    exact dvd_neg.mp t

lemma bound {x : ℕ → ℤ} {i : ℕ} {t v : ℤ} (lo : 2 < t)
    (hi : t^9 < v) (sm : ∀ j ≤ 2, |d x (i+j)| ≤ t^4) :
    |defect x i| < v := by
  unfold defect
  refine lt_of_le_of_lt (abs_sub _ _) ?_
  rw [abs_mul,abs_pow]
  have z := sm 0 (by decide)
  rw [Nat.add_zero] at z
  have a := mul_le_mul z (sm 2 (by decide)) (abs_nonneg _) (by positivity)
  have b := pow_le_pow_left₀ (abs_nonneg _) (sm 1 (by decide)) 2
  nlinarith only [a,b,hi,mul_le_mul_of_nonneg_right lo.le (show 0 ≤ t^8 by positivity)]

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem geoTest (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ m in atTop, ∀ k, k+2 ≤ K*2^m →
      ((v m:ℤ) ∣ defect (traceAt b m (X g u m)) k ↔
        defect (profile g u) (m+k) = 0) := by
  have esc : Tendsto (X g u) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (u i) (gp h i)) h.escape
  have poly := polynomial (x := profile g u) (fun i => by unfold profile; exact_mod_cast xp h i)
    (by simpa only [profile,Int.cast_natCast,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp esc)
    (by simpa only [profile,Int.cast_natCast,lift] using limit h)
  obtain ⟨N,z⟩ := eventually_atTop.1 (poly.and (esc.eventually (eventually_gt_atTop 2)))
  filter_upwards [eventually_ge_atTop N, size h lim K 9] with m mn s k len
  have eq : defect (traceAt b m (X g u m)) k ≡ defect (profile g u) (m+k) [ZMOD v m] := by
    simpa only [defect,add_assoc] using
      (((determinant h m k).mul (determinant h m (k+2))).sub ((determinant h m (k+1)).pow 2))
  apply zero eq
  let f (j : ℕ) := X g u (m+k+j)
  obtain ⟨j,hj,big⟩ := Finset.exists_max_image (Finset.range 3) f ⟨0,by decide⟩
  have l := Finset.mem_range.mp hj
  apply bound (t := (f j:ℤ))
  · exact_mod_cast (z (m+k+j) (by omega)).2
  · exact_mod_cast s (m+k+j) (by omega) (by omega)
  · intro r hr
    refine (z _ (by omega : N ≤ m+k+r)).1.trans ?_
    unfold profile
    exact_mod_cast Nat.pow_le_pow_left (big r (Finset.mem_range.mpr (by omega))) 4

theorem frequent (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    (ban : ∀ n : ℕ, ∀ A B C : ℤ, ¬ ∀ i : ℕ, 2*profile g u (n+i) = A*i^2+B*i+C) :
    ∃ᶠ m in atTop, ¬ (v m:ℤ) ∣ defect (traceAt b m (X g u m)) 0 := by
  intro no
  simp only [not_not] at no
  have geo : ∀ᶠ i in atTop, d (profile g u) i*d (profile g u) (i+2) =
      d (profile g u) (i+1)^2 := by
    filter_upwards [geoTest h lim 1,no,eventually_ge_atTop 1] with i t p a
    exact sub_eq_zero.mp ((t 0 (by have := i.lt_two_pow_self; omega)).mp p)
  have esc : Tendsto (X g u) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left (u i) (gp h i)) h.escape
  have ep : Tendsto (fun i => (profile g u i:ℝ)) atTop atTop := by
    simpa only [profile,Int.cast_natCast,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp esc
  have ra : Tendsto (fun i => (profile g u (i+1):ℝ)/profile g u i) atTop (𝓝 1) := by
    simpa only [profile,Int.cast_natCast,lift] using limit h
  have pos (i : ℕ) : 0 < profile g u i := by unfold profile; exact_mod_cast xp h i
  obtain ⟨K,bd⟩ := bounded pos ep ra geo
  refine EventSign263.defects pos ep ra (regular h hb lim) ?_ ban K bd (by simpa using geo)
  intro t
  refine (jump h t).mono ?_
  intro i e
  unfold lift at e
  unfold profile
  apply lt_sub_iff_add_lt.mpr
  rw [add_comm]
  exact_mod_cast e

#print axioms zero
#print axioms bound
#print axioms geoTest
#print axioms frequent
end SevenTest263
