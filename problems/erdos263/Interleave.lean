import OriginContrast

/-! A persistent stride contrast gives twelve quadratic branches and ends cancellation. -/
namespace Interleave263
open Filter Finset Joint263 HistoryPrimes263 OriginContrast263 HankelOrbit263

def bend (x : ℕ → ℕ) (i : ℕ) : ℤ := x (i+24)-2*(x (i+12):ℤ)+x i

theorem fixed {x : ℕ → ℕ} {n : ℕ} (same : ∀ i ≥ n, left x i = right x i) :
    ∀ i ≥ n, bend x i = bend x n := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have e := same i hi
    unfold left right at e
    unfold bend at *
    rw [show i+1+24=i+25 by omega, show i+1+12=i+13 by omega]
    omega

theorem branches {x : ℕ → ℕ} {n : ℕ} (same : ∀ i ≥ n, left x i = right x i)
    (r : ℕ) : ∃ B C : ℤ, ∀ k : ℕ,
    2*(x (n+r+12*k):ℤ) = bend x n*k^2+B*k+C := by
  let y (k : ℕ) : ℤ := x (n+r+12*k)
  have f (i : ℕ) : y (i+2)-2*y (i+1)+y i = bend x n := by
    rw [← fixed same (n+r+12*i) (by omega)]
    simp only [bend,y,Nat.mul_add,add_assoc]
  refine ⟨2*(y 1-y 0)-bend x n,2*y 0,?_⟩
  intro k
  change 2*y k = _
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more i ih jh =>
    push_cast at *
    linear_combination 2*f i + 2*jh - ih

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

omit h in
theorem factor {i j : ℕ} (le : i ≤ j) : (G g i:ℤ) ∣ (X g u j:ℤ) := by
  have t : G g i ∣ G g j := prod_dvd_prod_of_subset _ _ g (range_mono le)
  exact_mod_cast dvd_mul_of_dvd_left t (u j)

theorem divisor {n : ℕ} (same : ∀ i ≥ n, left (X g u) i = right (X g u) i) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ i ≥ n, (G g i:ℤ) ∣ c := by
  by_cases z : bend (X g u) n = 0
  · let step (i : ℕ) : ℤ := X g u (i+12)-(X g u i:ℤ)
    have per (i : ℕ) (hi : n ≤ i) : step (i+12) = step i := by
      have e := (fixed same i hi).trans z
      unfold bend at e
      unfold step
      rw [show i+12+12=i+24 by omega]
      omega
    have eq (k : ℕ) : step (n+12*k) = step n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ,← add_assoc,per _ (by omega),ih]
    refine ⟨step n,?_,?_⟩
    · intro bad
      have flat (k : ℕ) : X g u (n+12*k) = X g u n := by
        induction k with
        | zero => simp
        | succ k ih =>
          have q := (eq k).trans bad
          unfold step at q
          rw [Nat.mul_succ,← add_assoc]
          omega
      obtain ⟨m,hm⟩ := eventually_atTop.1 (h.escape.eventually (eventually_gt_atTop (X g u n)))
      have e := (hm (n+12*m) (by omega)).trans_le
        (Nat.le_mul_of_pos_left _ (gp h (n+12*m)))
      exact (flat m).not_gt e
    · intro i hi
      rw [← eq i]
      exact dvd_sub (factor (g := g) (u := u) (by omega)) (factor (g := g) (u := u) (by omega))
  · refine ⟨_,z,?_⟩
    intro i hi
    rw [← fixed same i hi]
    exact dvd_add (dvd_sub (factor (g := g) (u := u) (by omega))
      (dvd_mul_of_dvd_right (factor (g := g) (u := u) (by omega)) _)) (factor le_rfl)

theorem clean (same : ∀ᶠ i in atTop, left (X g u) i = right (X g u) i) :
    ∀ᶠ i in atTop, g i = 1 := by
  obtain ⟨n,ok⟩ := eventually_atTop.1 same
  obtain ⟨c,ne,d⟩ := divisor h ok
  have mono : Monotone (G g) := monotone_nat_of_le_succ fun i => by
    unfold G
    rw [prod_range_succ]
    exact Nat.le_mul_of_pos_right _ (h.move i).1
  have bd (i : ℕ) (hi : n ≤ i) : G g i ≤ c.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr ne) (by simpa using Int.natAbs_dvd_natAbs.mpr (d i hi))
  let p (k : ℕ) := ∃ i ≥ n, G g i = k
  classical
  obtain ⟨m,hm,e⟩ := Nat.findGreatest_spec (bd n le_rfl) (show p (G g n) from ⟨n,le_rfl,rfl⟩)
  filter_upwards [eventually_ge_atTop m] with i hi
  have l : G g (i+1) ≤ G g m := by
    rw [e]
    by_contra! gt
    exact Nat.findGreatest_is_greatest gt (bd _ (by omega)) ⟨i+1,by omega,rfl⟩
  have q : G g i*g i = G g i := by
    have w := le_antisymm (l.trans (mono hi)) (mono (Nat.le_succ i))
    unfold G at *
    rwa [prod_range_succ] at w
  exact Nat.eq_of_mul_eq_mul_left (gp h i) (q.trans (mul_one _).symm)

#print axioms fixed
#print axioms branches
#print axioms factor
#print axioms divisor
#print axioms clean
end Interleave263
