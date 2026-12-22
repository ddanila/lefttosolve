import EventRank

/-! A pointwise budget cannot stay small on an orbit with unbounded rises. -/
namespace EventBudget263
open EventRank263 Filter

def jump (x : ℕ → ℤ) (i : ℕ) := x (i+1)-x i
def curve (x : ℕ → ℤ) (i : ℕ) := jump x (i+1)-jump x i
def size (x : ℕ → ℤ) (i : ℕ) :=
  max (max |jump x i| |jump x (i+1)|) (max |jump x (i+2)| |jump x (i+3)|)
def cost (x : ℕ → ℤ) (i : ℕ) := |d x i|+32*size x i^3

variable {x : ℕ → ℤ}

lemma small {i : ℕ} (h : cost x i < x i) :
    curve x i*curve x (i+2) = curve x (i+1)^2 := by
  let a := jump x i
  let b := jump x (i+1)
  let c := jump x (i+2)
  let e := jump x (i+3)
  let m := size x i
  let K := curve x i*curve x (i+2)-curve x (i+1)^2
  have eq : d x i = x i*K - a^2*(e-3*c+3*b-a) +
      2*a*(b-a)*(c-2*b+a)-(b-a)^3 := by
    unfold K curve a b c e jump d; ring
  have A : |a| ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have B : |b| ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have C : |c| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have E : |e| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have pm := (abs_nonneg a).trans A
  have R : |e-3*c+3*b-a| ≤ 8*m := by
    have := abs_le.mp A; have := abs_le.mp B; have := abs_le.mp C; have := abs_le.mp E
    apply abs_le.mpr; constructor <;> omega
  have S : |c-2*b+a| ≤ 4*m := by
    have := abs_le.mp A; have := abs_le.mp B; have := abs_le.mp C
    apply abs_le.mpr; constructor <;> omega
  have T : |b-a| ≤ 2*m := by
    have := abs_le.mp A; have := abs_le.mp B
    apply abs_le.mpr; constructor <;> omega
  have p : |a^2*(e-3*c+3*b-a)| ≤ m^2*(8*m) := by
    rw [abs_mul,abs_pow]; gcongr
  have q : |2*a*(b-a)*(c-2*b+a)| ≤ 2*m*(2*m)*(4*m) := by
    simp only [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]; gcongr
  have r : |(b-a)^3| ≤ (2*m)^3 := by rw [abs_pow]; gcongr
  have bounds : |x i*K| ≤ cost x i := by
    unfold cost
    change _ ≤ |d x i|+32*m^3
    have := abs_le.mp p; have := abs_le.mp q; have := abs_le.mp r
    have := abs_le.mp (le_refl |d x i|)
    apply abs_le.mpr
    constructor <;> linarith
  by_contra ne
  have nz : K ≠ 0 := sub_ne_zero.mpr ne
  have one : 1 ≤ |K| := by have := abs_pos.mpr nz; omega
  rw [abs_mul] at bounds
  exact h.not_ge ((le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) one).trans bounds))

lemma cube {i : ℕ} (h : cost x i < x i) : |jump x i|^3 < x i := by
  have a : |jump x i| ≤ size x i := le_trans (le_max_left _ _) (le_max_left _ _)
  have p := (abs_nonneg _).trans a
  unfold cost at h
  have l := pow_le_pow_left₀ (abs_nonneg _) a 3
  linarith [abs_nonneg (d x i),pow_nonneg p 3]

lemma envelope (h : ∀ i, cost x i < x i) (K : ℤ)
    (kp : 1 ≤ K) (base : x 0 ≤ K^2) (i : ℕ) : x i ≤ (K+i)^2 := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have t := cube (h i)
    have j : |jump x i| ≤ K+i := by
      by_contra! no
      have g : 1 ≤ K+i := by omega
      have w := pow_le_pow_left₀ (show 0 ≤ K+i+1 by omega) (show K+i+1 ≤ |jump x i| by omega) 3
      nlinarith [mul_nonneg (show 0 ≤ K+i by omega) (sq_nonneg (K+i))]
    rw [Nat.cast_succ]
    have := (le_abs_self _).trans j
    unfold jump at this
    linarith

lemma force (h : ∀ i, cost x i < x i)
    (rise : ∀ z : ℤ, ∃ i, z < jump x i) : False := by
  have f (i : ℕ) := small (h i)
  have nz (i : ℕ) : curve x i ≠ 0 := by
    intro z
    have tail (j : ℕ) (l : i ≤ j) : curve x j = 0 ∧ jump x j = jump x i := by
      induction j,l using Nat.le_induction with
      | base => exact ⟨z,rfl⟩
      | succ j le ih =>
        have e := f j
        rw [ih.1,zero_mul] at e
        have a := ih.1
        unfold curve at a
        exact ⟨by nlinarith,by omega⟩
    obtain ⟨j,l⟩ := rise (Finset.sup' (Finset.range (i+1)) (by simp) (jump x))
    have top (k : ℕ) (hk : k ≤ i) := Finset.le_sup' (jump x)
      (show k ∈ Finset.range (i+1) by simp; omega)
    rcases le_total j i with a|a
    · exact l.not_ge (top j a)
    · rw [(tail j a).2] at l
      exact l.not_ge (top i le_rfl)
  have forward (i : ℕ) (inc : jump x i < jump x (i+2)) :
      jump x (i+2) < jump x (i+4) := by
    have first : 0 < curve x i+curve x (i+1) := by simp only [curve, add_assoc, Nat.reduceAdd]; omega
    have e : curve x i^2*(curve x (i+2)+curve x (i+3)) =
        curve x (i+1)^2*(curve x i+curve x (i+1)) := by
      apply mul_left_cancel₀ (nz (i+1))
      linear_combination curve x i^2 * f (i+1) +
        (curve x i*curve x (i+1)+curve x i*curve x (i+2)+curve x (i+1)^2)*f i
    have pos := mul_pos (sq_pos_of_ne_zero (nz (i+1))) first
    rw [← e] at pos
    have := pos_of_mul_pos_right pos (sq_nonneg _)
    simp only [curve, add_assoc, Nat.reduceAdd] at this
    omega
  obtain ⟨j,start⟩ : ∃ j, jump x j < jump x (j+2) := by
    by_contra! no
    obtain ⟨i,hi⟩ := rise (max (jump x 0) (jump x 1))
    apply hi.not_ge
    clear hi
    induction i using Nat.twoStepInduction with
    | zero => exact le_max_left _ _
    | one => exact le_max_right _ _
    | more i ih _ => exact (no i).trans ih
  have growth (k : ℕ) : jump x j+k ≤ jump x (j+2*k) ∧
      jump x (j+2*k) < jump x (j+2*k+2) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [show j+2*(k+1)=j+2*k+2 by omega,Nat.cast_succ]
      exact ⟨by omega,forward _ ih.2⟩
  let K := (x 0).natAbs
  have p := cube (h 0)
  have xp : 0 < x 0 := lt_of_le_of_lt (by positivity) p
  have kp : 1 ≤ (K:ℤ) := by unfold K; omega
  have base : x 0 ≤ (K:ℤ)^2 := by
    have := le_abs_self (x 0)
    unfold K
    rw [Int.natCast_natAbs]
    nlinarith
  let k := K+j+2*(jump x j).natAbs+100
  have g := (growth k).1
  have u := (cube (h (j+2*k))).trans_le (envelope h K kp base _)
  have v := le_abs_self (jump x (j+2*k))
  have a : (k:ℤ) ≤ 2*|jump x (j+2*k)| := by unfold k at *; omega
  have r : 100 ≤ (k:ℤ) := by unfold k; omega
  have b : (K:ℤ)+(↑(j+2*k):ℤ) ≤ 3*k := by unfold k; omega
  have c := pow_le_pow_left₀ (by positivity) a 3
  have d := pow_le_pow_left₀ (by positivity) b 2
  nlinarith [mul_nonneg (show (0:ℤ) ≤ (k:ℤ)-100 by omega) (sq_nonneg (k:ℤ))]

theorem frequent (rise : ∀ z : ℤ, ∃ᶠ i in atTop, z < jump x i) :
    ∃ᶠ i in atTop, x i ≤ cost x i := by
  intro no
  obtain ⟨N,h⟩ := eventually_atTop.1 no
  apply force (x := fun i => x (N+i))
  · intro i
    simpa only [cost,d,size,jump,add_assoc] using lt_of_not_ge (h (N+i) (by omega))
  intro z
  obtain ⟨i,l,e⟩ := frequently_atTop.1 (rise z) N
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨k,by simpa only [jump,add_assoc] using e⟩

#print axioms small
#print axioms envelope
#print axioms force
#print axioms frequent
end EventBudget263
