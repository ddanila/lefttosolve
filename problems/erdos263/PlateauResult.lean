import PlateauTail
import WeightedSign
import PlateauJoin

/-! Growth from one-sided weighted control, including paths with oscillations. -/
namespace PlateauResult263
open Filter Topology Plateau263 PlateauBound263 WeightedSign263 Seed263 ReducedSeries263
open Curvature263

variable {X b : ℕ → ℕ} {n : ℕ}

def Quadratic (X : ℕ → ℕ) :=
  ∃ m, ∀ k : ℕ, 2*(X (m+k):ℤ) = E X m*k^2+(2*D X m-E X m)*k+2*X m

def Fast (X : ℕ → ℕ) := ∀ C : ℕ, ∀ᶠ i in atTop, (C:ℤ)*i^2 < X i

lemma integrated {m : ℕ} {a : ℤ} (h : ∀ i ≥ m, a ≤ E X i) (k : ℕ) :
    D X m+a*k ≤ D X (m+k) ∧
    2*(X m:ℤ)+2*D X m*k+a*k*((k:ℤ)-1) ≤ 2*X (m+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := h (m+k) (by omega)
    rw [← Nat.add_assoc]
    push_cast
    unfold E D at t
    unfold D at ih ⊢
    constructor <;> linarith

theorem growth (p : path b X n) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (mon : ∀ᶠ i in atTop, E X i ≤ E X (i+1)) : Quadratic X ∨ Fast X := by
  obtain ⟨m,l⟩ := eventually_atTop.1 mon
  by_cases small : ∃ B : ℤ, ∀ᶠ i in atTop, E X i ≤ B
  · obtain ⟨_,bd⟩ := small
    obtain ⟨r,w⟩ := PlateauTail263.freeze (mon.and bd)
    refine Or.inl ⟨r,fun k => ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      have u := (run (m := r) (L := k+1) (fun j _ => w (r+j) (by omega)) k (by omega)).2
      rw [← Nat.add_assoc]
      push_cast
      unfold D at u ih ⊢
      linarith
  right
  intro C
  let a := 16*((C:ℤ)+1)
  have f : ∃ᶠ i in atTop, a < E X i := by
    intro no
    exact small ⟨a,no.mono fun _ t => le_of_not_gt t⟩
  obtain ⟨r,mr,t⟩ := frequently_atTop.1 f m
  have bound (i : ℕ) (ri : r ≤ i) : a ≤ E X i := by
    induction i,ri using Nat.le_induction with
    | base => exact t.le
    | succ i ri ih => exact ih.trans (l i (by omega))
  obtain ⟨s,rs,u⟩ := frequently_atTop.1 (jumps p hb lim 0) r
  have d : 0 ≤ D X s := by
    unfold HankelOrbit263.lift at u
    rw [add_zero] at u
    exact sub_nonneg.mpr (by exact_mod_cast u.le)
  filter_upwards [eventually_ge_atTop (2*s+4)] with i hi
  let k := i-s
  have h := (integrated (m := s) (fun j sj => bound j (by omega)) k).2
  rw [show s+k = i by unfold k; omega] at h
  have l1 : (i:ℤ) ≤ 2*k := by unfold k; omega
  have l2 : (2:ℤ) ≤ k := by unfold k; omega
  have z : (i:ℤ)^2 ≤ 8*k*((k:ℤ)-1) := by nlinarith
  have q := mul_le_mul_of_nonneg_left z (Int.natCast_nonneg C)
  unfold a at h
  nlinarith [mul_nonneg d (Int.natCast_nonneg k)]

theorem weighted (p : path b X n) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (bd : ∀ᶠ i in atTop, |rest (X i) (D X i) (E X i)| < (X i:ℤ)^2*X (i+1))
    (weak : ∀ᶠ i in atTop, -1 ≤ (X (i+1):ℝ)*InputSign263.test b i) :
    Quadratic X ∨ Fast X := by
  apply growth p hb lim
  filter_upwards [bd,weak,eventually_ge_atTop n,eventually_ge_atTop 6] with i a c l k
  by_contra! no
  have t := (cost p l k a).2 (sub_neg.mpr no)
  have u : ((E X (i+1)-E X i:ℤ):ℝ) ≤ -1 := by
    exact_mod_cast (show E X (i+1)-E X i ≤ -1 by omega)
  linarith

theorem regular (p : path b X n) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (pos : ∀ᶠ i in atTop, 0 < F X i)
    (cap : ∀ᶠ i in atTop, 82*D X i^3 ≤ (X i:ℤ)^2) :
    Quadratic X ∨ Fast X :=
  growth p hb lim ((stable (good p hb lim pos) cap).mono fun _ h => h.1)

#print axioms integrated
#print axioms growth
#print axioms weighted
#print axioms regular
end PlateauResult263
