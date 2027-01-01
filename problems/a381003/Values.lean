import Compute

/-!
# A dichotomy for the possible values at any index of A381003

All unspecified positions in the propagated map realize every large
enough value. Propagation finds every singleton fiber in one pass.
-/

namespace A381003
open OMA.S_oeis_a381003 Chains
open Std (HashMap)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/672bb61b9b7aaf84169307998ef0ad935687dbdb/reductions/oeis-a381003.R1.H1.R1.lean#L46-L163
-- Adapted from @thehalvo's grow. Allow an arbitrary offset M with
-- 13 * B < 2 * M and bound the new radius in terms of B and M.
private theorem recover {i k B M : ℕ} (big : 13 * B < 2 * M) (hi : i ≤ B) (hk : k ≤ 11) :
    (i + k * (M + i / 2)) / M = k := by
  have h := Nat.mul_le_mul hk (show i / 2 ≤ B / 2 by omega)
  have hs : i + k * (i / 2) < M := by omega
  rw [show i + k * (M + i / 2) =
      i + k * (i / 2) + k * M by ring,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]

theorem growWith (B M : ℕ) (big : 13 * B < 2 * M) (f : ℕ → ℕ) (hz : f 0 = 0)
    (hc : ∀ i, 0 < f i → i + f i ≤ B ∧
      f (i + f i) = if f i < i ∧ f (i - f i) = 0 then 0 else f i + f (i - f i)) :
    ∃ g : ℕ → ℕ, g 0 = 0 ∧
      (∀ i, 0 < g i → i + g i ≤ B + 11 * (M + B / 2) ∧
        g (i + g i) = if g i < i ∧ g (i - g i) = 0 then 0 else g i + g (i - g i)) ∧
      (∀ i, 0 < f i → g i = f i) ∧
      (∀ i, 0 < i → i ≤ B → f i = 0 → g i = M + i / 2) := by
  classical
  let t (i : ℕ) := M + i / 2
  let m (k : ℕ) : ℕ :=
    if k = 0 ∨ k = 1 then 1 else if k = 2 then 2 else
    if k = 4 then 3 else if k = 7 then 4 else 0
  let R (x v : ℕ) : Prop :=
    ∃ i k, 0 < i ∧ i ≤ B ∧ f i = 0 ∧ k ≤ 11 ∧ x = i + k * t i ∧ v = m k * t i
  have unique {x v w} (hv : R x v) (hw : R x w) : v = w := by
    obtain ⟨i, k, _, hi, _, hk, rfl, rfl⟩ := hv
    obtain ⟨j, l, _, hj, _, hl, he, rfl⟩ := hw
    have hkl : k = l := (recover big hi hk).symm.trans
      ((congrArg (fun u => u / M) he).trans (recover big hj hl))
    subst l
    have mono : StrictMono (fun u => u + k * t u) := by
      intro a b hab
      exact Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_left k (by dsimp [t]; omega))
    have : i = j := mono.injective he
    rw [this]
  let g (x : ℕ) := if h : ∃ v, R x v then h.choose else f x
  have gr {x v} (h : R x v) : g x = v := by
    have hex : ∃ w, R x w := ⟨v, h⟩
    exact (dif_pos hex).trans (unique hex.choose_spec h)
  have old (x : ℕ) (hx : x = 0 ∨ 0 < f x) : g x = f x := by
    have bound : x ≤ B := by
      rcases hx with rfl | h
      · omega
      · have := (hc x h).1
        omega
    apply dif_neg
    rintro ⟨v, i, k, hi, _, h0, _, he, _⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_mul, add_zero] at he
      subst x
      omega
    · have := Nat.le_mul_of_pos_left (t i) hk
      have hti : B < t i := by dsimp [t]; omega
      omega
  have gz := old 0 (.inl rfl) |>.trans hz
  have gap (i : ℕ) (hi : 0 < i) (hb : i ≤ B) (hf : f i = 0) : g i = t i :=
    gr ⟨i, 0, hi, hb, hf, by decide, by simp, by simp [m]⟩
  refine ⟨g, gz, ?_, fun i h => old i (.inr h), gap⟩
  intro x hx
  by_cases ho : 0 < f x
  · rw [old x (.inr ho)]
    obtain ⟨hb, he⟩ := hc x ho
    refine ⟨by omega, ?_⟩
    split at he
    · rename_i h
      have h1 := gap (x + f x) (by omega) hb he
      have h2 := gap (x - f x) (by omega) (by omega) h.2
      dsimp [t] at h1 h2
      rw [h1, h2, if_neg (by omega)]
      omega
    · rename_i h
      have hl := old (x - f x) (by omega)
      rw [old (x + f x) (.inr (by omega)), hl, if_neg h]
      exact he
  have hr : R x (g x) := by
    dsimp only [g] at hx ⊢
    split
    · rename_i h
      exact h.choose_spec
    · rename_i h
      rw [dif_neg h] at hx
      omega
  obtain ⟨i, k, hi, hb, hf, hk, he, hv⟩ := hr
  have table (j : ℕ) (hj : j ≤ 11) : g (i + j * t i) = m j * t i :=
    gr ⟨i, j, hi, hb, hf, hj, rfl, rfl⟩
  have a0 := gap i hi hb hf
  have a1 := table 1 (by decide)
  have a2 := table 2 (by decide)
  have a3 := table 3 (by decide)
  have a4 := table 4 (by decide)
  have a7 := table 7 (by decide)
  have a11 := table 11 (by decide)
  norm_num [m] at a1 a2 a3 a4 a7 a11
  have ti : t i > B := by dsimp [t]; omega
  have ts : t i ≤ M + B / 2 := by dsimp [t]; omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 7 := by
    by_contra h
    push Not at h
    simp [m, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] at hv
    omega
  rw [hv, he]
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · norm_num [m]
    rw [if_neg (by omega), Nat.sub_eq_zero_of_le (by omega), gz]
    omega
  · norm_num [m]
    rw [show i + t i + t i = i + 2 * t i by omega, a2, a0, if_neg (by omega)]
    omega
  · norm_num [m]
    rw [show i + 2 * t i + 2 * t i = i + 4 * t i by omega, a4, a0, if_neg (by omega)]
    omega
  · norm_num [m]
    rw [show i + 4 * t i + 3 * t i = i + 7 * t i by omega, a7,
        show i + 4 * t i - 3 * t i = i + t i by omega, a1, if_neg (by omega)]
    omega
  · norm_num [m]
    rw [show i + 7 * t i + 4 * t i = i + 11 * t i by omega, a11,
        show i + 7 * t i - 4 * t i = i + 3 * t i by omega, a3, if_pos (by omega)]
    omega

variable {m k : Map} {i d n : ℕ}

lemma output_closed (e : run n m = some k) : bad k = none := by
  induction n generalizing m with
  | zero => simp [run] at e
  | succ n ih =>
    rw [run] at e
    split at e
    · cases e; assumption
    rename_i j h
    cases ex : force m j with
    | none => simp [ex] at e
    | some v => exact ih (m := v) (by simpa [ex] using e)

def Allows (m : Map) (i d : ℕ) :=
  ∃ b, Valid b ∧ Fits m b ∧ b i = d

/-- A single offset is free to vary for a whole finite collection
of missing sites. Different missing sites may still be linked. -/
theorem simultaneous (z : 0 ∈ m) (e : propagate m = some k)
    {B M : ℕ} (bd : radius k ≤ B) (big : 13*B < 2*M) :
    ∃ b, Valid b ∧ Fits m b ∧ ∀ j ≤ B, j ∉ k → b j = M + j/2 := by
  have zero := run_mem 0 z e
  have cleanK := output_closed e
  have g := closed_diagram cleanK zero
  obtain ⟨a,az,ac,old,fill⟩ := growWith B M big _ g.1
    (fun x p => ⟨(g.2 x p).1.trans bd,(g.2 x p).2⟩)
  obtain ⟨b,v,fix⟩ := OMA.R_oeis_a381003_R1_H1_R1.extendDiagram _ _ az ac
  refine ⟨b,v,(run_forced z e v).mp ?_,?_⟩
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|p
    · exact v.1.trans g.1.symm
    have q := clean cleanK j hj
    rw [Done,if_neg p.ne'] at q
    have ok := old j q.1
    exact (fix j (ok.symm ▸ q.1)).trans ok
  · intro j hj hole
    have p : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
    have ok := fill j p hj (HashMap.getD_eq_fallback hole)
    exact (fix j (by omega)).trans ok

/-- A computable upper bound for the first point of the guaranteed tail. -/
def cutoff (k : Map) (i : ℕ) := 13 * max (radius k) i / 2 + 1 + i/2

theorem cofinite (z : 0 ∈ m) (e : propagate m = some k)
    (hole : i ∉ k) (large : cutoff k i ≤ d) : Allows m i d := by
  unfold cutoff at large
  obtain ⟨b,v,f,p⟩ := simultaneous z e (le_max_left (radius k) i)
    (M := d-i/2) (by omega)
  exact ⟨b,v,f,(p i (le_max_right _ _) hole).trans (by omega)⟩

theorem singleton (z : 0 ∈ m) (e : propagate m = some k) (hi : i ∈ k) :
    Allows m i d ↔ d = get k i := by
  constructor
  · rintro ⟨b,v,f,rfl⟩
    exact (run_forced z e v).mpr f i hi
  · rintro rfl
    obtain ⟨b,v,f⟩ := (run_sound z e).1
    exact ⟨b,v,(run_forced z e v).mp f,f i hi⟩

theorem forced_iff (z : 0 ∈ m) (e : propagate m = some k) :
    i ∈ k ↔ ∃! d, Allows m i d := by
  constructor
  · intro h
    exact ⟨_,(singleton z e h).mpr rfl,fun _ => (singleton z e h).mp⟩
  · rintro ⟨d,_,u⟩
    by_contra h
    have := u (cutoff k i + d + 1) (cofinite z e h (by omega))
    omega

end A381003

#print axioms A381003.simultaneous
#print axioms A381003.cofinite
#print axioms A381003.forced_iff
