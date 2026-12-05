import Mathlib

open scoped BigOperators

namespace SquareFlow

def IsConservative {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (f : E → ℤ) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e

theorem liftTwoCirculations {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (removed : E) (x y : E → ℤ)
    (hx : IsConservative src tgt x) (hy : IsConservative src tgt y)
    (bounds : ∀ e, |x e| ≤ 1 ∧ |y e| ≤ 1)
    (support : ∀ e, (x e = 0 ∧ y e = 0) ↔ e = removed) :
    ∃ f : E → ℤ, f removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |f e| ∧ |f e| < 4) ∧ IsConservative src tgt f := by
  let f (e : E) := x e + 2 * y e
  have zero_iff (e : E) : f e = 0 ↔ e = removed := by
    rw [← support e]
    obtain ⟨hb₁,hb₂⟩ := bounds e
    rw [abs_le] at hb₁ hb₂
    dsimp only [f]
    omega
  refine ⟨f, (zero_iff removed).2 rfl, ?_, ?_⟩
  · intro e he
    have hn : f e ≠ 0 := fun h => he ((zero_iff e).1 h)
    refine ⟨abs_pos.mpr hn, ?_⟩
    obtain ⟨hb₁,hb₂⟩ := bounds e
    rw [abs_le] at hb₁ hb₂
    rw [abs_lt]
    dsimp only [f]
    omega
  · intro v
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, hx v, hy v]

/-- Edge-disjoint unit circulations give a unit circulation on their union. -/
theorem sumDisjointCirculations {V E I : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (cycles : Finset I) (f : I → E → ℤ)
    (conservative : ∀ i ∈ cycles, IsConservative src tgt (f i))
    (bound : ∀ i ∈ cycles, ∀ e, f i e ≠ 0 → |f i e| = 1)
    (disjoint : ∀ i ∈ cycles, ∀ j ∈ cycles, ∀ e, f i e ≠ 0 → f j e ≠ 0 → i = j) :
    let g (e : E) := ∑ i ∈ cycles, f i e
    IsConservative src tgt g ∧
      ∀ e, (g e ≠ 0 ↔ ∃ i ∈ cycles, f i e ≠ 0) ∧ (g e ≠ 0 → |g e| = 1) := by
  dsimp only
  constructor
  · intro v
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun e => src e = v))]
    exact Finset.sum_congr rfl fun i hi => conservative i hi v
  · intro e
    by_cases h : ∃ i ∈ cycles, f i e ≠ 0
    · obtain ⟨i, hi, hne⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji =>
        by by_contra hn; exact hji (disjoint j hj i hi e hn hne))]
      exact ⟨⟨fun _ => ⟨i, hi, hne⟩, fun _ => hne⟩, bound i hi e⟩
    · have hzero : (∑ i ∈ cycles, f i e) = 0 :=
        Finset.sum_eq_zero fun i hi => by by_contra hn; exact h ⟨i, hi, hn⟩
      simp [hzero, h]


def LocalColors (a b c : ℤ) : Prop :=
    (a % 4 = 2 ∧ b % 4 = c % 4) ∨
    (b % 4 = 2 ∧ a % 4 = c % 4) ∨
    (c % 4 = 2 ∧ a % 4 = b % 4)

private instance (a b c : ℤ) : Decidable (LocalColors a b c) := by
  unfold LocalColors
  infer_instance

private theorem residueTable : ∀ a b c : Fin 7,
    (a : ℤ) ≠ 3 → (b : ℤ) ≠ 3 → (c : ℤ) ≠ 3 →
    (a : ℤ) + (b : ℤ) + (c : ℤ) = 9 →
    LocalColors ((a : ℤ) - 3) ((b : ℤ) - 3) ((c : ℤ) - 3) := by decide +kernel

theorem signedBounds {a b c : ℤ} (ha : 0 < |a| ∧ |a| < 4)
    (hb : 0 < |b| ∧ |b| < 4) (hc : 0 < |c| ∧ |c| < 4)
    (h : a + b + c = 0) : LocalColors a b c := by
  rcases ha with ⟨ha',ha⟩
  rcases hb with ⟨hb',hb⟩
  rcases hc with ⟨hc',hc⟩
  rw [abs_lt] at ha hb hc
  rw [abs_pos] at ha' hb' hc'
  let a' : Fin 7 := ⟨(a+3).toNat, by omega⟩
  let b' : Fin 7 := ⟨(b+3).toNat, by omega⟩
  let c' : Fin 7 := ⟨(c+3).toNat, by omega⟩
  have ea : (a' : ℤ) = a + 3 := by change (Int.toNat (a+3) : ℤ) = _; omega
  have eb : (b' : ℤ) = b + 3 := by change (Int.toNat (b+3) : ℤ) = _; omega
  have ec : (c' : ℤ) = c + 3 := by change (Int.toNat (c+3) : ℤ) = _; omega
  have good := residueTable a' b' c'
  rw [ea,eb,ec,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at good
  exact good (by omega) (by omega) (by omega) (by omega)

end SquareFlow

namespace SquareFlow

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
variable {G : SimpleGraph V} (src tgt : E → V) (identify : G.Dart → E)

def dartValue (d : G.Dart) (e : E) : ℤ :=
  if e = identify d then (if src e = d.fst then 1 else -1) else 0

def walkValue {a b : V} (w : G.Walk a b) (e : E) : ℤ :=
  (w.darts.map (fun d => dartValue src identify d e)).sum

private theorem dartNet
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    (d : G.Dart) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), dartValue src identify d e) -
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), dartValue src identify d e) =
    (if d.snd = v then (1 : ℤ) else 0) - (if d.fst = v then 1 else 0) := by
  have hn := d.adj.ne
  simp only [Finset.sum_filter, dartValue]
  have eval (endpt : E → V) :
      (∑ e : E, if endpt e = v then
        if e = identify d then (if src e = d.fst then (1 : ℤ) else -1) else 0 else 0) =
      if endpt (identify d) = v then (if src (identify d) = d.fst then 1 else -1) else 0 := by
    calc
      _ = ∑ e : E, if e = identify d then
          (if endpt (identify d) = v then (if src (identify d) = d.fst then 1 else -1) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e = identify d
        · subst e; simp
        · simp [he]
      _ = _ := by simp
  rw [eval, eval]
  rcases orient d with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · simp [hs, ht]
  · simp only [hs, ht, hn.symm, if_false]
    split_ifs <;> omega

theorem walkNet
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    {a b : V} (w : G.Walk a b) (v : V) :
    (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), walkValue src identify w e) -
    (∑ e ∈ Finset.univ.filter (fun e => src e = v), walkValue src identify w e) =
    (if b = v then (1 : ℤ) else 0) - (if a = v then 1 else 0) := by
  induction w with
  | nil => simp [walkValue]
  | @cons a b c h w ih =>
    let d : G.Dart := ⟨(a,b),h⟩
    have hh := dartNet src tgt identify orient d v
    change _ = (if b = v then (1 : ℤ) else 0) - (if a = v then 1 else 0) at hh
    simp only [walkValue, SimpleGraph.Walk.darts_cons, List.map_cons,
      List.sum_cons, Finset.sum_add_distrib] at ih ⊢
    change (_ + _) - (_ + _) = _
    linarith only [ih, hh]

omit [Fintype E] in
private theorem listSupport (l : List G.Dart) (hn : (l.map identify).Nodup) (e : E) :
    let v := (l.map (fun d => dartValue src identify d e)).sum
    (e ∉ l.map identify → v = 0) ∧ (e ∈ l.map identify → |v| = 1) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h0,h1⟩ := ih hn.2
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases h : e = identify d
    · subst e
      rw [h0 hn.1]
      simp only [dartValue, if_true, add_zero, true_or, not_true_eq_false,
        false_implies, true_and, true_implies]
      split_ifs <;> decide
    · have hzero : dartValue src identify d e = 0 := by simp [dartValue, h]
      simpa only [hzero, zero_add, h, false_or] using And.intro h0 h1

theorem cycleCirculation
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    {a : V} (w : G.Walk a a) (hn : (w.darts.map identify).Nodup) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      (∀ e, e ∉ w.darts.map identify → f e = 0) ∧
      (∀ e, e ∈ w.darts.map identify → |f e| = 1) := by
  refine ⟨walkValue src identify w, ?_, ?_, ?_⟩
  · intro v
    exact sub_eq_zero.mp (by simpa using walkNet src tgt identify orient w v)
  · intro e
    exact (listSupport src identify w.darts hn e).1
  · intro e
    exact (listSupport src identify w.darts hn e).2

end SquareFlow
