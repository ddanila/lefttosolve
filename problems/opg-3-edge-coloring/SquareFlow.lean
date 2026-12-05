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
namespace SquareFlow

open SimpleGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Orient the cycles of a finite simple graph on the edges allowed by its adjacency relation. -/
theorem graphCirculation (G : SimpleGraph V) (hG : G.IsCycles)
    (src tgt : E → V) (identify : G.Dart → E)
    (orient : ∀ d : G.Dart, (src (identify d) = d.fst ∧ tgt (identify d) = d.snd) ∨
      (src (identify d) = d.snd ∧ tgt (identify d) = d.fst))
    (unique : Function.Injective (fun e => s(src e, tgt e))) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ e, (f e ≠ 0 ↔ G.Adj (src e) (tgt e)) ∧ (f e ≠ 0 → |f e| = 1) := by
  classical
  let key (e : E) := s(src e, tgt e)
  have key_dart (d : G.Dart) : key (identify d) = d.edge := by
    rcases orient d with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · simp [key, Dart.edge, hs, ht]
    · simp [key, Dart.edge, hs, ht, Sym2.eq_swap]
  have component (c : G.ConnectedComponent) :
      ∃ f : E → ℤ, IsConservative src tgt f ∧
        ∀ e, (f e ≠ 0 ↔ G.Adj (src e) (tgt e) ∧ src e ∈ c.supp) ∧
          (f e ≠ 0 → |f e| = 1) := by
    by_cases active : ∃ v ∈ c.supp, (G.neighborSet v).Nonempty
    · obtain ⟨v,hv,hn⟩ := active
      obtain ⟨w, hw, hverts⟩ := hG.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
      have mapping : (w.darts.map identify).map key = w.edges := by
        rw [List.map_map, Walk.edges_eq_map_darts]
        exact List.map_congr_left (fun d _ => key_dart d)
      have hd : (w.darts.map identify).Nodup :=
        List.Nodup.of_map key (by rw [mapping]; exact hw.isTrail.edges_nodup)
      obtain ⟨f, hf, hz, hu⟩ := cycleCirculation src tgt identify orient w hd
      refine ⟨f, hf, fun e => ⟨?_, ?_⟩⟩
      have hm : e ∈ w.darts.map identify ↔ key e ∈ w.edges := by
        rw [← mapping]
        constructor
        · intro h
          exact List.mem_map.mpr ⟨e,h,rfl⟩
        · intro h
          obtain ⟨e',h',he⟩ := List.mem_map.mp h
          exact unique he ▸ h'
      have adj : key e ∈ w.edges ↔ w.toSubgraph.Adj (src e) (tgt e) :=
        w.mem_edges_toSubgraph.symm
      constructor
      · intro nonzero
        have hmem : e ∈ w.darts.map identify := by by_contra h; exact nonzero (hz e h)
        have hadj := adj.mp (hm.mp hmem)
        exact ⟨w.toSubgraph.adj_sub hadj, hverts ▸ w.toSubgraph.edge_vert hadj⟩
      · rintro ⟨hadj, hs⟩ hz'
        have hv' : src e ∈ w.toSubgraph.verts := hverts.symm ▸ hs
        have hadj' := (hw.adj_toSubgraph_iff_of_isCycles hG hv' (tgt e)).2 hadj
        have unit := hu e (hm.mpr (adj.mpr hadj'))
        simp [hz'] at unit
      · intro h
        by_cases hm' : e ∈ w.darts.map identify
        · exact hu e hm'
        · exact (h (hz e hm')).elim
    · refine ⟨fun _ => 0, by simp [IsConservative], ?_⟩
      intro e
      simp only [ne_eq, not_true_eq_false, false_iff, false_implies, and_true]
      rintro ⟨ha, hs⟩
      exact active ⟨src e, hs, ⟨tgt e, ha⟩⟩
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  choose f hf using component
  have hh := sumDisjointCirculations src tgt Finset.univ f
    (fun c _ => (hf c).1) (fun c _ e => ((hf c).2 e).2)
    (by
      intro i _ j _ e hi hj
      have h₁ := (((hf i).2 e).1.mp hi).2
      have h₂ := (((hf j).2 e).1.mp hj).2
      rw [ConnectedComponent.mem_supp_iff] at h₁ h₂
      exact h₁.symm.trans h₂)
  refine ⟨_, hh.1, fun e => ⟨?_, (hh.2 e).2⟩⟩
  rw [(hh.2 e).1]
  constructor
  · rintro ⟨c, _, hc⟩
    exact (((hf c).2 e).1.mp hc).1
  · intro ha
    refine ⟨G.connectedComponentMk (src e), Finset.mem_univ _, ((hf _).2 e).1.mpr ⟨ha, ?_⟩⟩
    simp

end SquareFlow
namespace SquareFlow

open SimpleGraph

variable {V E : Type*}

def supportGraph (src tgt : E → V) (P : E → Prop) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ e, P e ∧ s(src e, tgt e) = s(a,b)
  symm := by
    constructor
    intro a b h
    obtain ⟨hne,e,he,hkey⟩ := h
    exact ⟨hne.symm,e,he,hkey.trans Sym2.eq_swap⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem supportCirculation [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (P : E → Prop) (hG : (supportGraph src tgt P).IsCycles)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e))) :
    ∃ f : E → ℤ, IsConservative src tgt f ∧
      ∀ e, (f e ≠ 0 ↔ P e) ∧ (f e ≠ 0 → |f e| = 1) := by
  classical
  let G := supportGraph src tgt P
  let identify (d : G.Dart) : E := Classical.choose d.adj.2
  obtain ⟨f, hf, he⟩ := graphCirculation G hG src tgt identify
    (fun d => Sym2.eq_iff.mp (Classical.choose_spec d.adj.2).2) unique
  refine ⟨f,hf,fun e => ⟨((he e).1).trans ?_,(he e).2⟩⟩
  constructor
  · rintro ⟨_,e',hP,hkey⟩
    exact unique hkey ▸ hP
  · intro h
    exact ⟨loopless e,e,h,rfl⟩

theorem cardNeighbors (src tgt : E → V) (P : E → Prop) (v : V)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e))) :
    ((supportGraph src tgt P).neighborSet v).ncard =
      Nat.card {e : E // P e ∧ (src e = v ∨ tgt e = v)} := by
  classical
  let adj := (supportGraph src tgt P).neighborSet v
  let inc := {e : E // P e ∧ (src e = v ∨ tgt e = v)}
  let other (e : E) := if src e = v then tgt e else src e
  have pair (e : inc) : s(src e, tgt e) = s(v,other e) := by
    rcases e.prop.2 with hs | ht
    · simp [other,hs]
    · have hne : src (e : E) ≠ v := by simpa only [ht] using loopless e
      simp [other, hne, ht, Sym2.eq_swap]
  let neighbor (e : inc) : adj := ⟨other e, by
    have ne : v ≠ other e := by
      rcases e.prop.2 with hs | ht
      · simpa [other,hs] using loopless e
      · have hne : src (e : E) ≠ v := by simpa only [ht] using loopless e
        simpa [other,hne,ht] using (loopless e).symm
    exact ⟨ne,e,e.prop.1,pair e⟩⟩
  have bij : Function.Bijective neighbor := by
    constructor
    · intro e f h
      apply Subtype.ext
      apply unique
      change s(src e,tgt e) = s(src f,tgt f)
      rw [pair e,pair f,show other e = other f from congrArg Subtype.val h]
    · intro w
      have hw : v ≠ w ∧ ∃ e, P e ∧ s(src e, tgt e) = s(v, (w : V)) := w.prop
      obtain ⟨_,e,hP,he⟩ := hw
      obtain ⟨hs,ht⟩ | ⟨hs,ht⟩ := Sym2.eq_iff.mp he
      · refine ⟨⟨e,hP,Or.inl hs⟩,Subtype.ext ?_⟩
        change other e = _
        simp [other,hs,ht]
      · refine ⟨⟨e,hP,Or.inr ht⟩,Subtype.ext ?_⟩
        change other e = _
        have hn : src e ≠ v := ht ▸ loopless e
        simp only [other,if_neg hn,hs]
  exact (Nat.card_congr (Equiv.ofBijective neighbor bij)).symm

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- A binary-coordinate support with even incidence is a union of cycles in a cubic graph. -/
theorem evenSupportIsCycles (src tgt : E → V) (P : E → Prop)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3)
    (even : ∀ v, Even (Nat.card {e : E // P e ∧ (src e = v ∨ tgt e = v)})) :
    (supportGraph src tgt P).IsCycles := by
  intro v hv
  have pos := (Set.ncard_pos (s := (supportGraph src tgt P).neighborSet v)).2 hv
  rw [cardNeighbors src tgt P v loopless unique] at pos ⊢
  let incl : {e : E // P e ∧ (src e = v ∨ tgt e = v)} →
      {e : E // src e = v ∨ tgt e = v} := fun e => ⟨e, e.prop.2⟩
  have hb := Nat.card_le_card_of_injective incl (by
    intro x y he
    exact Subtype.ext (congrArg (fun z : {e : E // src e = v ∨ tgt e = v} => (z : E)) he))
  obtain ⟨k,hk⟩ := even v
  have hc := degree v
  omega

theorem liftEvenSupports (src tgt : E → V) (removed : E) (P Q : E → Prop)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3)
    (evenP : ∀ v, Even (Nat.card {e : E // P e ∧ (src e = v ∨ tgt e = v)}))
    (evenQ : ∀ v, Even (Nat.card {e : E // Q e ∧ (src e = v ∨ tgt e = v)}))
    (support : ∀ e, (¬ P e ∧ ¬ Q e) ↔ e = removed) :
    ∃ f : E → ℤ, f removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |f e| ∧ |f e| < 4) ∧ IsConservative src tgt f := by
  obtain ⟨x,hx,hx'⟩ := supportCirculation src tgt P
    (evenSupportIsCycles src tgt P loopless unique degree evenP) loopless unique
  obtain ⟨y,hy,hy'⟩ := supportCirculation src tgt Q
    (evenSupportIsCycles src tgt Q loopless unique degree evenQ) loopless unique
  apply liftTwoCirculations src tgt removed x y hx hy
  · intro e
    constructor
    · by_cases h : x e = 0
      · simp [h]
      · simp [(hx' e).2 h]
    · by_cases h : y e = 0
      · simp [h]
      · simp [(hy' e).2 h]
  · intro e
    have hx0 := not_congr (hx' e).1
    have hy0 := not_congr (hy' e).1
    simp only [not_not] at hx0 hy0
    rw [hx0,hy0,support]

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype E] [DecidableEq V]

def ModTwoConservative (src tgt : E → V) (x : E → ZMod 2) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), x e =
    ∑ e ∈ Finset.univ.filter (fun e => src e = v), x e

theorem ModTwoConservative.cast {src tgt : E → V} {f : E → ℤ}
    (h : IsConservative src tgt f) : ModTwoConservative src tgt (fun e => f e) := by
  intro v
  have hv := congrArg (fun z : ℤ => (z : ZMod 2)) (h v)
  simpa only [Int.cast_sum] using hv

theorem ModTwoConservative.add {src tgt : E → V} {x y : E → ZMod 2}
    (hx : ModTwoConservative src tgt x) (hy : ModTwoConservative src tgt y) :
    ModTwoConservative src tgt (fun e => x e + y e) := by
  intro v
  simp only [Finset.sum_add_distrib, hx v, hy v]

theorem ModTwoConservative.evenSupport {src tgt : E → V} {x : E → ZMod 2}
    (h : ModTwoConservative src tgt x) (loopless : ∀ e, src e ≠ tgt e) :
    ∀ v, Even (Nat.card {e : E // x e ≠ 0 ∧ (src e = v ∨ tgt e = v)}) := by
  classical
  intro v
  let incoming := Finset.univ.filter (fun e : E => tgt e = v)
  let outgoing := Finset.univ.filter (fun e : E => src e = v)
  let A := incoming.filter (fun e => x e ≠ 0)
  let B := outgoing.filter (fun e => x e ≠ 0)
  have hc (S : Finset E) : (∑ e ∈ S, x e) = ((S.filter (fun e => x e ≠ 0)).card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    have hx : ∀ z : ZMod 2, z = (if z ≠ 0 then 1 else 0) := by decide
    exact hx (x e)
  have he : (A.card : ZMod 2) = B.card :=
    (hc incoming).symm.trans ((h v).trans (hc outgoing))
  have hm : A.card % 2 = B.card % 2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  have hd : Disjoint A B := Finset.disjoint_left.mpr (by
    intro e ha hb
    have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact loopless e (hs.trans ht.symm))
  have hunion : (Finset.univ.filter (fun e : E => x e ≠ 0 ∧ (src e = v ∨ tgt e = v))) =
      A ∪ B := by
    ext e
    simp only [A, B, incoming, outgoing, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    tauto
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hunion, Finset.card_union_of_disjoint hd]
  exact ⟨(A.card + B.card) / 2, by omega⟩

end SquareFlow

namespace SquareFlow

theorem liftModTwo {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (removed : E) (x y : E → ZMod 2)
    (loopless : ∀ e, src e ≠ tgt e)
    (unique : Function.Injective (fun e => s(src e, tgt e)))
    (degree : ∀ v, Nat.card {e : E // src e = v ∨ tgt e = v} ≤ 3)
    (hx : ModTwoConservative src tgt x) (hy : ModTwoConservative src tgt y)
    (support : ∀ e, (x e = 0 ∧ y e = 0) ↔ e = removed) :
    ∃ f : E → ℤ, f removed = 0 ∧
      (∀ e, e ≠ removed → 0 < |f e| ∧ |f e| < 4) ∧ IsConservative src tgt f :=
  liftEvenSupports src tgt removed (fun e => x e ≠ 0) (fun e => y e ≠ 0)
    loopless unique degree (hx.evenSupport loopless) (hy.evenSupport loopless)
    (by simpa only [not_not] using support)

end SquareFlow
namespace SquareFlow

variable {V E : Type*} [Fintype E] [DecidableEq V]

def incident (src tgt : E → V) (v : V) : Finset E :=
  Finset.univ.filter (fun e => src e = v ∨ tgt e = v)

def outward (src : E → V) (v : V) (f : E → ℤ) (e : E) : ℤ :=
  if src e = v then f e else -f e

private theorem incidentUnion [DecidableEq E] (src tgt : E → V) (v : V) :
    incident src tgt v =
      (Finset.univ.filter fun e => src e = v) ∪ (Finset.univ.filter fun e => tgt e = v) := by
  ext e
  simp [incident]

private theorem endpointDisjoint [DecidableEq E] (src tgt : E → V) (v : V)
    (loopless : ∀ e, src e ≠ tgt e) :
    Disjoint (Finset.univ.filter fun e => src e = v) (Finset.univ.filter fun e => tgt e = v) := by
  refine Finset.disjoint_left.mpr fun e hs ht => loopless e ?_
  exact (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm

theorem cubicIncident [DecidableEq E] (src tgt : E → V) (v : V)
    (loopless : ∀ e, src e ≠ tgt e)
    (degree : (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) :
    (incident src tgt v).card = 3 := by
  rwa [incidentUnion, Finset.card_union_of_disjoint (endpointDisjoint src tgt v loopless)]

theorem signedIncidentSum [DecidableEq E] {src tgt : E → V} {f : E → ℤ}
    (loopless : ∀ e, src e ≠ tgt e) (hf : IsConservative src tgt f) (v : V) :
    ∑ e ∈ incident src tgt v, outward src v f e = 0 := by
  rw [incidentUnion, Finset.sum_union (endpointDisjoint src tgt v loopless)]
  have hs : (∑ e ∈ Finset.univ.filter (fun e => src e = v), outward src v f e) =
      ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e := by
    apply Finset.sum_congr rfl
    intro e he
    simp [outward,(Finset.mem_filter.mp he).2]
  have ht : (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), outward src v f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), -f e := by
    apply Finset.sum_congr rfl
    intro e he
    have hne : src e ≠ v := by
      have hh := (Finset.mem_filter.mp he).2
      simpa only [hh] using loopless e
    simp [outward,hne]
  rw [hs,ht,Finset.sum_neg_distrib,hf v,add_neg_cancel]

end SquareFlow
