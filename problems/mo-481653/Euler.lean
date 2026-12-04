import Mathlib

namespace MO481653

open SimpleGraph Set
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem trail_length_le {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    p.length ≤ G.edgeFinset.card := by
  have he : hp.edgesFinset ⊆ G.edgeFinset := by
    intro e he
    change e ∈ p.edges at he
    exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  rw [← p.length_edges]
  exact Finset.card_le_card he

private theorem exists_longest_trail (G : SimpleGraph V) (x : V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧
      ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length := by
  let P (n : ℕ) := ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n
  have h0 : P 0 := ⟨x, x, .nil, by simp, rfl⟩
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.findGreatest_spec
    (n := G.edgeFinset.card) (Nat.zero_le _) h0
  refine ⟨u, v, p, hp, ?_⟩
  intro a b q hq
  rw [hlen]
  exact Nat.le_findGreatest (trail_length_le hq) (show P q.length from ⟨a, b, q, hq, rfl⟩)

omit [Fintype V] in
private theorem longest_trail_start_incident {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) (hm : ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length)
    {w : V} (h : G.Adj u w) : s(u, w) ∈ p.edges := by
  by_contra hn
  have htrail : (Walk.cons h.symm p).IsTrail := by
    rw [Walk.isTrail_cons]
    refine ⟨hp, ?_⟩
    rwa [Sym2.eq_swap]
  have hle := hm w v (.cons h.symm p) htrail
  simp at hle

private theorem longest_trail_closed {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail) (he : Even (G.degree u))
    (hm : ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length) : u = v := by
  have hfin : hp.edgesFinset.filter (u ∈ ·) = G.incidenceFinset u := by
    ext e
    rw [Finset.mem_filter, G.mem_incidenceFinset]
    change e ∈ p.edges ∧ u ∈ e ↔ e ∈ G.edgeSet ∧ u ∈ e
    constructor
    · exact fun ⟨ha, hb⟩ => ⟨p.edges_subset_edgeSet ha, hb⟩
    · rintro ⟨he, hu⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu
      exact ⟨longest_trail_start_incident hp hm (G.mem_edgeSet.mp he), hu⟩
  have hc : p.edges.countP (fun e => u ∈ e) = G.degree u := by
    rw [← G.card_incidenceFinset_eq_degree, ← hfin]
    change _ = (Multiset.filter (fun e => u ∈ e) (↑p.edges : Multiset (Sym2 V))).card
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  have h := (hp.even_countP_edges_iff u).mp (hc ▸ he)
  by_contra huv
  exact (h huv).1 rfl

theorem exists_eulerCircuit_of_even_degrees (G : SimpleGraph V) (x : V)
    (hconn : G.Preconnected) (he : ∀ v, Even (G.degree v)) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsEulerian := by
  obtain ⟨u, v, p, hp, hm⟩ := exists_longest_trail G x
  have huv := longest_trail_closed hp (he u) hm
  subst v
  have hcover {a b : V} (ha : a ∈ p.support) (hab : G.Adj a b) : s(a, b) ∈ p.edges := by
    let q := p.rotate a ha
    have hr : q.edges ~r p.edges := p.rotate_edges a ha
    have ht : q.IsTrail := by
      rw [Walk.isTrail_def]
      exact hr.perm.nodup_iff.mpr hp.edges_nodup
    have hlen : q.length = p.length := by
      simpa only [Walk.length_edges] using hr.perm.length_eq
    have hmax (c d : V) (w : G.Walk c d) (hw : w.IsTrail) : w.length ≤ q.length :=
      hlen.symm ▸ hm c d w hw
    exact hr.perm.mem_iff.mp (longest_trail_start_incident ht hmax hab)
  have hall (a : V) : a ∈ p.support := by
    have hreach := hconn u a
    rw [reachable_eq_reflTransGen] at hreach
    induction hreach with
    | refl => simp
    | tail _ hab ha =>
      have hm := hcover ha hab
      exact p.snd_mem_support_of_mem_edges hm
  refine ⟨u, p, hp.isEulerian_of_forall_mem ?_⟩
  intro e he
  induction e using Sym2.ind with
  | h a b => exact hcover (hall a) (G.mem_edgeSet.mp he)

private def alternateEdges {α : Type*} : List α → List α
  | [] => []
  | [e] => [e]
  | e :: _ :: es => e :: alternateEdges es

private theorem alternateEdges_sublist {α : Type*} (es : List α) : List.Sublist (alternateEdges es) es := by
  match es with
  | [] => exact .slnil
  | [_] => exact List.Sublist.refl _
  | e :: d :: es => exact ((alternateEdges_sublist es).cons d).cons_cons e

omit [Fintype V] in
private theorem count_alternate_edges {u v : V} (p : G.Walk u v) (h : Even p.length) (x : V) :
    2 * (alternateEdges p.edges).countP (fun e => x ∈ e) + (if x = v then 1 else 0) =
      p.edges.countP (fun e => x ∈ e) + (if x = u then 1 else 0) := by
  have aux (n : ℕ) : ∀ {a c : V} (q : G.Walk a c), q.length = n → Even n →
      2 * (alternateEdges q.edges).countP (fun e => x ∈ e) + (if x = c then 1 else 0) =
        q.edges.countP (fun e => x ∈ e) + (if x = a then 1 else 0) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a c q hn he
      cases q with
      | nil => simp [alternateEdges]
      | cons hab q =>
        rename_i b
        cases q with
        | nil => subst n; simp at he
        | cons hbd q =>
          rename_i d
          have hlt : q.length < n := by simp at hn; omega
          have hev : Even q.length := by simpa [← hn, Nat.even_add_one] using he
          have hq := ih q.length hlt q rfl hev
          simp only [Walk.edges_cons]
          rw [alternateEdges]
          simp only [List.countP_cons, decide_eq_true_eq, Sym2.mem_iff]
          have hstep : (if x = a ∨ x = b then 1 else 0 : ℕ) + (if x = d then 1 else 0) =
              (if x = b ∨ x = d then 1 else 0) + (if x = a then 1 else 0) := by
            have hne1 := hab.ne
            have hne2 := hbd.ne
            by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hd : x = d <;> simp_all
          omega
  exact aux p.length p rfl h

private theorem degree_eq_countP_of_edges (H : SimpleGraph V) (es : List (Sym2 V))
    (hn : es.Nodup) (he : ∀ e, e ∈ es ↔ e ∈ H.edgeSet) (x : V) :
    H.degree x = es.countP (fun e => x ∈ e) := by
  let s : Finset (Sym2 V) := ⟨es, hn⟩
  have hh : s.filter (x ∈ ·) = H.incidenceFinset x := by
    ext e
    rw [Finset.mem_filter, H.mem_incidenceFinset]
    change e ∈ es ∧ x ∈ e ↔ e ∈ H.edgeSet ∧ x ∈ e
    rw [he e]
  rw [← H.card_incidenceFinset_eq_degree, ← hh]
  change (Multiset.filter (fun e => x ∈ e) (es : Multiset (Sym2 V))).card = _
  rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]

theorem halfDegrees_of_even_eulerCircuit {v : V} {p : G.Walk v v}
    (hp : p.IsEulerian) (he : Even G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, 2 * H.degree x = G.degree x := by
  let es := alternateEdges p.edges
  have hsub := alternateEdges_sublist p.edges
  have hs : {e | e ∈ es} ⊆ G.edgeSet :=
    fun e he => p.edges_subset_edgeSet (hsub.subset he)
  let H := fromEdgeSet {e | e ∈ es}
  have hle : H ≤ G := by
    change fromEdgeSet {e | e ∈ es} ≤ G
    rw [SimpleGraph.fromEdgeSet_le]
    exact sdiff_subset.trans hs
  have heH : ∀ e, e ∈ es ↔ e ∈ H.edgeSet := by
    intro e
    change e ∈ es ↔ e ∈ (fromEdgeSet {e | e ∈ es}).edgeSet
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => ⟨h, G.edgeSet_subset_compl_diagSet (hs h)⟩, fun h => h.1⟩
  have hlen : p.length = G.edgeFinset.card := by
    rw [← hp.edgesFinset_eq, ← p.length_edges]
    rfl
  refine ⟨H, hle, fun x => ?_⟩
  rw [degree_eq_countP_of_edges H es (hsub.nodup hp.isTrail.edges_nodup) heH,
    degree_eq_countP_of_edges G p.edges hp.isTrail.edges_nodup (fun _ => hp.mem_edges_iff)]
  have hcount := count_alternate_edges p (hlen.symm ▸ he) x
  exact Nat.add_right_cancel hcount

private theorem degree_as_natCard {W : Type*} (J : SimpleGraph W) (x : W)
    [Fintype (J.neighborSet x)] : J.degree x = Nat.card (J.neighborSet x) := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem component_degree_eq (C : G.ConnectedComponent) (x : C) :
    C.toSimpleGraph.degree x = G.degree x := by
  have hc : G.neighborSet (x : V) ⊆ C.supp := fun _ h =>
    (C.mem_supp_congr_adj ((G.mem_neighborSet _ _).mp h)).mp x.property
  have he := degree_induce_of_neighborSet_subset (v := x) hc
  rw [degree_as_natCard C.toSimpleGraph x, degree_as_natCard G (x : V)]
  simp only [degree_as_natCard] at he
  change Nat.card ((G.induce (C : Set V)).neighborSet x) = Nat.card (G.neighborSet x)
  exact he

theorem halfDegrees_of_even_components (G : SimpleGraph V)
    (hd : ∀ x, Even (G.degree x))
    (he : ∀ C : G.ConnectedComponent, Even C.toSimpleGraph.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ x, 2 * H.degree x = G.degree x := by
  have hC (C : G.ConnectedComponent) :
      ∃ H : SimpleGraph C, H ≤ C.toSimpleGraph ∧ ∀ x, 2 * H.degree x = C.toSimpleGraph.degree x := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    obtain ⟨v, p, hp⟩ := exists_eulerCircuit_of_even_degrees C.toSimpleGraph ⟨x, hx⟩
      (C.connected_toSimpleGraph.preconnected) (fun y => by rw [component_degree_eq]; exact hd y)
    exact halfDegrees_of_even_eulerCircuit hp (he C)
  choose K hKle hKd using hC
  let H : SimpleGraph V := ⨆ C, (K C).spanningCoe
  have hHG : H ≤ G := iSup_le fun C =>
    (map_monotone _ (hKle C)).trans (G.spanningCoe_induce_le C.supp)
  have hind (C : G.ConnectedComponent) : H.induce C.supp = K C := by
    ext x y
    change H.Adj (x : V) (y : V) ↔ (K C).Adj x y
    change (⨆ D, (K D).spanningCoe).Adj (x : V) (y : V) ↔ (K C).Adj x y
    rw [iSup_adj]
    constructor
    · rintro ⟨D, hD⟩
      have hmem : (x : V) ∈ D.supp := by
        have hsupport : (x : V) ∈ (K D).spanningCoe.support := ⟨y, hD⟩
        rw [support_spanningCoe] at hsupport
        obtain ⟨z, _, hz⟩ := hsupport
        exact hz ▸ z.property
      have hDC : D = C :=
        ((D.mem_supp_iff x).mp hmem).symm.trans ((C.mem_supp_iff x).mp x.property)
      rw [hDC] at hD
      change ((K C).spanningCoe.induce C.supp).Adj x y at hD
      rwa [induce_spanningCoe] at hD
    · intro h
      refine ⟨C, ?_⟩
      change ((K C).spanningCoe.induce C.supp).Adj x y
      rwa [induce_spanningCoe]
  refine ⟨H, hHG, fun x => ?_⟩
  let C := G.connectedComponentMk x
  let z : C := ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
  have hz : (H.induce C.supp).degree z = H.degree x := by
    apply degree_induce_of_neighborSet_subset
    intro w hw
    exact (C.mem_supp_congr_adj (hHG ((H.mem_neighborSet _ _).mp hw))).mp z.property
  have hKz : (H.induce C.supp).degree z = (K C).degree z := by
    rw [degree_as_natCard, degree_as_natCard, hind]
  rw [← hz, hKz, hKd, component_degree_eq]

end MO481653
