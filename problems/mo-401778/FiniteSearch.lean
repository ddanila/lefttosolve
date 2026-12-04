import Mathlib

namespace CoxeterQuiver

/-- Test reachability by intersecting the successor-closed subsets containing the start. -/
def reachableByClosedSets {α : Type} [BEq α] (vertices : List α)
    (edge : α → α → Bool) (start target : α) : Bool :=
  vertices.sublists'.all fun chosen =>
    !(chosen.contains start &&
      vertices.all (fun u => vertices.all (fun v =>
        !(chosen.contains u && edge u v) || chosen.contains v))) ||
      chosen.contains target

theorem reachableByClosedSets_iff {α : Type} [DecidableEq α] (vertices : List α)
    (hvertices : ∀ a : α, a ∈ vertices) (edge : α → α → Bool) (start target : α) :
    reachableByClosedSets vertices edge start target = true ↔
      Relation.ReflTransGen (fun u v => edge u v = true) start target := by
  classical
  have hspec : reachableByClosedSets vertices edge start target = true ↔
      ∀ chosen ∈ vertices.sublists', start ∈ chosen →
        (∀ u v, u ∈ chosen → edge u v = true → v ∈ chosen) → target ∈ chosen := by
    simp [reachableByClosedSets, List.all_eq_true, hvertices, imp_iff_or_not]
    grind
  rw [hspec]
  constructor
  · intro h
    let chosen := vertices.filter fun v => decide (Relation.ReflTransGen
      (fun u v => edge u v = true) start v)
    have hmem (v : α) : v ∈ chosen ↔
        Relation.ReflTransGen (fun u v => edge u v = true) start v := by
      simp [chosen, hvertices]
    apply (hmem target).mp
    apply h chosen (List.mem_sublists'.mpr List.filter_sublist)
      ((hmem start).mpr Relation.ReflTransGen.refl)
    intro u v hu huv
    exact (hmem v).mpr (((hmem u).mp hu).tail huv)
  · intro path chosen _ hs hclosed
    clear hspec
    induction path with
    | refl => exact hs
    | tail _ hstep ih => exact hclosed _ _ ih hstep

theorem primrec_sublists {α : Type} [Primcodable α] :
    Primrec (List.sublists' : List α → List (List α)) := by
  apply Primrec.of_eq (f := fun l : List α =>
    l.foldr (fun a tails => tails ++ tails.map (List.cons a)) [[]])
  · refine Primrec.list_foldr (h := fun _ (s : α × List (List α)) =>
      s.2 ++ s.2.map (List.cons s.1)) Primrec.id (Primrec.const [[]]) ?_
    unfold Primrec₂
    apply Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    apply Primrec.list_map (Primrec.snd.comp Primrec.snd)
    unfold Primrec₂
    exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd
  · intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [List.sublists'_cons, ih]

private theorem primrec_all {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).all (f a)) := by
  apply Primrec.of_eq (f := fun a => (l a).foldr (fun b acc => f a b && acc) true)
  · refine Primrec.list_foldr (h := fun a (s : β × Bool) => f a s.1 && s.2)
      hl (Primrec.const true) ?_
    exact (Primrec.dom_bool₂ Bool.and).comp
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  · intro a
    induction l a with
    | nil => rfl
    | cons b tail ih => simp [List.all_cons, ih]

private theorem primrec_contains {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (List.contains : List α → α → Bool) := by
  have hp := (Primrec.eq (α := α)).exists_mem_list
  exact hp.decide.of_eq fun l a => by
    apply Bool.eq_iff_iff.mpr
    simp

theorem primrec_reachableByClosedSets {α γ : Type} [Primcodable α] [Primcodable γ]
    [DecidableEq α] {vertices : γ → List α} {edge : γ → α → α → Bool}
    {start target : γ → α} (hv : Primrec vertices)
    (he : Primrec (fun p : (γ × α) × α => edge p.1.1 p.1.2 p.2))
    (hs : Primrec start) (ht : Primrec target) :
    Primrec (fun g => reachableByClosedSets (vertices g) (edge g) (start g) (target g)) := by
  unfold reachableByClosedSets
  apply primrec_all (primrec_sublists.comp hv)
  unfold Primrec₂
  apply (Primrec.dom_bool₂ Bool.or).comp
  · apply (Primrec.dom_bool Bool.not).comp
    apply (Primrec.dom_bool₂ Bool.and).comp
    · exact primrec_contains.comp Primrec.snd (hs.comp Primrec.fst)
    · apply primrec_all (hv.comp Primrec.fst)
      unfold Primrec₂
      apply primrec_all (hv.comp (Primrec.fst.comp Primrec.fst))
      unfold Primrec₂
      apply (Primrec.dom_bool₂ Bool.or).comp
      · apply (Primrec.dom_bool Bool.not).comp
        apply (Primrec.dom_bool₂ Bool.and).comp
        · exact primrec_contains.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)
        · exact he.comp ((Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
      · exact primrec_contains.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  · exact primrec_contains.comp Primrec.snd (ht.comp Primrec.fst)

end CoxeterQuiver
