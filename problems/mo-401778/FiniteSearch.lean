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

end CoxeterQuiver
