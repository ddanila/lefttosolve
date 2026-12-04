import OMAStatements.S_mo_401778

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

namespace CoxeterQuiver

open OMA.S_mo_401778

def matrixRows {n : ℕ} (A : Mat n ℕ) : List (List ℕ) :=
  List.ofFn fun i => List.ofFn (A i)

def readEntry (rows : List (List ℕ)) (i j : ℕ) : ℕ :=
  (rows.getD i []).getD j 0

@[simp] theorem readEntry_matrixRows {n : ℕ} (A : Mat n ℕ) (i j : Fin n) :
    readEntry (matrixRows A) i.val j.val = A i j := by
  simp [readEntry, matrixRows, List.getD, i.isLt, j.isLt]

def reflectsAt (n : ℕ) (U V : List (List ℕ)) (v : ℕ) : Bool :=
  let vertices := List.range n
  (vertices.all (fun w => readEntry U v w == 0) ||
    vertices.all (fun w => readEntry U w v == 0)) &&
    vertices.all (fun i => vertices.all (fun j =>
      readEntry V i j == bif i == v || j == v then readEntry U j i else readEntry U i j))

theorem reflectsAt_iff {n : ℕ} (U V : Mat n ℕ) (v : Fin n) :
    reflectsAt n (matrixRows U) (matrixRows V) v.val = true ↔
      ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
        ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j := by
  have hall (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  simp only [reflectsAt, Bool.and_eq_true, Bool.or_eq_true, hall, readEntry_matrixRows, beq_iff_eq, Bool.cond_eq_ite]
  simp only [Fin.val_inj]

theorem primrec_readEntry :
    Primrec (fun p : (List (List ℕ) × ℕ) × ℕ => readEntry p.1.1 p.1.2 p.2) :=
  (Primrec.list_getD 0).comp
    ((Primrec.list_getD []).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd

private theorem primrec_read {α : Type} [Primcodable α]
    {rows : α → List (List ℕ)} {i j : α → ℕ}
    (hr : Primrec rows) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => readEntry (rows a) (i a) (j a)) :=
  primrec_readEntry.comp ((hr.pair hi).pair hj)

theorem primrec_reflectsAt :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) × ℕ =>
      reflectsAt p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ) × ℕ
  let vertices : Primrec (fun p : Params => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  let source : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let target : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let pivot : Primrec (fun p : Params => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  unfold reflectsAt
  apply (Primrec.dom_bool₂ Bool.and).comp
  · apply (Primrec.dom_bool₂ Bool.or).comp
    · apply primrec_all vertices
      unfold Primrec₂
      exact Primrec.beq.comp
        (primrec_read (source.comp Primrec.fst) (pivot.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0)
    · apply primrec_all vertices
      unfold Primrec₂
      exact Primrec.beq.comp
        (primrec_read (source.comp Primrec.fst) Primrec.snd (pivot.comp Primrec.fst))
        (Primrec.const 0)
  · apply primrec_all vertices
    unfold Primrec₂
    apply primrec_all (vertices.comp Primrec.fst)
    unfold Primrec₂
    let params : Primrec (fun p : (Params × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    let row : Primrec (fun p : (Params × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    apply Primrec.beq.comp (primrec_read (target.comp params) row Primrec.snd)
    apply Primrec.cond
    · exact (Primrec.dom_bool₂ Bool.or).comp
        (Primrec.beq.comp row (pivot.comp params))
        (Primrec.beq.comp Primrec.snd (pivot.comp params))
    · exact primrec_read (source.comp params) Primrec.snd row
    · exact primrec_read (source.comp params) row Primrec.snd

end CoxeterQuiver

namespace CoxeterQuiver

open OMA.S_mo_401778

def permutedBy (n : ℕ) (U V : List (List ℕ)) (p : List ℕ) : Bool :=
  let vertices := List.range n
  let image := fun i => p.getD i 0
  vertices.all (fun i => image i < n) &&
  vertices.all (fun i => vertices.all (fun j => !(image i == image j) || i == j)) &&
  vertices.all (fun i => vertices.all (fun j =>
    readEntry V i j == readEntry U (image i) (image j)))

def permutes (n : ℕ) (U V candidates : List (List ℕ)) : Bool :=
  candidates.any (permutedBy n U V)

theorem permutes_iff {n : ℕ} (U V : Mat n ℕ) (candidates : List (List ℕ))
    (hcomplete : ∀ σ : Equiv.Perm (Fin n), (List.ofFn fun i => (σ i).val) ∈ candidates) :
    permutes n (matrixRows U) (matrixRows V) candidates = true ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j) := by
  classical
  have hall (p : ℕ → Bool) : (List.range n).all p = true ↔ ∀ i : Fin n, p i.val = true := by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  have hs (p : List ℕ) : permutedBy n (matrixRows U) (matrixRows V) p = true ↔
      (∀ i : Fin n, p.getD i.val 0 < n) ∧
      (∀ i j : Fin n, p.getD i.val 0 = p.getD j.val 0 → i = j) ∧
      (∀ i j : Fin n, V i j = readEntry (matrixRows U) (p.getD i.val 0) (p.getD j.val 0)) := by
    simp [permutedBy, hall, Fin.val_inj, imp_iff_or_not, and_assoc, or_comm]
  rw [permutes, List.any_eq_true]
  constructor
  · rintro ⟨p, _, hp⟩
    obtain ⟨hbound, hinj, hentry⟩ := (hs p).mp hp
    let f : Fin n → Fin n := fun i => ⟨p.getD i.val 0, hbound i⟩
    have hf : Function.Injective f := fun i j h => hinj i j (congrArg Fin.val h)
    let σ := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
    refine ⟨σ, fun i j => (hentry i j).trans ?_⟩
    exact readEntry_matrixRows U (f i) (f j)
  · rintro ⟨σ, hσ⟩
    let p : List ℕ := List.ofFn fun i => (σ i).val
    have hp (i : Fin n) : p.getD i.val 0 = (σ i).val := by
      simp [p, List.getD, i.isLt]
    refine ⟨p, hcomplete σ, (hs p).mpr ⟨fun i => hp i ▸ (σ i).isLt, ?_, ?_⟩⟩
    · intro i j hij
      exact σ.injective (Fin.ext ((hp i).symm.trans (hij.trans (hp j))))
    · intro i j
      rw [hp i, hp j, readEntry_matrixRows, hσ]

def quiverMove (n : ℕ) (U V candidates : List (List ℕ)) : Bool :=
  permutes n U V candidates || (List.range n).any (reflectsAt n U V)

theorem quiverMove_iff {n : ℕ} (U V : Mat n ℕ) (candidates : List (List ℕ))
    (hcomplete : ∀ σ : Equiv.Perm (Fin n), (List.ofFn fun i => (σ i).val) ∈ candidates) :
    quiverMove n (matrixRows U) (matrixRows V) candidates = true ↔
      (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
      (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
        ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j) := by
  rw [quiverMove, Bool.or_eq_true, permutes_iff U V candidates hcomplete]
  apply or_congr_right
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, h⟩
    let i : Fin n := ⟨v, List.mem_range.mp hv⟩
    exact ⟨i, (reflectsAt_iff U V i).mp h⟩
  · rintro ⟨i, h⟩
    exact ⟨i.val, List.mem_range.mpr i.isLt, (reflectsAt_iff U V i).mpr h⟩

end CoxeterQuiver

namespace CoxeterQuiver

private theorem primrec_any {α β : Type} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).any (f a)) := by
  have hnot : Primrec₂ (fun a b => !(f a b)) :=
    (Primrec.dom_bool Bool.not).comp hf
  refine ((Primrec.dom_bool Bool.not).comp (primrec_all hl hnot)).of_eq ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b tail ih => simp [List.all_cons, List.any_cons, ← ih]

theorem primrec_permutedBy :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) × List ℕ =>
      permutedBy p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ) × List ℕ
  let vertices : Primrec (fun p : Params => List.range p.1) :=
    Primrec.list_range.comp Primrec.fst
  let source : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let target : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let permutation : Primrec (fun p : Params => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  let params : Primrec (fun p : (Params × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  let row : Primrec (fun p : (Params × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  let imageRow := (Primrec.list_getD 0).comp (permutation.comp params) row
  let imageCol := (Primrec.list_getD 0).comp (permutation.comp params) Primrec.snd
  unfold permutedBy
  apply (Primrec.dom_bool₂ Bool.and).comp
  · apply (Primrec.dom_bool₂ Bool.and).comp
    · apply primrec_all vertices
      unfold Primrec₂
      exact Primrec.nat_lt.decide.comp
        ((Primrec.list_getD 0).comp (permutation.comp Primrec.fst) Primrec.snd)
        (Primrec.fst.comp Primrec.fst)
    · apply primrec_all vertices
      unfold Primrec₂
      apply primrec_all (vertices.comp Primrec.fst)
      unfold Primrec₂
      exact (Primrec.dom_bool₂ Bool.or).comp
        ((Primrec.dom_bool Bool.not).comp (Primrec.beq.comp imageRow imageCol))
        (Primrec.beq.comp row Primrec.snd)
  · apply primrec_all vertices
    unfold Primrec₂
    apply primrec_all (vertices.comp Primrec.fst)
    unfold Primrec₂
    exact Primrec.beq.comp (primrec_read (target.comp params) row Primrec.snd)
      (primrec_read (source.comp params) imageRow imageCol)

theorem primrec_quiverMove :
    Primrec (fun p : ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ) =>
      quiverMove p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Params := ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)
  let dimension : Primrec (fun p : Params => p.1) := Primrec.fst
  let source : Primrec (fun p : Params => p.2.1) := Primrec.fst.comp Primrec.snd
  let target : Primrec (fun p : Params => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have rearrange {β : Type} [Primcodable β] : Primrec (fun p : Params × β => (p.1.1, p.1.2.1, p.1.2.2.1, p.2)) :=
    (dimension.comp Primrec.fst).pair
      ((source.comp Primrec.fst).pair ((target.comp Primrec.fst).pair Primrec.snd))
  unfold quiverMove permutes
  apply (Primrec.dom_bool₂ Bool.or).comp
  · apply primrec_any (f := fun (p : Params) l => permutedBy p.1 p.2.1 p.2.2.1 l)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    unfold Primrec₂
    exact primrec_permutedBy.comp rearrange
  · apply primrec_any (Primrec.list_range.comp dimension)
    unfold Primrec₂
    exact primrec_reflectsAt.comp rearrange

end CoxeterQuiver
