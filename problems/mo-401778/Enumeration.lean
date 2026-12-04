import OMAStatements.S_mo_401778

namespace CoxeterQuiver

/-- All length-`k` lists over a given finite alphabet. -/
def listsOver {α : Type} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => alphabet.flatMap fun a => (listsOver alphabet k).map (List.cons a)

theorem mem_listsOver {α : Type} (alphabet : List α) (k : ℕ) (xs : List α) :
    xs ∈ listsOver alphabet k ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [listsOver]
  | succ k ih =>
      cases xs with
      | nil => simp [listsOver]
      | cons x xs =>
          simp [listsOver, ih, and_assoc, and_left_comm, and_comm]

theorem primrec_listsOver {α : Type} [Primcodable α] :
    Primrec₂ (listsOver : List α → ℕ → List (List α)) := by
  apply Primrec.of_eq (f := fun a : List α × ℕ =>
    a.2.rec (motive := fun _ => List (List α)) [[]]
      (fun _ words => a.1.flatMap fun x => words.map (List.cons x)))
  · refine Primrec.nat_rec' (h := fun (a : List α × ℕ) (s : ℕ × List (List α)) =>
      a.1.flatMap fun x => s.2.map (List.cons x)) Primrec.snd (Primrec.const [[]]) ?_
    unfold Primrec₂
    apply Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
    unfold Primrec₂
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  · intro a
    induction a.2 with
    | zero => rfl
    | succ k ih =>
        change a.1.flatMap (fun x => (_ : List (List α)).map (List.cons x)) = listsOver a.1 (k + 1)
        rw [ih]
        rfl

def boundedLists (b k : ℕ) : List (List ℕ) := listsOver (List.range b) k

theorem mem_boundedLists (b k : ℕ) (xs : List ℕ) :
    xs ∈ boundedLists b k ↔ xs.length = k ∧ ∀ x ∈ xs, x < b := by
  simp [boundedLists, mem_listsOver]

theorem primrec_boundedLists : Primrec₂ boundedLists :=
  primrec_listsOver.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd

/-- All square matrices of dimension `n` with entries less than `b`, as row lists. -/
def boundedRows (n b : ℕ) : List (List (List ℕ)) :=
  listsOver (boundedLists b n) n

theorem primrec_boundedRows : Primrec₂ boundedRows :=
  primrec_listsOver.comp (primrec_boundedLists.comp Primrec.snd Primrec.fst) Primrec.fst

theorem mem_boundedRows (n b : ℕ) (rows : List (List ℕ)) :
    rows ∈ boundedRows n b ↔
      rows.length = n ∧ ∀ row ∈ rows, row.length = n ∧ ∀ x ∈ row, x < b := by
  simp [boundedRows, mem_listsOver, mem_boundedLists]

open OMA.S_mo_401778

theorem entries_mem_boundedLists {n b : ℕ} (A : Mat n ℕ) (hA : ∀ i j, A i j < b) :
    entries A ∈ boundedLists b (n * n) := by
  rw [mem_boundedLists]
  constructor
  · simp [entries, List.length_flatten, List.sum_ofFn]
  · intro x hx
    simp only [entries, List.mem_flatten, List.mem_ofFn, exists_exists_eq_and] at hx
    obtain ⟨i, j, rfl⟩ := hx
    exact hA i j

theorem matrixRows_mem_boundedRows {n b : ℕ} (A : Mat n ℕ) (hA : ∀ i j, A i j < b) :
    (List.ofFn fun i => List.ofFn (A i)) ∈ boundedRows n b := by
  rw [mem_boundedRows]
  refine ⟨by simp, ?_⟩
  intro row hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  refine ⟨by simp, ?_⟩
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact hA i j

def rowsMatrix (n : ℕ) (rows : List (List ℕ)) : Mat n ℕ :=
  fun i j => (rows.getD i.val []).getD j.val 0

theorem rowsMatrix_entries_lt {n b : ℕ} {rows : List (List ℕ)} (h : rows ∈ boundedRows n b)
    (i j : Fin n) : rowsMatrix n rows i j < b := by
  obtain ⟨hrows, hall⟩ := (mem_boundedRows n b rows).mp h
  have hi : i.val < rows.length := hrows.symm ▸ i.isLt
  have hrow := hall rows[i.val] (List.getElem_mem hi)
  have hj : j.val < rows[i.val].length := hrow.1.symm ▸ j.isLt
  rw [rowsMatrix, List.getD_eq_getElem rows [] hi, List.getD_eq_getElem rows[i.val] 0 hj]
  exact hrow.2 _ (List.getElem_mem hj)

theorem rowsMatrix_roundTrip {n b : ℕ} {rows : List (List ℕ)} (h : rows ∈ boundedRows n b) :
    (List.ofFn fun i => List.ofFn (rowsMatrix n rows i)) = rows := by
  obtain ⟨hrows, hall⟩ := (mem_boundedRows n b rows).mp h
  apply List.ext_getElem (by simp [hrows])
  intro i hi hir
  simp only [List.getElem_ofFn]
  have hrow := hall rows[i] (List.getElem_mem hir)
  apply List.ext_getElem (by simp [hrow.1])
  intro j hj hjr
  simp only [List.getElem_ofFn, rowsMatrix, List.getD_eq_getElem rows [] hir, List.getD_eq_getElem rows[i] 0 hjr]

theorem permutation_mem_boundedLists {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (σ i).val) ∈ boundedLists n n := by
  simp [mem_boundedLists, List.mem_ofFn]

end CoxeterQuiver
