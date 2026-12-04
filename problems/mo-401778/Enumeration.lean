import OMAStatements.S_mo_401778

namespace CoxeterQuiver

/-- All length-`k` lists over the alphabet `0, ..., b-1`. -/
def boundedLists (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range b).flatMap fun a => (boundedLists b k).map (List.cons a)

theorem mem_boundedLists (b k : ℕ) (xs : List ℕ) :
    xs ∈ boundedLists b k ↔ xs.length = k ∧ ∀ x ∈ xs, x < b := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [boundedLists]
  | succ k ih =>
      cases xs with
      | nil => simp [boundedLists]
      | cons x xs =>
          simp [boundedLists, ih, and_assoc, and_left_comm, and_comm]

theorem primrec_boundedLists : Primrec₂ boundedLists := by
  apply Primrec.of_eq (f := fun a : ℕ × ℕ =>
    a.2.rec (motive := fun _ => List (List ℕ)) [[]]
      (fun _ words => (List.range a.1).flatMap fun x => words.map (List.cons x)))
  · refine Primrec.nat_rec' (h := fun a (s : ℕ × List (List ℕ)) =>
      (List.range a.1).flatMap fun x => s.2.map (List.cons x)) Primrec.snd (Primrec.const [[]]) ?_
    unfold Primrec₂
    apply Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    unfold Primrec₂
    apply Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  · intro a
    induction a.2 with
    | zero => rfl
    | succ k ih =>
        change (List.range a.1).flatMap (fun x => (_ : List (List ℕ)).map (List.cons x)) = boundedLists a.1 (k + 1)
        rw [ih]
        rfl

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

end CoxeterQuiver
