import OMAStatements.S_mo_401778

namespace CoxeterQuiver

open OMA.S_mo_401778

def Move {n : ℕ} (U V : Mat n ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
    (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
      ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j)

def Bounded {n : ℕ} (b : ℕ) (A : Mat n ℕ) : Prop :=
  ∀ i j, A i j ≤ b

theorem Move.bounded {n b : ℕ} {U V : Mat n ℕ} (h : Move U V)
    (hU : Bounded b U) : Bounded b V := by
  intro i j
  rcases h with ⟨σ, hσ⟩ | ⟨v, _, hv⟩
  · rw [hσ]
    exact hU _ _
  · rw [hv]
    split <;> apply hU

theorem Move.symm {n : ℕ} {U V : Mat n ℕ} (h : Move U V) : Move V U := by
  rcases h with ⟨σ, hσ⟩ | ⟨v, hzero, hv⟩
  · left
    exact ⟨σ.symm, fun i j => by simp [hσ]⟩
  · right
    refine ⟨v, ?_, ?_⟩
    · rcases hzero with hrow | hcol
      · right
        intro w
        simpa [hv] using hrow w
      · left
        intro w
        simpa [hv] using hcol w
    · intro i j
      by_cases h : i = v ∨ j = v
      · have h' : j = v ∨ i = v := h.symm
        simp [h, hv j i, h']
      · simp [h, hv i j]

def BoundedMatrix (n b : ℕ) := {A : Mat n ℕ // Bounded b A}

/-- Each vertex of the search graph has finitely many choices for each entry. -/
def boundedMatrixEquiv (n b : ℕ) :
    BoundedMatrix n b ≃ (Fin n → Fin n → Fin (b + 1)) where
  toFun A i j := ⟨A.val i j, Nat.lt_succ_of_le (A.property i j)⟩
  invFun A := ⟨fun i j => (A i j).val, fun i j => Nat.le_of_lt_succ (A i j).isLt⟩
  left_inv A := Subtype.ext rfl
  right_inv A := by
    funext i j
    exact Fin.ext rfl

def boundedMove {n b : ℕ} (U V : BoundedMatrix n b) : Prop := Move U.val V.val

theorem sameClass_iff_bounded {n b : ℕ} (A B : BoundedMatrix n b) :
    sameClass A.val B.val ↔ Relation.ReflTransGen boundedMove A B := by
  constructor
  · intro h
    change Relation.ReflTransGen Move A.val B.val at h
    suffices liftPath : ∀ {V : Mat n ℕ}, Relation.ReflTransGen Move A.val V →
        ∃ V' : BoundedMatrix n b, V'.val = V ∧ Relation.ReflTransGen boundedMove A V' by
      obtain ⟨V', heq, h'⟩ := liftPath h
      have he : V' = B := Subtype.ext heq
      exact he ▸ h'
    intro V hV
    induction hV with
    | refl => exact ⟨A, rfl, .refl⟩
    | tail _ hstep ih =>
        obtain ⟨U', rfl, hU'⟩ := ih
        exact ⟨⟨_, hstep.bounded U'.property⟩, rfl, hU'.tail hstep⟩
  · exact Relation.ReflTransGen.lift Subtype.val (fun _ _ h => h) A B

end CoxeterQuiver
