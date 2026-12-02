import StreamReset
import DecimalPumping

namespace TermTail

open StreamReset

/-- Cut a decimal stream at nonzero digits, with successive gaps
strictly increasing and all larger than the previously used lengths. -/
theorem split (digits : ℕ → ℕ) (decimal : ∀ i, digits i < 10)
    (start minimum : ℕ) (nonzero : digits start ≠ 0)
    (frequent : ∀ bound, ∃ i ≥ bound, digits i ≠ 0) :
    ∃ (boundary terms : ℕ → ℕ),
      boundary 0 = start ∧ StrictMono boundary ∧ Function.Injective terms ∧
      (∀ i, 0 < terms i ∧ minimum < (Nat.digits 10 (terms i)).length) ∧
      (∀ i, (Nat.digits 10 (terms i)).reverse =
        (segment digits decimal (boundary i) (boundary (i + 1) - boundary i)).map Fin.val) := by
  let next (n : ℕ) := Nat.find (frequent n)
  have nextSpec (n : ℕ) : n ≤ next n ∧ digits (next n) ≠ 0 := Nat.find_spec (frequent n)
  let cuts : ℕ → ℕ × ℕ := fun i =>
    Nat.rec (start, minimum) (fun _ prior =>
      let endAt := next (prior.1 + prior.2 + 1)
      (endAt, endAt - prior.1)) i
  let boundary (i : ℕ) := (cuts i).1
  let gap (i : ℕ) := (cuts i).2
  have advance (i : ℕ) : boundary i + gap i + 1 ≤ boundary (i + 1) :=
    (nextSpec _).1
  have begins (i : ℕ) : digits (boundary i) ≠ 0 := by
    cases i with
    | zero => exact nonzero
    | succ i => exact (nextSpec _).2
  have gaps (i : ℕ) : gap (i + 1) = boundary (i + 1) - boundary i := rfl
  have strictGaps : StrictMono gap := strictMono_nat_of_lt_succ fun i => by
    have grows := advance i
    rw [gaps]
    omega
  have strictBoundary : StrictMono boundary := strictMono_nat_of_lt_succ fun i => by
    have bound := advance i
    omega
  let word (i : ℕ) := (segment digits decimal (boundary i) (gap (i + 1))).map Fin.val
  let terms (i : ℕ) := DecimalPumping.encode (word i)
  have lengths (i : ℕ) : (word i).length = gap (i + 1) := by
    simp [word, segment_length]
  have bounded (i x : ℕ) (member : x ∈ word i) : x < 10 := by
    obtain ⟨digit, _, same⟩ := List.mem_map.mp member
    exact same ▸ digit.isLt
  have repr (i : ℕ) : (Nat.digits 10 (terms i)).reverse = word i := by
    have positive : 0 < gap (i + 1) := (strictGaps (Nat.lt_succ_self i)).pos
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    have expand : word i = digits (boundary i) ::
        (segment digits decimal (boundary i + 1) k).map Fin.val := by
      unfold word
      rw [hk]
      rfl
    unfold terms
    rw [expand]
    exact DecimalPumping.decimal_encode _ _ (begins i) (fun x hx => bounded i x (expand.symm ▸ hx))
  have digitLength (i : ℕ) : (Nat.digits 10 (terms i)).length = gap (i + 1) := by
    simpa [lengths i] using congrArg List.length (repr i)
  refine ⟨boundary, terms, rfl, strictBoundary, ?_, ?_, ?_⟩
  · intro i j same
    have equal : gap (i + 1) = gap (j + 1) := by rw [← digitLength i, ← digitLength j, same]
    exact Nat.succ.inj (strictGaps.injective equal)
  · intro i
    have long : minimum < gap (i + 1) := strictGaps (Nat.zero_lt_succ i)
    refine ⟨Nat.pos_of_ne_zero ?_, by rwa [digitLength]⟩
    intro zero
    have positive : 0 < (Nat.digits 10 (terms i)).length := by rw [digitLength]; omega
    simp [zero] at positive
  · intro i
    exact (repr i).trans (by simp only [word, gaps])

end TermTail
