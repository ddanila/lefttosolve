import OMAReductions.R_oeis_a352943_R1
import Mathlib

open OMA.S_oeis_a352943

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

-- The sorted list has two positive entries. A multiple of their sum
-- above the maximum of the old list is always available.
private theorem positive_next (l : List ℕ) (hl : 2 ≤ l.length)
    (pos : ∀ x ∈ l, 0 < x) :
    0 < OMA.S_oeis_a352943.next l := by
  let s := l.insertionSort (· ≥ ·)
  have len : 2 ≤ s.length := by simpa [s] using hl
  have good (i : ℕ) (hi : i < s.length) : 0 < s.getD i 0 := by
    rw [List.getD_eq_getElem s 0 hi]
    apply pos
    exact (List.perm_insertionSort (· ≥ ·) l).mem_iff.mp (List.getElem_mem hi)
  have h : 1 < top2 l := by
    change 1 < s.getD 0 0 + s.getD 1 0
    have := good 0 (by omega)
    have := good 1 (by omega)
    omega
  let M := l.toFinset.sup id
  let z := top2 l * (M + 1)
  have hz : M < z := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by omega))
  have nz : z ∉ l := by
    intro hm
    exact hz.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  have gcd : Nat.gcd z (top2 l) = top2 l :=
    Nat.gcd_eq_right (dvd_mul_right _ _)
  have spec := Nat.sInf_mem (show {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (top2 l)}.Nonempty from
    ⟨z, by omega, nz, by rwa [gcd]⟩)
  exact spec.1

private theorem positive_terms (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    rw [terms]
    exact List.forall_mem_cons.mpr
      ⟨positive_next (terms k) (by rw [length_terms]; omega) ih, ih⟩

theorem OMA.solution : OMA.R_oeis_a352943_R1.H1 := by
  intro n hn
  change 1 ≤ n at hn
  change 0 < a n
  have h : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, length_terms]
    omega
  rw [a, if_neg (by omega), List.getD_eq_getElem _ _ h]
  exact positive_terms n _ (List.mem_reverse.mp (List.getElem_mem h))
