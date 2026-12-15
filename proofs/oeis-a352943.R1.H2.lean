import OMAReductions.R_oeis_a352943_R1
import Mathlib

open OMA.S_oeis_a352943

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

-- The sorted list has two positive entries. A multiple of their sum
-- above the maximum of the old list is always available.
private theorem fresh (l : List ℕ) (hl : 2 ≤ l.length)
    (pos : ∀ x ∈ l, 0 < x) :
    0 < OMA.S_oeis_a352943.next l ∧ OMA.S_oeis_a352943.next l ∉ l := by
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
  exact ⟨spec.1, spec.2.1⟩

private theorem invariant_terms (k : ℕ) :
    (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨hp, hn⟩ := fresh (terms k) (by rw [length_terms]; omega) ih.1
    rw [terms]
    exact ⟨List.forall_mem_cons.mpr ⟨hp, ih.1⟩, List.nodup_cons.mpr ⟨hn, ih.2⟩⟩

private theorem read_at (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    a n = (terms k).reverse[n-1]'(by rw [List.length_reverse, length_terms]; omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [a, if_neg (by omega)]
    exact List.getD_eq_getElem _ _ _
  | succ k hk ih =>
    simp only [terms, List.reverse_cons]
    rw [List.getElem_append_left (by rw [List.length_reverse, length_terms]; omega)]
    exact ih

theorem OMA.solution : OMA.R_oeis_a352943_R1.H2 := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [read_at i (i+j) hi (by omega), read_at j (i+j) hj (by omega)] at eq
  have nd : (terms (i+j)).reverse.Nodup := by simpa using (invariant_terms (i+j)).2
  have := nd.getElem_inj_iff.mp eq
  omega
