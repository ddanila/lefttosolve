import OMAStatements.S_oeis_a401614
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse

open OMA.S_oeis_a401614

namespace A401614

private def visibility {n : ℕ} (h : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj := Sees h
  symm := ⟨by
    intro i j hij
    refine ⟨hij.1.symm, fun k hk => ?_⟩
    simpa only [abs_sub_comm (i : ℤ) j, abs_sub_comm (i : ℤ) k, abs_sub_comm (k : ℤ) j, add_comm] using hij.2 k (Or.comm.mp hk)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem path_le_visibility {n : ℕ} (h : Fin n → ℕ) :
    SimpleGraph.pathGraph n ≤ visibility h := by
  intro i j hij
  rw [SimpleGraph.pathGraph_adj] at hij
  refine ⟨?_, fun k hk => ?_⟩
  · intro heq
    subst j
    omega
  · change i.val < k.val ∧ k.val < j.val ∨ j.val < k.val ∧ k.val < i.val at hk
    omega

private theorem budget_eq_twice_edges {n : ℕ} {h : Fin n → ℕ} (hv : Valid h) :
    ∑ i, h i = 2 * Nat.card (visibility h).edgeSet := by
  classical
  let G := visibility h
  have hd (i : Fin n) : h i = G.degree i := by
    rw [← hv i, ← G.card_neighborSet_eq_degree]
    exact Nat.card_eq_fintype_card
  simp_rw [hd]
  rw [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- The visibility graph is connected and the budget counts edges twice. -/
theorem even_budget_and_lower_bound {n : ℕ} {h : Fin n → ℕ} (hv : Valid h) :
    Even (∑ i, h i) ∧ 2 * (n - 1) ≤ ∑ i, h i := by
  have he := budget_eq_twice_edges hv
  refine ⟨⟨Nat.card (visibility h).edgeSet, by omega⟩, ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    have hc := (SimpleGraph.pathGraph_connected n).mono (path_le_visibility h)
    have hb := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at hb
    change n + 1 ≤ Nat.card (visibility h).edgeSet + 1 at hb
    rw [Nat.add_sub_cancel]
    exact (Nat.mul_le_mul_left 2 (Nat.le_of_add_le_add_right hb)).trans_eq he.symm

private theorem interior_height_of_only_path {n : ℕ} {h : Fin n → ℕ}
    (hv : Valid h) (hg : visibility h = SimpleGraph.pathGraph n)
    (i : Fin n) (hleft : 0 < i.val) (hright : i.val + 1 < n) : h i = 2 := by
  let left : Fin n := ⟨i.val - 1, by omega⟩
  let right : Fin n := ⟨i.val + 1, hright⟩
  have hneighbor (j : Fin n) : Sees h i j ↔ j = left ∨ j = right := by
    change (visibility h).Adj i j ↔ _
    rw [hg, SimpleGraph.pathGraph_adj]
    simp only [Fin.ext_iff]
    change i.val + 1 = j.val ∨ j.val + 1 = i.val ↔
      j.val = i.val - 1 ∨ j.val = i.val + 1
    omega
  have hd : left ≠ right := by
    intro he
    have he' := congrArg Fin.val he
    change i.val - 1 = i.val + 1 at he'
    omega
  let e : {j : Fin n // Sees h i j} ≃ Bool :=
    { toFun := fun j => j.val != left
      invFun := fun b => if b then ⟨right, (hneighbor right).mpr (Or.inr rfl)⟩
                            else ⟨left, (hneighbor left).mpr (Or.inl rfl)⟩
      left_inv := by
        intro j
        obtain hl | hr := (hneighbor j.val).mp j.property
        · apply Subtype.ext
          simp [hl]
        · apply Subtype.ext
          simp [hr, Ne.symm hd]
      right_inv := by intro b; cases b <;> simp [Ne.symm hd] }
  rw [← hv i, Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- With at least five rooftops the visibility graph has an edge outside the path. -/
theorem lower_bound_five {n : ℕ} {h : Fin n → ℕ} (hn : 5 ≤ n) (hv : Valid h) :
    2 * n ≤ ∑ i, h i := by
  classical
  have hne : visibility h ≠ SimpleGraph.pathGraph n := by
    intro he
    let i : Fin n := ⟨1, by omega⟩
    let j : Fin n := ⟨2, by omega⟩
    let k : Fin n := ⟨3, by omega⟩
    have hi : h i = 2 := interior_height_of_only_path hv he i (by change 0 < 1; decide) (by change 2 < n; omega)
    have hj : h j = 2 := interior_height_of_only_path hv he j (by change 0 < 2; decide) (by change 3 < n; omega)
    have hk : h k = 2 := interior_height_of_only_path hv he k (by change 0 < 3; decide) (by change 4 < n; omega)
    have hsee : (visibility h).Adj i k := by
      refine ⟨by intro heq; have := congrArg Fin.val heq; change 1 = 3 at this; omega, fun m hm => ?_⟩
      have hmval : m.val = 2 := by
        change 1 < m.val ∧ m.val < 3 ∨ 3 < m.val ∧ m.val < 1 at hm
        omega
      have hmid : m = j := Fin.ext hmval
      subst m
      rw [hi, hj, hk]
      norm_num [i, j, k]
    rw [he, SimpleGraph.pathGraph_adj] at hsee
    exact (by decide : ¬(1 + 1 = 3 ∨ 3 + 1 = 1)) hsee
  have hs : SimpleGraph.pathGraph n < visibility h :=
    lt_of_le_of_ne (path_le_visibility h) (Ne.symm hne)
  have hcount := Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono hs)
  have hconn : (SimpleGraph.pathGraph n).Connected := by
    cases n with
    | zero => omega
    | succ m => exact SimpleGraph.pathGraph_connected m
  have hpath := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hpath
  rw [budget_eq_twice_edges hv, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

private instance {n : ℕ} (h : Fin n → ℕ) (i j : Fin n) : Decidable (Sees h i j) :=
  inferInstanceAs (Decidable (_ ∧ ∀ _k : Fin n, _ → _))

/-- The merged budget inequality holds for the first five extension sizes. -/
theorem target_through_five (n : ℕ) (hn : 1 ≤ n) (hn₅ : n ≤ 5)
    (s : Fin (n + 1) → ℕ) (hv : Valid s) :
    ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) + 2 ≤ ∑ i, s i := by
  have hb := (even_budget_and_lower_bound hv).2
  have hb₅ : 4 ≤ n → 2 * (n + 1) ≤ ∑ i, s i :=
    fun hn => lower_bound_five (by omega) hv
  interval_cases n
  · refine ⟨![0], ?_, ?_⟩
    · simp only [Valid, Nat.card_eq_fintype_card]
      decide
    · simpa using hb
  · refine ⟨![1, 1], ?_, ?_⟩
    · simp only [Valid, Nat.card_eq_fintype_card]
      decide
    · simpa [Fin.sum_univ_succ] using hb
  · refine ⟨![1, 2, 1], ?_, ?_⟩
    · simp only [Valid, Nat.card_eq_fintype_card]
      decide
    · simpa [Fin.sum_univ_succ] using hb
  · refine ⟨![1, 2, 2, 1], ?_, ?_⟩
    · simp only [Valid, Nat.card_eq_fintype_card]
      decide
    · have hs := hb₅ (by decide)
      simp [Fin.sum_univ_succ] at hs ⊢
      omega
  · refine ⟨![1, 3, 2, 3, 1], ?_, ?_⟩
    · simp only [Valid, Nat.card_eq_fintype_card]
      decide
    · have hs := hb₅ (by decide)
      simp [Fin.sum_univ_succ] at hs ⊢
      omega

end A401614
