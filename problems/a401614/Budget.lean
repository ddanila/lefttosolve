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

private theorem height_ge_of_seen {n : ℕ} {h : Fin n → ℕ} (hv : Valid h)
    (i : Fin n) (s : Finset (Fin n)) (hs : ∀ j ∈ s, Sees h i j) :
    s.card ≤ h i := by
  classical
  let G := visibility h
  have hsub : s ⊆ G.neighborFinset i := fun j hj => (G.mem_neighborFinset i j).mpr (hs j hj)
  have hb := Finset.card_le_card hsub
  rw [G.card_neighborFinset_eq_degree, ← G.card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card] at hb
  change s.card ≤ Nat.card {j : Fin n // Sees h i j} at hb
  rwa [hv i] at hb

private theorem sees_next {n : ℕ} (h : Fin n → ℕ) {i j : Fin n}
    (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) : Sees h i j :=
  path_le_visibility h (SimpleGraph.pathGraph_adj.mpr hij)

private theorem height_ge_one_of_neighbor {n : ℕ} {h : Fin n → ℕ} (hv : Valid h)
    {i j : Fin n} (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) : 1 ≤ h i := by
  have hh := height_ge_of_seen hv i {j} (by
    intro k hk
    simp at hk
    subst k
    exact sees_next h hij)
  simpa using hh

private theorem interior_height_ge_two {n : ℕ} {h : Fin n → ℕ} (hv : Valid h)
    (i : Fin n) (hl : 0 < i.val) (hr : i.val + 1 < n) : 2 ≤ h i := by
  let l : Fin n := ⟨i.val - 1, by omega⟩
  let r : Fin n := ⟨i.val + 1, hr⟩
  have hne : l ≠ r := by
    intro he
    have hh := congrArg Fin.val he
    change i.val - 1 = i.val + 1 at hh
    omega
  have hb := height_ge_of_seen hv i {l, r} (by
    intro j hj
    simp at hj
    rcases hj with rfl | rfl
    · exact sees_next h (Or.inr (by change i.val - 1 + 1 = i.val; omega))
    · exact sees_next h (Or.inl rfl))
  simpa [hne] using hb

private theorem sees_across_two {n : ℕ} (h : Fin n → ℕ) (a : ℕ) (ha : a + 2 < n)
    (hi : 2 ≤ h ⟨a, by omega⟩) (hj₂ : h ⟨a + 1, by omega⟩ = 2)
    (hk : 2 ≤ h ⟨a + 2, ha⟩) :
    Sees h ⟨a, by omega⟩ ⟨a + 2, ha⟩ := by
  let i : Fin n := ⟨a, by omega⟩
  let j : Fin n := ⟨a + 1, by omega⟩
  let k : Fin n := ⟨a + 2, ha⟩
  change Sees h i k
  change 2 ≤ h i at hi
  change h j = 2 at hj₂
  change 2 ≤ h k at hk
  refine ⟨?_, fun m hm => ?_⟩
  · intro he
    have heval := congrArg Fin.val he
    change a = a + 2 at heval
    omega
  · have hmval : m.val = a + 1 := by
      change a < m.val ∧ m.val < a + 2 ∨ a + 2 < m.val ∧ m.val < a at hm
      omega
    have he : m = j := Fin.ext hmval
    subst m
    rw [hj₂]
    change (2 : ℤ) * |(↑(a + 2) : ℤ) - ↑a| ≤
      (h i : ℤ) * |(↑(a + 2) : ℤ) - ↑(a + 1)| +
      (h k : ℤ) * |(↑(a + 1) : ℤ) - ↑a|
    push_cast
    rw [show (a : ℤ) + 2 - a = 2 by omega,
      show (a : ℤ) + 2 - (a + 1) = 1 by omega,
      show (a : ℤ) + 1 - a = 1 by omega]
    norm_num
    omega

/-- Two neighboring interior rooftops have total height at least five
if a third interior rooftop follows them. -/
theorem adjacent_interior_budget {n : ℕ} {h : Fin n → ℕ} (hv : Valid h)
    (a : ℕ) (ha : 0 < a) (hn : a + 3 < n) :
    5 ≤ h ⟨a, by omega⟩ + h ⟨a + 1, by omega⟩ := by
  let l : Fin n := ⟨a - 1, by omega⟩
  let i : Fin n := ⟨a, by omega⟩
  let j : Fin n := ⟨a + 1, by omega⟩
  let k : Fin n := ⟨a + 2, by omega⟩
  have hi := interior_height_ge_two hv i (by exact ha) (by change a + 1 < n; omega)
  have hj := interior_height_ge_two hv j (by change 0 < a + 1; omega)
    (by change a + 1 + 1 < n; omega)
  have hk := interior_height_ge_two hv k (by change 0 < a + 2; omega) hn
  change 5 ≤ h i + h j
  by_contra! hlt
  have hj₂ : h j = 2 := by omega
  have hne {x y : Fin n} (hh : x.val < y.val) : x ≠ y := by
    intro he
    exact hh.ne (congrArg Fin.val he)
  have hl_j := hne (x := l) (y := j) (by change a - 1 < a + 1; omega)
  have hl_k := hne (x := l) (y := k) (by change a - 1 < a + 2; omega)
  have hj_k := hne (x := j) (y := k) (by change a + 1 < a + 2; omega)
  have hsee := sees_across_two h a (by omega) hi hj₂ hk
  have hb := height_ge_of_seen hv i {l, j, k} (by
    intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl
    · exact sees_next h (Or.inr (by change a - 1 + 1 = a; omega))
    · exact sees_next h (Or.inl rfl)
    · exact hsee)
  have : 3 ≤ h i := by simpa [hl_j, hl_k, hj_k] using hb
  omega

/-- Pairing interior rooftops yields a lower bound with slope five halves. -/
theorem paired_budget_lower_bound {n : ℕ} {h : Fin n → ℕ} (hn : 3 ≤ n) (hv : Valid h) :
    2 * (n - 1) + (n - 3) / 2 ≤ ∑ i, h i := by
  let f (a : ℕ) : ℕ := if ha : a < n then h ⟨a, ha⟩ else 0
  have hs (a : ℕ) (ha : a < n) : f a = h ⟨a, ha⟩ := dif_pos ha
  have f_one (a b : ℕ) (ha : a < n) (hb : b < n)
      (hab : a + 1 = b ∨ b + 1 = a) : 1 ≤ f a := by
    rw [hs a ha]
    exact height_ge_one_of_neighbor hv (j := ⟨b, hb⟩) hab
  have hprefix (p : ℕ) (hp : p ≤ (n - 3) / 2) :
      5 * p + 1 ≤ ∑ a ∈ Finset.range (2 * p + 1), f a := by
    induction p with
    | zero => simpa using f_one 0 1 (by omega) (by omega) (Or.inl rfl)
    | succ p ih =>
      have hprev := ih (by omega)
      have hi : 2 * p + 1 + 3 < n := by omega
      have hpair : 5 ≤ f (2 * p + 1) + f (2 * p + 2) := by
        rw [hs _ (by omega), hs _ (by omega)]
        exact adjacent_interior_budget hv (2 * p + 1) (by omega) hi
      rw [show 2 * (p + 1) + 1 = (2 * p + 1 + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  let p := (n - 3) / 2
  have hpart := hprefix p le_rfl
  let r := n - 2 - 2 * p
  have hsplit : 2 * p + 1 + r = n - 1 := by dsimp [r, p]; omega
  have hremaining : 2 * r ≤ ∑ a ∈ Finset.range r, f (2 * p + 1 + a) := by
    calc
      2 * r = ∑ _a ∈ Finset.range r, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have hlt := Finset.mem_range.mp ha
        have hpos : 0 < 2 * p + 1 + a := by omega
        have hr : 2 * p + 1 + a + 1 < n := by omega
        rw [hs _ (by omega)]
        exact interior_height_ge_two hv _ hpos hr
  have hmiddle : 5 * p + 1 + 2 * r ≤ ∑ a ∈ Finset.range (n - 1), f a := by
    rw [← hsplit, Finset.sum_range_add]
    omega
  have hlast := f_one (n - 1) (n - 2) (by omega) (by omega) (Or.inr (by omega))
  have hsum : (∑ i, h i) = ∑ a ∈ Finset.range n, f a := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (hs i.val i.isLt).symm
  rw [hsum, show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  simp only [show n - 1 + 1 = n by omega]
  change 2 * (n - 1) + p ≤ _
  omega

/-- A height-two center forces a distinct edge joining its two neighbors.
Counting these edges and the taller centers gives a lower bound of slope eight thirds. -/
theorem chord_budget_lower_bound {n : ℕ} {h : Fin n → ℕ} (hn : 5 ≤ n) (hv : Valid h) :
    8 * n ≤ 3 * (∑ i, h i) + 14 := by
  classical
  let m := n - 4
  let center (i : Fin m) : Fin n := ⟨i.val + 2, by have := i.isLt; dsimp [m] at this; omega⟩
  let low : Finset (Fin m) := Finset.univ.filter fun i => h (center i) = 2
  let tall : Finset (Fin m) := Finset.univ.filter fun i => h (center i) ≠ 2
  have hcounts : low.card + tall.card = m := by
    simpa [low, tall] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun i => h (center i) = 2))
  let G := visibility h
  let P := SimpleGraph.pathGraph n
  let chord (i : Fin m) : Sym2 (Fin n) :=
    s(⟨i.val + 1, by have := i.isLt; dsimp [m] at this; omega⟩,
      ⟨i.val + 3, by have := i.isLt; dsimp [m] at this; omega⟩)
  have hchord : Function.Injective chord := by
    intro i j he
    apply Fin.ext
    change s((⟨i.val + 1, _⟩ : Fin n), ⟨i.val + 3, _⟩) =
      s(⟨j.val + 1, _⟩, ⟨j.val + 3, _⟩) at he
    rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, he₂⟩
    · have h₁ := congrArg Fin.val he
      change i.val + 1 = j.val + 1 at h₁
      omega
    · have h₁ := congrArg Fin.val he
      have h₂ := congrArg Fin.val he₂
      change i.val + 1 = j.val + 3 at h₁
      change i.val + 3 = j.val + 1 at h₂
      omega
  have hchords : low.image chord ⊆ G.edgeFinset \ P.edgeFinset := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hn₄ : i.val + 4 < n := by have := i.isLt; dsimp [m] at this; omega
    have hlow : h (center i) = 2 := (Finset.mem_filter.mp hi).2
    have h₁ : 2 ≤ h ⟨i.val + 1, by omega⟩ := interior_height_ge_two hv _
      (by change 0 < i.val + 1; omega) (by change i.val + 1 + 1 < n; omega)
    have h₃ : 2 ≤ h ⟨i.val + 3, by omega⟩ := interior_height_ge_two hv _
      (by change 0 < i.val + 3; omega) (by change i.val + 3 + 1 < n; omega)
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact sees_across_two h (i.val + 1) (by omega) h₁ hlow h₃
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
      change ¬ (i.val + 1 + 1 = i.val + 3 ∨ i.val + 3 + 1 = i.val + 1)
      omega
  have hlo := Finset.card_le_card hchords
  rw [Finset.card_image_of_injective _ hchord, Finset.card_sdiff_of_subset
    (SimpleGraph.edgeFinset_mono (path_le_visibility h))] at hlo
  change low.card ≤ G.edgeFinset.card - P.edgeFinset.card at hlo
  have hpath : n ≤ P.edgeFinset.card + 1 := by
    have hc : P.Connected := by
      dsimp [P]
      cases n with
      | zero => omega
      | succ k => exact SimpleGraph.pathGraph_connected k
    have hb := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hb
    exact hb
  have he := budget_eq_twice_edges hv
  change (∑ i, h i) = 2 * Nat.card G.edgeSet at he
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at he
  let f (a : ℕ) := if ha : a < n then h ⟨a, ha⟩ else 0
  have hf (a : ℕ) (ha : a < n) : f a = h ⟨a, ha⟩ := dif_pos ha
  have f_one (a b : ℕ) (ha : a < n) (hb : b < n)
      (hab : a + 1 = b ∨ b + 1 = a) : 1 ≤ f a := by
    rw [hf a ha]
    exact height_ge_one_of_neighbor hv (j := ⟨b, hb⟩) hab
  have hs : tall.card + 2 * m ≤ ∑ i : Fin m, h (center i) := by
    calc
      tall.card + 2 * m = ∑ i : Fin m, ((if i ∈ tall then 1 else 0) + 2) := by
        simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        have hi := i.isLt
        dsimp [m] at hi
        have hb := interior_height_ge_two hv (center i)
          (by change 0 < i.val + 2; omega) (by change i.val + 2 + 1 < n; omega)
        split
        · rename_i ht
          have hne : h (center i) ≠ 2 := (Finset.mem_filter.mp ht).2
          omega
        · omega
  have hcenter : (∑ i : Fin m, h (center i)) = ∑ a ∈ Finset.range m, f (2 + a) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [hf _ (by have := i.isLt; dsimp [m] at this; omega)]
    congr 1
    apply Fin.ext
    simp [center, Nat.add_comm]
  rw [hcenter] at hs
  have h₀ := f_one 0 1 (by omega) (by omega) (Or.inl rfl)
  have hlast := f_one (n - 1) (n - 2) (by omega) (by omega) (Or.inr (by omega))
  have h₂ (a : ℕ) (ha : 0 < a) (hb : a + 1 < n) : 2 ≤ f a := by
    rw [hf a (by omega)]
    exact interior_height_ge_two hv _ ha hb
  have hfirst := h₂ 1 (by decide) (by omega)
  have hpen := h₂ (n - 2) (by omega) (by omega)
  have hsum : (∑ i, h i) = ∑ a ∈ Finset.range n, f a := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => (hf i.val i.isLt).symm
  have hsplit : (∑ a ∈ Finset.range n, f a) =
      f 0 + f 1 + (∑ a ∈ Finset.range m, f (2 + a)) + f (n - 2) + f (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, Finset.sum_range_succ]
    rw [show n - 1 = n - 2 + 1 by omega, Finset.sum_range_succ,
      show n - 2 = 2 + m by dsimp [m]; omega, Finset.sum_range_add]
    simp [Finset.sum_range_succ, show 2 + m = n - 2 by dsimp [m]; omega]
  rw [hsplit] at hsum
  dsimp [m] at hcounts hs hsum
  omega

private def pairGuard (n index left right : ℕ) : Bool :=
  decide (index < 2 ∨ n ≤ index + 2 ∨ 0 < left + right)

private def checkVectors (n : ℕ) :
    (r : ℕ) → ℕ → ℕ → ℕ → ((Fin r → ℕ) → Bool) → Bool
  | 0, _, _, _, test => test Fin.elim0
  | r + 1, b, index, prev, test => (List.range (b + 1)).all fun a =>
      if pairGuard n index prev a then
        checkVectors n r (b - a) (index + 1) a (fun f => test (Fin.cons a f))
      else true

private def respectsPairs (n : ℕ) : (r : ℕ) → ℕ → ℕ → (Fin r → ℕ) → Prop
  | 0, _, _, _ => True
  | r + 1, index, prev, f =>
      pairGuard n index prev (f 0) = true ∧
        respectsPairs n r (index + 1) (f 0) (Fin.tail f)

private theorem checkVectors_sound {n r b index prev : ℕ}
    (f : Fin r → ℕ) (test : (Fin r → ℕ) → Bool)
    (hb : ∑ i, f i ≤ b) (hp : respectsPairs n r index prev f)
    (hc : checkVectors n r b index prev test = true) : test f = true := by
  induction r generalizing b index prev with
  | zero =>
    have he : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simpa only [he, checkVectors] using hc
  | succ r ih =>
    rw [Fin.sum_univ_succ] at hb
    have hl : f 0 < b + 1 := by omega
    have ht : ∑ i : Fin r, Fin.tail f i ≤ b - f 0 := by
      change (∑ i : Fin r, f i.succ) ≤ b - f 0
      omega
    obtain ⟨head, tail⟩ := hp
    unfold checkVectors at hc
    have hs := List.all_eq_true.mp hc (f 0) (List.mem_range.mpr hl)
    rw [if_pos head] at hs
    simpa only [Fin.cons_self_tail] using ih (Fin.tail f)
      (fun g => test (Fin.cons (f 0) g)) ht tail hs

private theorem respectsPairs_of_indexed {n r index prev : ℕ} (f : Fin r → ℕ)
    (hp : ∀ i : Fin r, pairGuard n (index + i.val)
      (if _hi : i.val = 0 then prev else f ⟨i.val - 1, by have := i.isLt; omega⟩)
      (f i) = true) :
    respectsPairs n r index prev f := by
  induction r generalizing index prev with
  | zero => trivial
  | succ r ih =>
    refine ⟨?_, ih (Fin.tail f) ?_⟩
    · simpa using hp 0
    · intro i
      have hc := hp i.succ
      have hi : i.succ.val ≠ 0 := by simp
      rw [dif_neg hi] at hc
      rw [show index + 1 + i.val = index + i.succ.val by change index + 1 + i.val = index + (i.val + 1); omega]
      have he : (⟨i.succ.val - 1, by have := i.isLt; omega⟩ : Fin (r + 1)) = i.castSucc := by
        apply Fin.ext
        simp
      rw [he] at hc
      change pairGuard n (index + i.succ.val)
        (if _hi : i.val = 0 then f 0 else f (⟨i.val - 1, _⟩ : Fin r).succ)
        (f i.succ) = true
      suffices he' : (if _hi : i.val = 0 then f 0 else f (⟨i.val - 1, _⟩ : Fin r).succ) =
          f i.castSucc by rw [he']; exact hc
      split
      · rename_i hzero
        congr
        exact Fin.ext hzero.symm
      · rename_i hpos
        congr
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega

private def baseline {n : ℕ} (i : Fin n) : ℕ :=
  if 0 < i.val ∧ i.val + 1 < n then 2 else 1

private theorem baseline_le {n : ℕ} {h : Fin n → ℕ} (hn : 2 ≤ n) (hv : Valid h)
    (i : Fin n) : baseline i ≤ h i := by
  unfold baseline
  split
  · exact interior_height_ge_two hv i (by omega) (by omega)
  · by_cases hi : i.val + 1 < n
    · exact height_ge_one_of_neighbor hv (j := ⟨i.val + 1, hi⟩) (Or.inl rfl)
    · have hip : 0 < i.val := by have := i.isLt; omega
      exact height_ge_one_of_neighbor hv (j := ⟨i.val - 1, by have := i.isLt; omega⟩)
        (Or.inr (by change i.val - 1 + 1 = i.val; omega))

private def validBool {n : ℕ} (h : Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i =>
    decide ((List.finRange n).countP (fun j => decide (Sees h i j)) = h i)

private theorem validBool_iff {n : ℕ} (h : Fin n → ℕ) :
    validBool h = true ↔ Valid h := by
  have hcount (i : Fin n) : (List.finRange n).countP (fun j => decide (Sees h i j)) =
      Nat.card {j : Fin n // Sees h i j} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← (List.nodup_finRange n).card_eq_countP]
    congr 1
    ext j
    simp
  simp only [validBool, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, hcount, Valid]

private def rejectsBudget (n b : ℕ) : Bool :=
  checkVectors n n b 0 0 fun f =>
    !(validBool fun i => baseline i + f i)

private theorem exceeds_checked_budget {n b : ℕ} {h : Fin n → ℕ} (hn : 2 ≤ n)
    (hv : Valid h) (hcheck : rejectsBudget n b = true) :
    (∑ i : Fin n, baseline i) + b < ∑ i, h i := by
  by_contra! hb
  let f (i : Fin n) := h i - baseline i
  have he (i : Fin n) : baseline i + f i = h i := by
    have := baseline_le hn hv i
    dsimp [f]
    omega
  have hsum := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => baseline i) (g := f)
  simp only [he] at hsum
  have hp : respectsPairs n n 0 0 f := by
    apply respectsPairs_of_indexed
    intro i
    have hi := i.isLt
    simp only [Nat.zero_add, pairGuard, decide_eq_true_eq]
    by_cases hbdy : i.val < 2 ∨ n ≤ i.val + 2
    · omega
    · have h₁ : 0 < i.val - 1 := by omega
      have h₂ : (i.val - 1) + 3 < n := by omega
      have hpair := adjacent_interior_budget hv (i.val - 1) h₁ h₂
      let j : Fin n := ⟨i.val - 1, by omega⟩
      have hj : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
      rw [hj] at hpair
      change 5 ≤ h j + h i at hpair
      have hb_j : baseline j = 2 := by
        unfold baseline
        exact if_pos ⟨h₁, by change i.val - 1 + 1 < n; omega⟩
      have hb_i : baseline i = 2 := by
        unfold baseline
        exact if_pos ⟨by omega, by omega⟩
      have he_j := he j
      have he_i := he i
      rw [hb_j] at he_j
      rw [hb_i] at he_i
      rw [dif_neg (by omega)]
      change i.val < 2 ∨ n ≤ i.val + 2 ∨ 0 < f j + f i
      omega
  have hf := checkVectors_sound f _ (by omega) hp hcheck
  have hvalid : validBool (fun i => baseline i + f i) = true := by
    apply (validBool_iff _).mpr
    simpa only [he] using hv
  simp [hvalid] at hf

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The exact extension inequality for the next four sizes. -/
theorem target_six_through_nine (n : ℕ) (hn : 6 ≤ n) (hn₉ : n ≤ 9)
    (s : Fin (n + 1) → ℕ) (hv : Valid s) :
    ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) + 2 ≤ ∑ i, s i := by
  have he := (even_budget_and_lower_bound hv).1
  obtain ⟨k, hk⟩ := he
  interval_cases n
  · have hb := exceeds_checked_budget (b := 2) (by decide) hv (by decide +kernel)
    refine ⟨![1, 3, 2, 4, 2, 2], (validBool_iff _).mp (by decide), ?_⟩
    norm_num [Fin.sum_univ_succ, baseline] at hb hk ⊢
    omega
  · have hb := exceeds_checked_budget (b := 2) (by decide) hv (by decide +kernel)
    refine ⟨![1, 3, 2, 4, 2, 3, 1], (validBool_iff _).mp (by decide), ?_⟩
    norm_num [Fin.sum_univ_succ, baseline] at hb hk ⊢
    omega
  · have hb := exceeds_checked_budget (b := 4) (by decide) hv (by decide +kernel)
    refine ⟨![1, 3, 2, 4, 2, 4, 2, 2], (validBool_iff _).mp (by decide), ?_⟩
    norm_num [Fin.sum_univ_succ, baseline] at hb hk ⊢
    omega
  · have hb := exceeds_checked_budget (b := 4) (by decide) hv (by decide +kernel)
    refine ⟨![1, 3, 2, 4, 2, 4, 2, 3, 1], (validBool_iff _).mp (by decide), ?_⟩
    norm_num [Fin.sum_univ_succ, baseline] at hb hk ⊢
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The extension from ten to eleven rooftops. -/
theorem target_ten (s : Fin 11 → ℕ) (hv : Valid s) :
    ∃ h : Fin 10 → ℕ, Valid h ∧ (∑ i, h i) + 2 ≤ ∑ i, s i := by
  obtain ⟨k, hk⟩ := (even_budget_and_lower_bound hv).1
  have hb := exceeds_checked_budget (b := 6) (by decide) hv (by decide +kernel)
  refine ⟨![1, 3, 3, 2, 4, 4, 2, 3, 3, 1], (validBool_iff _).mp (by decide), ?_⟩
  norm_num [Fin.sum_univ_succ, baseline] at hb hk ⊢
  omega

/-- The exact platform inequality for all extension sizes up to ten. -/
theorem target_through_ten (n : ℕ) (hn : 1 ≤ n) (hn₁₀ : n ≤ 10)
    (s : Fin (n + 1) → ℕ) (hv : Valid s) :
    ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) + 2 ≤ ∑ i, s i := by
  by_cases hsmall : n ≤ 5
  · exact target_through_five n hn hsmall s hv
  · by_cases hmid : n ≤ 9
    · exact target_six_through_nine n (by omega) hmid s hv
    · have he : n = 10 := by omega
      subst n
      exact target_ten s hv

end A401614
