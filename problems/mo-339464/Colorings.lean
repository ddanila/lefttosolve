import Mathlib
-- This fragment follows the merged statement.

namespace MO339464
open OMA.S_mo_339464 Polynomial
open scoped BigOperators

private def Respects {n k : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ e ∈ F, c e.1 = c e.2

private def Proper {n k : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ e ∈ E, c e.1 ≠ c e.2

private instance {n k : ℕ} (F : Finset (Fin n × Fin n)) (c : Fin n → Fin k) :
    Decidable (Respects F c) := by
  unfold Respects
  infer_instance

private instance {n k : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin k) :
    Decidable (Proper E c) := by
  unfold Proper
  infer_instance

private theorem monochromatic_of_adj {n k : ℕ} {F : Finset (Fin n × Fin n)}
    {c : Fin n → Fin k} (h : Respects F c) {i j : Fin n} (ha : (graph F).Adj i j) :
    c i = c j :=
  ha.2.elim (fun hF => h (i, j) hF) (fun hF => (h (j, i) hF).symm)

private theorem component_count {n k : ℕ} (F : Finset (Fin n × Fin n))
    (hF : F ⊆ possibleEdges n) :
    Nat.card {c : Fin n → Fin k // Respects F c} = k ^ Nat.card (graph F).ConnectedComponent := by
  classical
  let G := graph F
  let e : (G.ConnectedComponent → Fin k) ≃ {c : Fin n → Fin k // Respects F c} :=
    { toFun := fun f => ⟨fun i => f (G.connectedComponentMk i), fun (i, j) h => by
        have hij : i < j := (Finset.mem_filter.mp (hF h)).2
        exact congrArg f (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
          (show G.Adj i j from ⟨hij.ne, Or.inl h⟩)))⟩
      invFun := fun f => SimpleGraph.ConnectedComponent.lift f.val fun _ _ w hpath => by
        clear hpath
        induction w with
        | nil => rfl
        | cons ha w ih => exact (monochromatic_of_adj f.property ha).trans ih
      left_inv := fun f => by
        funext q
        induction q using SimpleGraph.ConnectedComponent.ind with
        | h i => rfl
      right_inv := fun f => Subtype.ext (funext fun _ => rfl) }
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]

private theorem coloring_count {n k : ℕ} (E : Finset (Fin n × Fin n))
    (hE : E ⊆ possibleEdges n) :
    Nat.card {c : Fin n → Fin k // Proper E c} = Nat.card ((graph E).Coloring (Fin k)) := by
  refine Nat.card_congr
    { toFun := fun f => SimpleGraph.Coloring.mk f.val fun {i j} h =>
        h.2.elim (fun h => f.property (i, j) h) (fun h => (f.property (j, i) h).symm)
      invFun := fun f => ⟨f, fun (i, j) h => by
        have hij : i < j := (Finset.mem_filter.mp (hE h)).2
        exact f.valid ⟨hij.ne, Or.inl h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun f => by ext i; rfl }

private theorem cast_card_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Nat.card (Subtype p) : ℤ) = ∑ x : α, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter]
  simp

private theorem signed_sum_for_color {n k : ℕ} (E : Finset (Fin n × Fin n)) (c : Fin n → Fin k) :
    ∑ F ∈ E.powerset, ((-1 : ℤ) ^ F.card) * (if Respects F c then 1 else 0) =
      if Proper E c then 1 else 0 := by
  classical
  let bad := E.filter (fun e => c e.1 = c e.2)
  have he (F : Finset (Fin n × Fin n)) : F ∈ bad.powerset ↔ F ∈ E.powerset ∧ Respects F c := by
    simp only [Finset.mem_powerset, Finset.subset_iff, Respects, bad, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun e he => (h he).1, fun e he => (h he).2⟩
    · rintro ⟨h₁, h₂⟩ e he
      exact ⟨h₁ he, h₂ e he⟩
  have hf : E.powerset.filter (fun F => Respects F c) = bad.powerset := by
    ext F
    simp only [Finset.mem_filter, he]
  have hb : bad = ∅ ↔ Proper E c := by
    simp [bad, Finset.filter_eq_empty_iff, Proper]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hf]
  by_cases h : Proper E c
  · simp [hb.mpr h, h]
  · have hn := Finset.nonempty_iff_ne_empty.mpr (mt hb.mp h)
    simp [h, Finset.sum_powerset_neg_one_pow_card_of_nonempty hn]

theorem eval_eq_colorings (n : ℕ) (E : Finset (Fin n × Fin n)) (hE : E ⊆ possibleEdges n) (k : ℕ) :
    (chromaticPolynomial E).eval (k : ℤ) = (Nat.card ((graph E).Coloring (Fin k)) : ℤ) := by
  classical
  calc
    _ = ∑ F ∈ E.powerset, (-1 : ℤ) ^ F.card * (∑ c : Fin n → Fin k, if Respects F c then 1 else 0) := by
      simp only [chromaticPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply Finset.sum_congr rfl
      intro F hF
      have hh := component_count (k := k) F ((Finset.mem_powerset.mp hF).trans hE)
      rw [← cast_card_subtype, hh, Nat.cast_pow]
    _ = ∑ c : Fin n → Fin k, if Proper E c then 1 else 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun c _ => signed_sum_for_color E c)
    _ = _ := by rw [← cast_card_subtype, coloring_count E hE]

/-- The registered polynomial is invariant under relabeling the vertices. -/
theorem polynomial_eq_of_iso {n : ℕ} {E F : Finset (Fin n × Fin n)}
    (hE : E ⊆ possibleEdges n) (hF : F ⊆ possibleEdges n) (e : graph E ≃g graph F) :
    chromaticPolynomial E = chromaticPolynomial F := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial E).eval (k : ℤ) = (chromaticPolynomial F).eval (k : ℤ)
  rw [eval_eq_colorings n E hE k, eval_eq_colorings n F hF k]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := fun c => c.comp e.symm.toHom
      invFun := fun c => c.comp e.toHom
      left_inv := fun c => by ext v; simp
      right_inv := fun c => by ext v; simp }

/-- The complete graph's polynomial counts injections, giving the falling factorial. -/
theorem polynomial_complete (n : ℕ) :
    chromaticPolynomial (possibleEdges n) = descPochhammer ℤ n := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial (possibleEdges n)).eval (k : ℤ) =
    (descPochhammer ℤ n).eval (k : ℤ)
  rw [eval_eq_colorings n (possibleEdges n) (fun _ h => h) k,
    ← coloring_count (possibleEdges n) (fun _ h => h),
    descPochhammer_eval_eq_descFactorial]
  have e : {c : Fin n → Fin k // Proper (possibleEdges n) c} ≃ (Fin n ↪ Fin k) :=
    { toFun := fun c => ⟨c.val, fun i j he => by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · exact c.property (i, j) (by simp [possibleEdges, h]) he
        · exact c.property (j, i) (by simp [possibleEdges, h]) he.symm⟩
      invFun := fun c => ⟨c, fun (i, j) he => by
        have h : i < j := (Finset.mem_filter.mp he).2
        exact c.injective.ne h.ne⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

/-- Split colorings by equality across a missing edge to get addition–contraction. -/
theorem polynomial_add_contract {n m : ℕ} (E : Finset (Fin n × Fin n))
    (F : Finset (Fin m × Fin m)) (u v : Fin n)
    (hE : E ⊆ possibleEdges n) (hF : F ⊆ possibleEdges m) (huv : u < v)
    (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hcollapse : ∀ i j, π i = π j → i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (huveq : π u = π v)
    (hprop : ∀ (k : ℕ) (c : Fin m → Fin k), Proper F c ↔ Proper E (c ∘ π)) :
    chromaticPolynomial E = chromaticPolynomial (insert (u, v) E) + chromaticPolynomial F := by
  classical
  have hins : insert (u, v) E ⊆ possibleEdges n :=
    Finset.insert_subset_iff.mpr ⟨by simp [possibleEdges, huv], hE⟩
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (chromaticPolynomial E).eval (k : ℤ) =
    (chromaticPolynomial (insert (u, v) E) + chromaticPolynomial F).eval (k : ℤ)
  rw [eval_add]
  rw [eval_eq_colorings n E hE k, eval_eq_colorings n _ hins k, eval_eq_colorings m F hF k,
    ← coloring_count E hE, ← coloring_count _ hins, ← coloring_count F hF, ← Nat.cast_add]
  congr 1
  let Good := {c : Fin n → Fin k // Proper E c}
  let differs (c : Good) : Prop := c.val u ≠ c.val v
  let eNe : {c : Good // differs c} ≃ {c : Fin n → Fin k // Proper (insert (u, v) E) c} :=
    { toFun := fun c => ⟨c.val.val, fun e he => by
        rcases Finset.mem_insert.mp he with he | he
        · subst e
          exact c.property
        · exact c.val.property e he⟩
      invFun := fun c => ⟨⟨c.val, fun e he => c.property e (Finset.mem_insert_of_mem he)⟩,
        c.property _ (Finset.mem_insert_self _ _)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eEq : {c : Fin m → Fin k // Proper F c} ≃ {c : Good // ¬differs c} :=
    Equiv.ofBijective
      (fun c => ⟨⟨c.val ∘ π, (hprop k c.val).mp c.property⟩, fun h => h (congrArg c.val huveq)⟩)
      ⟨fun a b hab => by
        apply Subtype.ext
        funext x
        obtain ⟨y, rfl⟩ := hπ x
        exact congrArg (fun c : {c : Good // ¬differs c} => c.val.val y) hab,
      fun c => by
        have he : c.val.val u = c.val.val v := not_not.mp c.property
        let lift := c.val.val ∘ hπ.hasRightInverse.choose
        have hl : lift ∘ π = c.val.val := by
          funext i
          have hr := hπ.hasRightInverse.choose_spec (π i)
          rcases hcollapse _ _ hr with hi | ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact congrArg c.val.val hi
          · change c.val.val (hπ.hasRightInverse.choose (π i)) = c.val.val i
            rw [hi, hj, he]
          · change c.val.val (hπ.hasRightInverse.choose (π i)) = c.val.val i
            rw [hi, hj, he]
        have hp : Proper F lift := (hprop k lift).mpr (hl.symm ▸ c.val.property)
        exact ⟨⟨lift, hp⟩, Subtype.ext (Subtype.ext hl)⟩⟩
  let e := (Equiv.sumCongr eNe.symm eEq).trans (Equiv.sumCompl differs)
  rw [← Nat.card_congr e, Nat.card_sum]

/-- The coefficient of X in the falling factorial for a complete graph. -/
def completeLinear : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => -((n + 1 : ℕ) : ℤ) * completeLinear (n + 1)

theorem coefficient_complete (n : ℕ) :
    (chromaticPolynomial (possibleEdges n)).coeff 1 = completeLinear n := by
  rw [polynomial_complete]
  induction n with
  | zero => simp [completeLinear, coeff_one]
  | succ n ih =>
    cases n with
    | zero => simp [completeLinear]
    | succ n =>
      rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X]
      rw [coeff_zero_eq_eval_zero, descPochhammer_ne_zero_eval_zero _ (Nat.succ_ne_zero _)]
      rw [show ((n + 1 : ℕ) : ℤ[X]) = C ((n + 1 : ℕ) : ℤ) by simp, coeff_mul_C, ih]
      simp only [completeLinear]
      ring

private theorem proper_iff_adj {n k : ℕ} (E : Finset (Fin n × Fin n))
    (hE : E ⊆ possibleEdges n) (c : Fin n → Fin k) :
    Proper E c ↔ ∀ i j, (graph E).Adj i j → c i ≠ c j := by
  constructor
  · intro h i j hAdj
    exact hAdj.2.elim (fun hE => h (i, j) hE) (fun hE => (h (j, i) hE).symm)
  · intro h e he
    have hl := (Finset.mem_filter.mp (hE he)).2
    exact h _ _ ⟨hl.ne, Or.inl he⟩

/-- Addition–contraction can be checked using vertex adjacency alone. -/
theorem coefficient_add_contract {n m : ℕ} (E : Finset (Fin n × Fin n))
    (F : Finset (Fin m × Fin m)) (u v : Fin n)
    (hE : E ⊆ possibleEdges n) (hF : F ⊆ possibleEdges m) (huv : u < v)
    (π : Fin n → Fin m) (hπ : Function.Surjective π)
    (hcollapse : ∀ i j, π i = π j → i = j ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (huveq : π u = π v)
    (hpush : ∀ i j, (graph E).Adj i j → (graph F).Adj (π i) (π j))
    (hpull : ∀ x y, (graph F).Adj x y → ∃ i j, (graph E).Adj i j ∧ π i = x ∧ π j = y) :
    (chromaticPolynomial E).coeff 1 =
      (chromaticPolynomial (insert (u, v) E)).coeff 1 + (chromaticPolynomial F).coeff 1 := by
  have hp (k : ℕ) (c : Fin m → Fin k) : Proper F c ↔ Proper E (c ∘ π) := by
    rw [proper_iff_adj F hF, proper_iff_adj E hE]
    constructor
    · intro h i j hij
      exact h _ _ (hpush i j hij)
    · intro h x y hxy
      obtain ⟨i, j, hij, rfl, rfl⟩ := hpull x y hxy
      exact h i j hij
  rw [polynomial_add_contract E F u v hE hF huv π hπ hcollapse huveq hp, coeff_add]

/-- A certified list of representatives suffices to compute the image of the
coefficient, whether or not its entries are pairwise nonisomorphic. -/
theorem classCount_eq_of_cover (n : ℕ) (reps : Finset (Finset (Fin n × Fin n)))
    (hvalid : ∀ R ∈ reps, R ⊆ possibleEdges n)
    (hcover : ∀ E ⊆ possibleEdges n, ∃ R ∈ reps, Nonempty (graph E ≃g graph R)) :
    classCount n = (reps.image fun R => (chromaticPolynomial R).coeff 1).card := by
  classical
  unfold classCount
  congr 1
  ext a
  simp only [Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨R, hR, ⟨e⟩⟩ := hcover E hE
    exact ⟨R, hR, congrArg (fun p : ℤ[X] => p.coeff 1)
      (polynomial_eq_of_iso hE (hvalid R hR) e).symm⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, hvalid R hR, rfl⟩

/-- The arithmetic in an addition–contraction table is justified by
induction on the vertex count and then the number of missing edges. -/
theorem coefficient_eq_of_table
    (reps : (n : ℕ) → Finset (Finset (Fin n × Fin n)))
    (value : (n : ℕ) → Finset (Fin n × Fin n) → ℤ)
    (hvalid : ∀ n E, E ∈ reps n → E ⊆ possibleEdges n)
    (hrow : ∀ n E, E ∈ reps n →
      (E = possibleEdges n ∧ value n E = completeLinear n) ∨
      ∃ (m : ℕ) (A : Finset (Fin n × Fin n)) (F : Finset (Fin m × Fin m)),
        m < n ∧ A ∈ reps n ∧ F ∈ reps m ∧ E.card < A.card ∧
          (chromaticPolynomial E).coeff 1 =
            (chromaticPolynomial A).coeff 1 + (chromaticPolynomial F).coeff 1 ∧
          value n E = value n A + value m F) :
    ∀ n E, E ∈ reps n → (chromaticPolynomial E).coeff 1 = value n E := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro E hE
    let size := (possibleEdges n).card
    obtain ⟨d, hd⟩ : ∃ d : ℕ, size - E.card = d := ⟨_, rfl⟩
    induction d using Nat.strong_induction_on generalizing E with
    | h d ihd =>
      rcases hrow n E hE with ⟨hcomplete, hvalue⟩ |
        ⟨m, A, F, hmn, hA, hF, hs, heq, hvalue⟩
      · rw [hvalue, hcomplete, coefficient_complete]
      · have hbound : A.card ≤ size := Finset.card_le_card (hvalid n A hA)
        have hlt : size - A.card < d := by omega
        rw [heq, ihd _ hlt A hA rfl, ihn _ hmn F hF, hvalue]

end MO339464
