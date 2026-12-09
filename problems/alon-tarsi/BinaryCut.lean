import Mathlib

namespace OMA.AlonTarsi

abbrev Label := ZMod 2 × ZMod 2

private def matrixMap (m : Label × Label) (v : Label) : Label :=
  (m.1.1 * v.1 + m.1.2 * v.2, m.2.1 * v.1 + m.2.2 * v.2)

private def matrixHom (m : Label × Label) : Label →+ Label where
  toFun := matrixMap m
  map_zero' := by simp [matrixMap]
  map_add' x y := by
    ext <;> simp [matrixMap, mul_add] <;> ring

/-- Two nonzero binary flow labels can be aligned without introducing a zero label. -/
theorem align_labels (a b : Label) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ T : Label →+ Label, T b = a ∧ ∀ x : Label, x ≠ 0 → T x ≠ 0 := by
  have table : ∀ a b : Label, a ≠ 0 → b ≠ 0 →
      ∃ m : Label × Label, matrixMap m b = a ∧
        ∀ x : Label, x ≠ 0 → matrixMap m x ≠ 0 := by decide +kernel
  obtain ⟨m, hm, hn⟩ := table a b ha hb
  exact ⟨matrixHom m, hm, hn⟩

private theorem eq_of_sum_zero (a b : Label) (h : a + b = 0) : a = b :=
  (by decide +kernel : ∀ a b : Label, a + b = 0 → a = b) a b h

/-- A two-edge separator can be glued when each original incidence set is retained
on one side and the two local labelings are even on that incidence set. -/
theorem glue_two_edges {E V : Type*} [DecidableEq E]
    (left right : Finset E) (e f : E) (incidence : V → Finset E)
    (overlap : left ∩ right = {e, f})
    (hl : E → Label) (hr : E → Label)
    (hl_ne : ∀ i ∈ left, hl i ≠ 0) (hr_ne : ∀ i ∈ right, hr i ≠ 0)
    (hl_cut : hl e + hl f = 0) (hr_cut : hr e + hr f = 0)
    (localParity : ∀ v, (incidence v ⊆ left ∧ ∑ i ∈ incidence v, hl i = 0) ∨
      (incidence v ⊆ right ∧ ∑ i ∈ incidence v, hr i = 0)) :
    ∃ h : E → Label, (∀ i ∈ left ∪ right, h i ≠ 0) ∧
      ∀ v, ∑ i ∈ incidence v, h i = 0 := by
  have he : e ∈ left ∩ right := by rw [overlap]; simp
  obtain ⟨T, hT, hT_ne⟩ := align_labels (hl e) (hr e)
    (hl_ne e (Finset.mem_inter.mp he).1) (hr_ne e (Finset.mem_inter.mp he).2)
  have agree (i : E) (hi : i ∈ left ∩ right) : hl i = T (hr i) := by
    rw [overlap] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hT.symm
    · obtain rfl := Finset.mem_singleton.mp hi
      rw [← eq_of_sum_zero _ _ hl_cut, ← eq_of_sum_zero _ _ hr_cut]
      exact hT.symm
  let h : E → Label := fun i => if i ∈ left then hl i else T (hr i)
  have onLeft (i : E) (hi : i ∈ left) : h i = hl i := by simp [h, hi]
  have onRight (i : E) (hi : i ∈ right) : h i = T (hr i) := by
    by_cases hli : i ∈ left
    · rw [onLeft i hli, agree i (Finset.mem_inter.mpr ⟨hli, hi⟩)]
    · simp [h, hli]
  refine ⟨h, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact onLeft i hi ▸ hl_ne i hi
    · rw [onRight i hi]
      exact hT_ne _ (hr_ne i hi)
  · intro v
    rcases localParity v with ⟨hs, hz⟩ | ⟨hs, hz⟩
    · exact (Finset.sum_congr rfl fun i hi => onLeft i (hs hi)).trans hz
    · calc
        ∑ i ∈ incidence v, h i = ∑ i ∈ incidence v, T (hr i) :=
          Finset.sum_congr rfl fun i hi => onRight i (hs hi)
        _ = 0 := by rw [← map_sum, hz, map_zero]

private theorem support_parity {E : Type*} (s : Finset E) (f : E → ZMod 2) :
    (∑ e ∈ s, f e) = 0 ↔ Even (s.filter fun e => f e ≠ 0).card := by
  have bit : ∀ a : ZMod 2, a = if a ≠ 0 then 1 else 0 := by decide
  have hsum : (∑ e ∈ s, f e) = ∑ e ∈ s, (if f e ≠ 0 then 1 else 0) :=
    Finset.sum_congr rfl fun e _ => bit (f e)
  rw [hsum, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even]

private theorem sum_fst {E : Type*} (s : Finset E) (h : E → Label) :
    (∑ e ∈ s, h e).1 = ∑ e ∈ s, (h e).1 :=
  map_sum (AddMonoidHom.fst (ZMod 2) (ZMod 2)) h s

private theorem sum_snd {E : Type*} (s : Finset E) (h : E → Label) :
    (∑ e ∈ s, h e).2 = ∑ e ∈ s, (h e).2 :=
  map_sum (AddMonoidHom.snd (ZMod 2) (ZMod 2)) h s

/-- Binary flow coordinates give exactly the two even edge sets in the target. -/
theorem even_cover_iff_labels {V E : Type*} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) :
    (∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂) ↔
    (∃ h : E → Label, (∀ e, h e ≠ 0) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), h e = 0) := by
  classical
  constructor
  · rintro ⟨D₁, D₂, even₁, even₂, cover⟩
    let h : E → Label := fun e => (if e ∈ D₁ then 1 else 0, if e ∈ D₂ then 1 else 0)
    refine ⟨h, ?_, ?_⟩
    · intro e hz
      rcases cover e with h₁ | h₂
      · simpa [h, h₁] using congrArg Prod.fst hz
      · simpa [h, h₂] using congrArg Prod.snd hz
    · intro v
      ext <;> simp only [sum_fst, sum_snd, Prod.fst_zero, Prod.snd_zero]
      · apply (support_parity _ _).mpr
        convert even₁ v using 2
        ext e
        by_cases he : e ∈ D₁ <;> simp [h, he]
      · apply (support_parity _ _).mpr
        convert even₂ v using 2
        ext e
        by_cases he : e ∈ D₂ <;> simp [h, he]
  · rintro ⟨h, hn, hz⟩
    refine ⟨Finset.univ.filter (fun e => (h e).1 ≠ 0),
      Finset.univ.filter (fun e => (h e).2 ≠ 0), ?_, ?_, ?_⟩
    · intro v
      have hf := (support_parity _ _).mp
        (show (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), (h e).1) = 0 by
          simpa [sum_fst] using congrArg Prod.fst (hz v))
      simpa [Finset.filter_filter, and_comm] using hf
    · intro v
      have hf := (support_parity _ _).mp
        (show (∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), (h e).2) = 0 by
          simpa [sum_snd] using congrArg Prod.snd (hz v))
      simpa [Finset.filter_filter, and_comm] using hf
    · intro e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra! hab
      exact hn e (Prod.ext hab.1 hab.2)

/-- The cut consists of edges with exactly one endpoint in the vertex set. -/
def cut {V E : Type*} [DecidableEq V] (ends : E → Sym2 V)
    (edges : Finset E) (U : Finset V) : Finset E :=
  edges.filter fun e => (U.filter fun v => v ∈ ends e).card = 1

/-- Summing vertex parity over one side cancels edges internal to that side. -/
theorem sum_cut_eq_zero {V E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (h : E → Label) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (parity : ∀ v ∈ U, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0) :
    ∑ e ∈ cut ends edges U, h e = 0 := by
  classical
  calc
    ∑ e ∈ cut ends edges U, h e =
        ∑ e ∈ edges, ∑ v ∈ U, if v ∈ ends e then h e else 0 := by
      rw [cut, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const]
      let m := (U.filter fun v => v ∈ ends e).card
      change (if m = 1 then h e else 0) = m • h e
      have hm : m ≤ 2 := by
        rw [← Sym2.card_toFinset_of_not_isDiag _ (loopless e he)]
        apply Finset.card_le_card
        intro v hv
        exact Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      have ht : ∀ m : Fin 3, ∀ a : Label, (if m.val = 1 then a else 0) = m.val • a := by
        decide +kernel
      exact ht ⟨m, by omega⟩ (h e)
    _ = ∑ v ∈ U, ∑ e ∈ edges, if v ∈ ends e then h e else 0 := Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      rw [← Finset.sum_filter]
      exact parity v hv

theorem labels_eq_on_two_edge_cut {V E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (edges : Finset E) (U : Finset V)
    (h : E → Label) (loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag)
    (parity : ∀ v ∈ U, ∑ e ∈ edges.filter (fun e => v ∈ ends e), h e = 0)
    {e f : E} (hef : e ≠ f) (hcut : cut ends edges U = {e, f}) : h e = h f := by
  apply eq_of_sum_zero
  have hz := sum_cut_eq_zero ends edges U h loopless parity
  simpa [hcut, Finset.sum_insert, hef] using hz

private theorem coordinate_of_fundamental_cycles {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (tree : Finset E) (cycle : E → Finset E)
    (contains : ∀ e ∉ tree, e ∈ cycle e)
    (offTree : ∀ e ∉ tree, ∀ f ∈ cycle e, f = e ∨ f ∈ tree)
    (even : ∀ e ∉ tree, ∀ v, Even ((cycle e).filter (fun f => v ∈ ends f)).card) :
    ∃ h : E → ZMod 2, (∀ e ∉ tree, h e = 1) ∧
      ∀ v, ∑ e ∈ Finset.univ.filter (fun e => v ∈ ends e), h e = 0 := by
  let outside : Finset E := Finset.univ.filter (fun e => e ∉ tree)
  let bit : E → E → ZMod 2 := fun c e => if e ∈ cycle c then 1 else 0
  refine ⟨fun e => ∑ c ∈ outside, bit c e, ?_, ?_⟩
  · intro e he
    change (∑ c ∈ outside, bit c e) = 1
    rw [Finset.sum_eq_single e]
    · simp [bit, contains e he]
    · intro c hc hce
      have hct : c ∉ tree := (Finset.mem_filter.mp hc).2
      have hm : e ∉ cycle c := by
        intro hem
        rcases offTree c hct e hem with hac | hat
        · exact hce hac.symm
        · exact he hat
      simp [bit, hm]
    · simp [outside, he]
  · intro v
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c hc
    have hct : c ∉ tree := (Finset.mem_filter.mp hc).2
    have heq : (Finset.univ.filter (fun e => v ∈ ends e)) ∩ cycle c =
        (cycle c).filter (fun e => v ∈ ends e) := by
      ext e
      simp [and_comm]
    simpa [bit, Finset.sum_boole, ZMod.natCast_eq_zero_iff_even, heq] using even c hct v

/-- Two disjoint trees give an even cover once their fundamental cycles are supplied. -/
theorem even_cover_of_fundamental_cycles {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (ends : E → Sym2 V) (T : Fin 2 → Finset E) (C : Fin 2 → E → Finset E)
    (disjoint : Disjoint (T 0) (T 1))
    (contains : ∀ i e, e ∉ T i → e ∈ C i e)
    (offTree : ∀ i e, e ∉ T i → ∀ f ∈ C i e, f = e ∨ f ∈ T i)
    (even : ∀ i e, e ∉ T i → ∀ v, Even ((C i e).filter (fun f => v ∈ ends f)).card) :
    ∃ D₁ D₂ : Finset E, (∀ v, Even (D₁.filter (fun e => v ∈ ends e)).card) ∧
        (∀ v, Even (D₂.filter (fun e => v ∈ ends e)).card) ∧
        ∀ e, e ∈ D₁ ∨ e ∈ D₂ := by
  obtain ⟨h₁, out₁, zero₁⟩ :=
    coordinate_of_fundamental_cycles ends (T 0) (C 0) (contains 0) (offTree 0) (even 0)
  obtain ⟨h₂, out₂, zero₂⟩ :=
    coordinate_of_fundamental_cycles ends (T 1) (C 1) (contains 1) (offTree 1) (even 1)
  apply (even_cover_iff_labels ends).mpr
  refine ⟨fun e => (h₁ e, h₂ e), ?_, ?_⟩
  · intro e hz
    by_cases h : e ∈ T 0
    · have hnot : e ∉ T 1 := fun he => (Finset.disjoint_left.mp disjoint) h he
      simpa [out₂ e hnot] using congrArg Prod.snd hz
    · simpa [out₁ e h] using congrArg Prod.fst hz
  · intro v
    exact Prod.ext (by simpa only [sum_fst, Prod.fst_zero] using zero₁ v)
      (by simpa only [sum_snd, Prod.snd_zero] using zero₂ v)

end OMA.AlonTarsi
