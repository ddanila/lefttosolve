import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1
import Mathlib

open scoped BigOperators

namespace OMA.AlonTarsi

/-- An outcome with positive weight meets both the average size bound and
every constraint whose minimum already equals its average bound. -/
private theorem select_tight_weighted_outcome {I C : Type*} [Fintype I]
    (weight cost : I → ℚ) (load : C → I → ℚ) (budget : ℚ)
    (positive : ∀ i, 0 < weight i) (normal : ∑ i, weight i = 1)
    (size : ∑ i, weight i * cost i ≤ budget)
    (lower : ∀ c i, 1 ≤ load c i)
    (upper : ∀ c, ∑ i, weight i * load c i ≤ 1) :
    ∃ i, cost i ≤ budget ∧ ∀ c, load c i = 1 := by
  classical
  have tight (c : C) (i : I) : load c i = 1 := by
    have nonneg (j : I) : 0 ≤ weight j * (load c j - 1) :=
      mul_nonneg (positive j).le (sub_nonneg.mpr (lower c j))
    have ht : ∑ j, weight j * (load c j - 1) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun j _ => nonneg j)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, normal]
      exact sub_nonpos.mpr (upper c)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).mp ht i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (positive i).ne')
  suffices h : ∃ i, cost i ≤ budget by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi, fun c => tight c i⟩
  by_contra! h
  have nonempty : (Finset.univ : Finset I).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at normal
    norm_num at normal
  have hlt : ∑ i, weight i * budget < ∑ i, weight i * cost i :=
    Finset.sum_lt_sum_of_nonempty nonempty
      (fun i _ => mul_lt_mul_of_pos_left (h i) (positive i))
  rw [← Finset.sum_mul, normal, one_mul] at hlt
  exact (not_lt_of_ge size) hlt

/-- A fractional family with edge loads at most one third has a member of
size at most one third of the ground set meeting each given triple once,
provided every family member meets every triple. -/
private theorem select_sparse_triple_transversal {I E C : Type*} [Fintype I] [DecidableEq E]
    (weight : I → ℚ) (ground : Finset E) (join : I → Finset E)
    (cut : C → Finset E)
    (positive : ∀ i, 0 < weight i) (normal : ∑ i, weight i = 1)
    (sub : ∀ i, join i ⊆ ground)
    (capacity : ∀ e ∈ ground, ∑ i, (if e ∈ join i then weight i else 0) ≤ 1 / 3)
    (cutSub : ∀ c, cut c ⊆ ground) (triple : ∀ c, (cut c).card = 3)
    (meets : ∀ c i, (cut c ∩ join i).Nonempty) :
    ∃ i, 3 * (join i).card ≤ ground.card ∧ ∀ c, (cut c ∩ join i).card = 1 := by
  classical
  have bound (X : Finset E) (hX : X ⊆ ground) :
      ∑ i, weight i * ((X ∩ join i).card : ℚ) ≤ (X.card : ℚ) / 3 := by
    calc
      _ = ∑ i, ∑ e ∈ X, if e ∈ join i then weight i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ e ∈ X, ∑ i, if e ∈ join i then weight i else 0 := Finset.sum_comm
      _ ≤ _ := by
        simpa [div_eq_mul_inv] using
          Finset.sum_le_sum (s := X) (fun e he => capacity e (hX he))
  have small := bound ground Finset.Subset.rfl
  simp only [Finset.inter_eq_right.mpr (sub _)] at small
  obtain ⟨i, hi, hcut⟩ := select_tight_weighted_outcome weight
    (fun i => (join i).card) (fun c i => (cut c ∩ join i).card)
    (ground.card / 3) positive normal small
    (fun c i => by exact_mod_cast Finset.card_pos.mpr (meets c i))
    (fun c => by simpa [triple c] using bound (cut c) (cutSub c))
  refine ⟨i, ?_, fun c => by exact_mod_cast hcut c⟩
  have hn : (3 : ℚ) * (join i).card ≤ ground.card := by linarith
  exact_mod_cast hn

private theorem filter_sdiff_eq {E : Type*} [DecidableEq E] (A B : Finset E)
    (p : E → Prop) [DecidablePred p] :
    (A \ B).filter p = A.filter p \ B.filter p := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

private theorem matching_parity_complement {E : Type*} [DecidableEq E] {A B : Finset E}
    (hB : B ⊆ A) (p : E → Prop) [DecidablePred p]
    (hp : (B.filter p).card % 2 = (A.filter p).card % 2) :
    Even ((A \ B).filter p).card := by
  rw [filter_sdiff_eq, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hB),
    Nat.even_iff]
  have hle := Finset.card_le_card (Finset.filter_subset_filter p hB)
  omega

/-- Turn the fractional join certificate into the required large complement.
The cut parity hypothesis is only needed for complements and three-edge cuts. -/
private theorem large_even_of_fractional_joins {V E I C : Type*} [DecidableEq E] [Fintype I]
    (F : Finset E) (incident : V → E → Prop) [∀ v, DecidablePred (incident v)]
    (cut : C → Finset E) (J : I → Finset E) (weight : I → ℚ)
    (sub : ∀ i, J i ⊆ F) (positive : ∀ i, 0 < weight i)
    (normal : ∑ i, weight i = 1)
    (capacity : ∀ e ∈ F, ∑ i, (if e ∈ J i then weight i else 0) ≤ 1 / 3)
    (joinParity : ∀ i v, ((J i).filter (incident v)).card % 2 =
      (F.filter (incident v)).card % 2)
    (cutSub : ∀ c, cut c ⊆ F) (triple : ∀ c, (cut c).card = 3)
    (cutParity : ∀ A ⊆ F, (∀ v, Even (A.filter (incident v)).card) →
      ∀ c, Even (cut c ∩ A).card) :
    ∃ A ⊆ F, (∀ v, Even (A.filter (incident v)).card) ∧
      2 * F.card ≤ 3 * A.card ∧ ∀ c, (cut c ∩ A).Nonempty := by
  classical
  have parity (i : I) (v : V) : Even ((F \ J i).filter (incident v)).card :=
    matching_parity_complement (sub i) _ (joinParity i v)
  have cutSplit (c : C) (i : I) :
      cut c ∩ (F \ J i) = cut c \ (cut c ∩ J i) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1, fun hj => h.2.2 hj.2⟩,
      fun h => ⟨h.1, cutSub c h.1, fun hj => h.2 ⟨h.1, hj⟩⟩⟩
  have meets (c : C) (i : I) : (cut c ∩ J i).Nonempty := by
    have hc := cutParity (F \ J i) Finset.sdiff_subset (parity i) c
    rw [cutSplit, Finset.card_sdiff_of_subset Finset.inter_subset_left, triple,
      Nat.even_iff] at hc
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hit⟩ := select_sparse_triple_transversal weight F J cut
    positive normal sub capacity cutSub triple meets
  refine ⟨F \ J i, Finset.sdiff_subset, parity i, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (sub i)]
    have hc := Finset.card_le_card (sub i)
    omega
  · intro c
    apply Finset.card_pos.mp
    rw [cutSplit, Finset.card_sdiff_of_subset Finset.inter_subset_left, triple, hit]
    decide

-- Cut-counting proofs adapted from @zepedroc’s Left to Solve reduction, blob 6d0850cea9.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Licensed under the Apache License, Version 2.0 (see LICENSE).
private def crosses {V : Type} [DecidableEq V] (U : Finset V) (e : Sym2 V) : Prop :=
  ¬ (e.map (fun v => decide (v ∈ U))).IsDiag

private instance {V : Type} [DecidableEq V] (U : Finset V) : DecidablePred (crosses U) :=
  fun e => inferInstanceAs (Decidable (¬ (e.map (fun v => decide (v ∈ U))).IsDiag))

private lemma crosses_mk {V : Type} [DecidableEq V] {U : Finset V} {u v : V} :
    crosses U s(u, v) ↔ (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;>
    simp [crosses, Sym2.mk_isDiag_iff, hu, hv]

open scoped Classical in
private lemma incidence_sum_eq_crossing_add_internal {V : Type} [DecidableEq V]
    (A : Finset (Sym2 V)) (U : Finset V) (hdiag : ∀ e ∈ A, ¬ e.IsDiag) :
    (∑ v ∈ U, (A.filter (v ∈ ·)).card) =
      (A.filter (crosses U)).card + 2 * (A.filter (fun e => ∀ v ∈ e, v ∈ U)).card := by
  classical
  let internal (e : Sym2 V) : Prop := ∀ v ∈ e, v ∈ U
  change _ = _ + 2 * (A.filter internal).card
  have count (p : Sym2 V → Prop) [DecidablePred p] :
      (A.filter p).card = ∑ e ∈ A, if p e then 1 else 0 :=
    (Finset.sum_boole (R := ℕ) p A).symm
  simp only [count]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag _ he
    have hind (v : V) : (if v ∈ s(a, b) then 1 else 0 : ℕ) =
        (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      by_cases hva : v = a
      · simp [Sym2.mem_iff, hva, hab]
      · by_cases hvb : v = b <;> simp [Sym2.mem_iff, hva, hvb, hab.symm]
    have hint : internal s(a, b) ↔ a ∈ U ∧ b ∈ U := by
      simp only [internal, Sym2.mem_iff]
      constructor
      · exact fun h => ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩
      · rintro ⟨ha, hb⟩ _ (rfl | rfl) <;> assumption
    simp_rw [hind, Finset.sum_add_distrib]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [crosses_mk, ha, hb, hint]

private lemma even_cut_of_even_incidence {V : Type} [DecidableEq V]
    (A : Finset (Sym2 V)) (U : Finset V) (hdiag : ∀ e ∈ A, ¬ e.IsDiag)
    (hdeg : ∀ v, Even (A.filter (v ∈ ·)).card) :
    Even (A.filter (crosses U)).card := by
  have hsum : Even (∑ v ∈ U, (A.filter (v ∈ ·)).card) :=
    Finset.sum_induction _ Even (fun _ _ => Even.add) (by simp) (fun v _ => hdeg v)
  rw [incidence_sum_eq_crossing_add_internal A U hdiag, Nat.even_iff] at hsum
  rw [Nat.even_iff]
  omega

open SimpleGraph

-- Adapted from @maha1's walk-crossing lemma in the Fan–Raspaud R3.H1 proof.
private lemma walk_crossing_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U : Finset V} {x y : V} (p : G.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e ∈ p.edges, crosses U e := by
  induction p with
  | nil => exact absurd hx hy
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · obtain ⟨e, he, hc⟩ := ih hb hy
      exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
    · exact ⟨s(a, b), List.mem_cons_self, crosses_mk.mpr (Or.inl ⟨hx, hb⟩)⟩

private lemma cut_card_ne_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (U : Finset V) :
    (G.edgeFinset.filter (crosses U)).card ≠ 1 := by
  intro hcard
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hit : e ∈ G.edgeFinset.filter (crosses U) := by rw [he]; simp
  have aux {a b : V} (h : s(a, b) = e) (ha : a ∈ U) (hb : b ∉ U) : False := by
    have hmem : s(a, b) ∈ G.edgeFinset := by rw [h]; exact (Finset.mem_filter.mp hit).1
    have hadj : G.Adj a b := mem_edgeFinset.mp hmem
    have hp := hG s(a, b) hadj
    rw [isBridge_iff_forall_walk_mem_edges] at hp
    push Not at hp
    obtain ⟨p, hp⟩ := hp
    obtain ⟨f, hf, hc⟩ := walk_crossing_edge p ha hb
    have hfc : f ∈ G.edgeFinset.filter (crosses U) :=
      Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hf), hc⟩
    rw [he, Finset.mem_singleton] at hfc
    exact hp ((hfc.trans h.symm) ▸ hf)
  induction e using Sym2.ind with
  | h a b =>
    rcases crosses_mk.mp (Finset.mem_filter.mp hit).2 with hab | hba
    · exact aux rfl hab.1 hab.2
    · exact aux Sym2.eq_swap hba.1 hba.2


private theorem simpleGraph_large_even_of_fractional_joins {V : Type} {I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : I → Finset (Sym2 V)) (weight : I → ℚ)
    (sub : ∀ i, J i ⊆ G.edgeFinset) (positive : ∀ i, 0 < weight i)
    (normal : ∑ i, weight i = 1)
    (capacity : ∀ e ∈ G.edgeFinset, ∑ i, (if e ∈ J i then weight i else 0) ≤ 1 / 3)
    (joinParity : ∀ i v, ((J i).filter (v ∈ ·)).card % 2 =
      (G.edgeFinset.filter (v ∈ ·)).card % 2) :
    ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
      (∀ v, Even (A.filter (v ∈ ·)).card) ∧
      2 * G.edgeFinset.card ≤ 3 * A.card ∧
      ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
        (A.filter (crosses U)).Nonempty := by
  classical
  let C := {U : Finset V // (G.edgeFinset.filter (crosses U)).card = 3}
  let cuts (c : C) := G.edgeFinset.filter (crosses c.val)
  have cut_inter (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) (c : C) :
      cuts c ∩ A = A.filter (crosses c.val) := by
    ext e
    simp only [cuts, Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hA h.1, h.2⟩, h.1⟩⟩
  obtain ⟨A, hA, parity, size, hit⟩ :=
    large_even_of_fractional_joins G.edgeFinset (fun v e => v ∈ e) cuts J weight
      sub positive normal capacity joinParity (fun _ => Finset.filter_subset _ _)
      (fun c => c.property) (by
        intro A hA hpar c
        rw [cut_inter A hA c]
        exact even_cut_of_even_incidence A c.val
          (fun e he => G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hA he))) hpar)
  refine ⟨A, hA, parity, size, fun U hU => ?_⟩
  have hh := hit ⟨U, hU⟩
  rwa [cut_inter A hA] at hh

/-- Uniform capacity one third covers every cut with an odd number of
odd-incidence vertices in a bridgeless graph. -/
private theorem thirds_feasible_for_odd_cuts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (U : Finset V) (hU : Odd (U.filter fun v => Odd (G.edgeFinset.filter (v ∈ ·)).card).card) :
    1 ≤ ∑ _e ∈ G.edgeFinset.filter (crosses U), (1 / 3 : ℚ) := by
  classical
  have hsum := (Finset.odd_sum_iff_odd_card_odd
    (s := U) (fun v => (G.edgeFinset.filter (v ∈ ·)).card)).mpr hU
  rw [incidence_sum_eq_crossing_add_internal G.edgeFinset U
    (fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)), Nat.odd_iff] at hsum
  have hn := cut_card_ne_one hG U
  have hcard : 3 ≤ (G.edgeFinset.filter (crosses U)).card := by omega
  have hcast : (3 : ℚ) ≤ ((G.edgeFinset.filter (crosses U)).card : ℚ) := by
    exact_mod_cast hcard
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- The uniform-capacity case of the T-join dominant suffices for H1.
The terminal set is encoded by the parity of the full incidence counts. -/
private theorem large_even_of_odd_cut_dominant {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (dominant :
      (∀ U : Finset V, Odd (U.filter fun v => Odd (G.edgeFinset.filter (v ∈ ·)).card).card →
        1 ≤ ∑ _e ∈ G.edgeFinset.filter (crosses U), (1 / 3 : ℚ)) →
      ∃ (n : ℕ) (J : Fin n → Finset (Sym2 V)) (weight : Fin n → ℚ),
        (∀ i, J i ⊆ G.edgeFinset) ∧ (∀ i, 0 < weight i) ∧ (∑ i, weight i = 1) ∧
        (∀ e ∈ G.edgeFinset, ∑ i, (if e ∈ J i then weight i else 0) ≤ 1 / 3) ∧
        ∀ i v, ((J i).filter (v ∈ ·)).card % 2 = (G.edgeFinset.filter (v ∈ ·)).card % 2)
    (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
      (∀ v, Even (A.filter (v ∈ ·)).card) ∧
      2 * G.edgeFinset.card ≤ 3 * A.card ∧
      ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
        (A.filter (crosses U)).Nonempty := by
  obtain ⟨n, J, weight, sub, positive, normal, capacity, parity⟩ :=
    dominant (thirds_feasible_for_odd_cuts G hG)
  exact simpleGraph_large_even_of_fractional_joins G J weight sub positive normal capacity parity

/-- Couple two decompositions along their chosen crossing edge.
The two distributions assign the same total weight to each crossing edge. -/
private theorem couple_on_tight_cut {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq E]
    (a : I → ℚ) (b : J → ℚ) (left : I → E) (right : J → E) (mass : E → ℚ)
    (apos : ∀ i, 0 < a i) (bpos : ∀ j, 0 < b j)
    (amass : ∀ e, ∑ i ∈ Finset.univ.filter (fun i => left i = e), a i = mass e)
    (bmass : ∀ e, ∑ j ∈ Finset.univ.filter (fun j => right j = e), b j = mass e) :
    ∃ c : I → J → ℚ,
      (∀ i j, 0 ≤ c i j) ∧ (∀ i j, c i j ≠ 0 → left i = right j) ∧
      (∀ i, ∑ j, c i j = a i) ∧ (∀ j, ∑ i, c i j = b j) := by
  classical
  have lp (i : I) : 0 < mass (left i) := by
    rw [← amass]
    exact Finset.sum_pos' (fun k _ => (apos k).le)
      ⟨i, by simp, apos i⟩
  have rp (j : J) : 0 < mass (right j) := by
    rw [← bmass]
    exact Finset.sum_pos' (fun k _ => (bpos k).le)
      ⟨j, by simp, bpos j⟩
  let c (i : I) (j : J) := if left i = right j then a i * b j / mass (left i) else 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i j
    by_cases h : left i = right j
    · simp [c, h, div_nonneg (mul_nonneg (apos i).le (bpos j).le) (rp j).le]
    · simp [c, h]
  · intro i j h
    by_contra hn
    exact h (by simp [c, hn])
  · intro i
    simp only [c, eq_comm (a := left i), ← Finset.sum_filter, ← Finset.sum_div,
      ← Finset.mul_sum, bmass]
    exact mul_div_cancel_right₀ _ (lp i).ne'
  · intro j
    have hc (i : I) :
        c i j = if left i = right j then a i * b j / mass (right j) else 0 := by
      by_cases h : left i = right j <;> simp [c, h]
    simp only [hc, ← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_mul, amass]
    exact mul_div_cancel_left₀ _ (rp j).ne'

/-- If the capacities on a cut sum to one, every positive-weight join that
must meet the cut uses one edge there, and every capacity is saturated. -/
private theorem tight_cut_saturates {I E : Type*} [Fintype I] [DecidableEq E]
    (weight : I → ℚ) (J : I → Finset E) (cut : Finset E) (cap : E → ℚ)
    (pos : ∀ i, 0 < weight i) (normal : ∑ i, weight i = 1)
    (tight : ∑ e ∈ cut, cap e = 1) (meets : ∀ i, (cut ∩ J i).Nonempty)
    (dominated : ∀ e ∈ cut, ∑ i, (if e ∈ J i then weight i else 0) ≤ cap e) :
    (∀ i, (cut ∩ J i).card = 1) ∧
      ∀ e ∈ cut, ∑ i, (if e ∈ J i then weight i else 0) = cap e := by
  classical
  let m (e : E) := ∑ i, if e ∈ J i then weight i else 0
  have exchange : ∑ e ∈ cut, m e = ∑ i, weight i * ((cut ∩ J i).card : ℚ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have low (i : I) : (1 : ℚ) ≤ (cut ∩ J i).card := by
    exact_mod_cast Finset.card_pos.mpr (meets i)
  have lower : 1 ≤ ∑ e ∈ cut, m e := by
    rw [exchange, ← normal]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (low i) (pos i).le
  have upper : ∑ e ∈ cut, m e ≤ 1 := by
    rw [← tight]
    exact Finset.sum_le_sum dominated
  have exactSum := le_antisymm upper lower
  constructor
  · intro i
    have nonneg (k : I) : 0 ≤ weight k * (((cut ∩ J k).card : ℚ) - 1) :=
      mul_nonneg (pos k).le (sub_nonneg.mpr (low k))
    have hz : ∑ k, weight k * (((cut ∩ J k).card : ℚ) - 1) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← exchange, exactSum, normal, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nonneg k).mp hz i (Finset.mem_univ i)
    have hcard := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (pos i).ne')
    exact_mod_cast hcard
  · intro e he
    have hz : ∑ e ∈ cut, (cap e - m e) = 0 := by
      rw [Finset.sum_sub_distrib, tight, exactSum, sub_self]
    exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun e he => sub_nonneg.mpr (dominated e he)).mp hz e he)).symm

/-- Gluing across the cut preserves the incident edge set on either side. -/
private theorem glued_filter_eq {E : Type*} [DecidableEq E] {F G A B : Finset E}
    (hB : B ⊆ G) (agree : ∀ e ∈ F ∩ G, e ∈ A ↔ e ∈ B)
    (p : E → Prop) [DecidablePred p] (hp : ∀ e, p e → e ∈ F) :
    (A ∪ B).filter p = A.filter p := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨?_, fun h => ⟨Or.inl h.1, h.2⟩⟩
  rintro ⟨he | he, h⟩
  · exact ⟨he, h⟩
  · exact ⟨(agree e (Finset.mem_inter.mpr ⟨hp e h, hB he⟩)).mpr he, h⟩

/-- The expected edge loads of the union agree with the corresponding
original family's loads, including on the shared edges. -/
private theorem glued_edge_load {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq E]
    (weight : I → J → ℚ) (a : I → ℚ)
    (A : I → Finset E) (B : J → Finset E) (F G : Finset E)
    (hB : ∀ j, B j ⊆ G) (marginal : ∀ i, ∑ j, weight i j = a i)
    (agree : ∀ i j, weight i j ≠ 0 → ∀ e ∈ F ∩ G, e ∈ A i ↔ e ∈ B j)
    (e : E) (he : e ∈ F) :
    ∑ i, ∑ j, (if e ∈ A i ∪ B j then weight i j else 0) =
      ∑ i, (if e ∈ A i then a i else 0) := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, if e ∈ A i then weight i j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hw : weight i j = 0
      · simp [hw]
      have hmem : e ∈ A i ∪ B j ↔ e ∈ A i := by
        rw [Finset.mem_union]
        exact ⟨fun h => h.elim id
          (fun h => (agree i j hw e (Finset.mem_inter.mpr ⟨he, hB j h⟩)).mpr h), Or.inl⟩
      simp only [hmem]
    _ = _ := by by_cases h : e ∈ A i <;> simp [h, marginal]

/-- Pair the two families by their shared edge, giving mismatched pairs zero weight.
The union then has precisely the prescribed probability marginals for the
edges on each side. -/
private theorem couple_join_unions {I J E : Type*} [Fintype I] [Fintype J] [DecidableEq E]
    (A : I → Finset E) (B : J → Finset E) (F G : Finset E)
    (a : I → ℚ) (b : J → ℚ) (left : I → E) (right : J → E) (mass : E → ℚ)
    (apos : ∀ i, 0 < a i) (bpos : ∀ j, 0 < b j) (normal : ∑ i, a i = 1)
    (hA : ∀ i, A i ⊆ F) (hB : ∀ j, B j ⊆ G)
    (al : ∀ i, (F ∩ G) ∩ A i = {left i})
    (br : ∀ j, (F ∩ G) ∩ B j = {right j})
    (amass : ∀ e, ∑ i ∈ Finset.univ.filter (fun i => left i = e), a i = mass e)
    (bmass : ∀ e, ∑ j ∈ Finset.univ.filter (fun j => right j = e), b j = mass e) :
    ∃ c : I → J → ℚ, (∀ i j, 0 ≤ c i j) ∧ (∑ i, ∑ j, c i j) = 1 ∧
      (∀ i j, c i j ≠ 0 → ∀ e ∈ F ∩ G, e ∈ A i ↔ e ∈ B j) ∧
      (∀ e ∈ F, ∑ i, ∑ j, (if e ∈ A i ∪ B j then c i j else 0) =
        ∑ i, if e ∈ A i then a i else 0) ∧
      (∀ e ∈ G, ∑ i, ∑ j, (if e ∈ A i ∪ B j then c i j else 0) =
        ∑ j, if e ∈ B j then b j else 0) := by
  classical
  obtain ⟨c, nonneg, paired, ml, mr⟩ := couple_on_tight_cut a b left right mass
    apos bpos amass bmass
  have agree (i j) (h : c i j ≠ 0) (e) (he : e ∈ F ∩ G) :
      e ∈ A i ↔ e ∈ B j := by
    have hh := paired i j h
    have hs : (F ∩ G) ∩ A i = (F ∩ G) ∩ B j := by rw [al, br, hh]
    have hm := Finset.ext_iff.mp hs e
    have ⟨hf, hg⟩ := Finset.mem_inter.mp he
    simpa [hf, hg] using hm
  refine ⟨c, nonneg, by simp only [ml, normal], agree, ?_, ?_⟩
  · intro e he
    exact glued_edge_load c a A B F G hB ml agree e he
  · intro e he
    rw [Finset.sum_comm]
    simpa only [Finset.union_comm] using glued_edge_load (fun j i => c i j) b B A G F
      hA mr (fun j i h e he => (agree i j h e (by simpa only [Finset.inter_comm] using he)).symm)
      e he

/-- A terminal in a contracted graph represents an odd number of old
terminals in its vertex fiber. -/
private theorem contracted_terminal_parity {V W : Type*} [Fintype V] [DecidableEq W]
    (f : V → W) (terminal : V → ℕ) (U : Finset W) :
    (∑ w ∈ U, (∑ v ∈ Finset.univ.filter (fun v => f v = w), terminal v) % 2) % 2 =
      (∑ v ∈ Finset.univ.filter (fun v => f v ∈ U), terminal v) % 2 := by
  rw [← Finset.sum_nat_mod]
  congr 1
  exact Finset.sum_fiberwise_eq_sum_filter _ _ _ _

/-- An odd terminal cut in a contracted graph lifts to an odd terminal cut
with the same edge indices and capacity in the original graph. -/
private theorem odd_cut_feasible_after_contraction {V W : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq W]
    (ends : E → Sym2 V) (F : Finset E) (f : V → W)
    (terminal : V → ℕ) (cap : E → ℚ)
    (feasible : ∀ U : Finset V, (∑ v ∈ U, terminal v) % 2 = 1 →
      1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), cap e)
    (U : Finset W)
    (oddCut : (∑ w ∈ U, (∑ v ∈ Finset.univ.filter (fun v => f v = w), terminal v) % 2)
      % 2 = 1) :
    1 ≤ ∑ e ∈ (F.filter (fun e => ¬ ((ends e).map f).IsDiag)).filter
        (fun e => crosses U ((ends e).map f)), cap e := by
  classical
  let S := Finset.univ.filter (fun v => f v ∈ U)
  have parity : (∑ v ∈ S, terminal v) % 2 = 1 := by
    rwa [contracted_terminal_parity] at oddCut
  have edges :
      (F.filter (fun e => ¬ ((ends e).map f).IsDiag)).filter
        (fun e => crosses U ((ends e).map f)) = F.filter (fun e => crosses S (ends e)) := by
    ext e
    simp only [Finset.mem_filter, and_assoc]
    apply and_congr_right
    intro _
    generalize ends e = z
    induction z using Sym2.ind with
    | h a b =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, crosses_mk, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h : f a = f b
      · simp [h]
      · simp [h]
  rw [edges]
  exact feasible S parity

/-- A direction tangent to the tight rows can be followed a positive
distance in both directions while preserving every finite inequality. -/
private theorem finite_row_perturbation {K : Type*} (rows : Finset K)
    (slack slope : K → ℚ) (feasible : ∀ k ∈ rows, 0 ≤ slack k)
    (tangent : ∀ k ∈ rows, slack k = 0 → slope k = 0) :
    ∃ eps : ℚ, 0 < eps ∧ ∀ k ∈ rows, eps * |slope k| ≤ slack k := by
  classical
  induction rows using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert k rows hk ih =>
    obtain ⟨eps, heps, hb⟩ := ih
      (fun l hl => feasible l (Finset.mem_insert_of_mem hl))
      (fun l hl => tangent l (Finset.mem_insert_of_mem hl))
    by_cases hz : slack k = 0
    · refine ⟨eps, heps, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [tangent l (Finset.mem_insert_self _ _) hz, hz]
      · exact hb l hl
    have hs : 0 < slack k := lt_of_le_of_ne (feasible k (Finset.mem_insert_self _ _)) (Ne.symm hz)
    have hd : 0 < |slope k| + 1 := by positivity
    let d := slack k / (|slope k| + 1)
    have hdp : 0 < d := div_pos hs hd
    refine ⟨min eps d, lt_min heps hdp, ?_⟩
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · calc
        min eps d * |slope l| ≤ d * |slope l| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ ≤ d * (|slope l| + 1) := mul_le_mul_of_nonneg_left (by linarith) hdp.le
        _ = slack l := div_mul_cancel₀ _ hd.ne'
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hb l hl)

/-- A finite system of rational linear inequalities cannot have an extreme
point admitting a nonzero direction that vanishes on all its tight rows. -/
private theorem split_feasible_point {K E : Type*} [Fintype E] (rows : Finset K)
    (coeff : K → E → ℚ) (bound : K → ℚ) (x d : E → ℚ)
    (feasible : ∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * x e)
    (tangent : ∀ k ∈ rows, (∑ e, coeff k e * x e) = bound k →
      ∑ e, coeff k e * d e = 0)
    (nonzero : d ≠ 0) :
    ∃ y z : E → ℚ, y ≠ z ∧ (∀ e, x e = (y e + z e) / 2) ∧
      ∀ k ∈ rows, bound k ≤ (∑ e, coeff k e * y e) ∧
        bound k ≤ (∑ e, coeff k e * z e) := by
  let slack (k : K) := (∑ e, coeff k e * x e) - bound k
  let slope (k : K) := ∑ e, coeff k e * d e
  obtain ⟨eps, heps, hbound⟩ := finite_row_perturbation rows slack slope
    (fun k hk => sub_nonneg.mpr (feasible k hk))
    (fun k hk h => tangent k hk (sub_eq_zero.mp h))
  refine ⟨fun e => x e + eps * d e, fun e => x e - eps * d e, ?_, ?_, ?_⟩
  · intro he
    apply nonzero
    funext e
    have hh := congrFun he e
    change x e + eps * d e = x e - eps * d e at hh
    have hzero : eps * d e = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left heps.ne'
  · intro e
    ring
  · intro k hk
    have up := (mul_le_mul_of_nonneg_left (le_abs_self (slope k)) heps.le).trans (hbound k hk)
    have dn := (mul_le_mul_of_nonneg_left (neg_le_abs (slope k)) heps.le).trans (hbound k hk)
    constructor
    · simp only [mul_add, Finset.sum_add_distrib, mul_left_comm (coeff k _), ← Finset.mul_sum]
      dsimp [slack, slope] at dn
      linarith
    · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (coeff k _), ← Finset.mul_sum]
      dsimp [slack, slope] at up
      linarith

private noncomputable def activeLinearMap {E K : Type*}
    (free : Finset E) (active : Finset K) (coeff : K → E → ℚ) :
    (free → ℚ) →ₗ[ℚ] (active → ℚ) :=
  LinearMap.pi fun k => ∑ e : free, coeff k.val e.val • LinearMap.proj e

private theorem supported_direction_of_not_injective {E K : Type*} [Fintype E]
    [DecidableEq E] (free : Finset E) (active : Finset K) (coeff : K → E → ℚ)
    (hn : ¬ Function.Injective (activeLinearMap free active coeff)) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e ∉ free, d e = 0) ∧
      ∀ k ∈ active, ∑ e, coeff k e * d e = 0 := by
  classical
  let L := activeLinearMap free active coeff
  obtain ⟨x, y, heq, hne⟩ := Function.not_injective_iff.mp hn
  let v : free → ℚ := x - y
  have hv : L v = 0 := by simp [v, L, heq]
  let d (e : E) : ℚ := if he : e ∈ free then v ⟨e, he⟩ else 0
  refine ⟨d, ?_, fun e he => by simp [d, he], ?_⟩
  · intro hd
    apply hne
    funext e
    have hh := congrFun hd e.val
    simpa [d, e.property, v, sub_eq_zero] using hh
  · intro k hk
    have hh := congrFun hv (⟨k, hk⟩ : active)
    have hh' : (∑ e : free, coeff k e.val * v e) = 0 := by
      simpa [L, activeLinearMap] using hh
    calc
      _ = ∑ e ∈ free, coeff k e * d e := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he => by simp [d, he])
      _ = ∑ e : free, coeff k e.val * v e := by
        rw [← Finset.sum_coe_sort free]
        apply Finset.sum_congr rfl
        intro e _
        simp [d, e.property]
      _ = 0 := hh'

/-- More free variables than active rows force a nonzero supported direction. -/
private theorem supported_direction_of_card_lt {E K : Type*} [Fintype E] [DecidableEq E]
    (free : Finset E) (active : Finset K) (coeff : K → E → ℚ)
    (hlt : active.card < free.card) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e ∉ free, d e = 0) ∧
      ∀ k ∈ active, ∑ e, coeff k e * d e = 0 := by
  apply supported_direction_of_not_injective free active coeff
  intro hi
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  exact (not_le_of_gt hlt) (by simpa [Module.finrank_pi] using hc)

/-- In equal dimensions, a nonzero relation among the active rows also
forces a nonzero supported direction. -/
private theorem supported_direction_of_row_relation {E K : Type*} [Fintype E] [DecidableEq E]
    (free : Finset E) (active : Finset K) (coeff : K → E → ℚ)
    (hcard : active.card = free.card) (relation : active → ℚ) (hr : relation ≠ 0)
    (annihilates : ∀ e : free, ∑ k : active, relation k * coeff k.val e.val = 0) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e ∉ free, d e = 0) ∧
      ∀ k ∈ active, ∑ e, coeff k e * d e = 0 := by
  classical
  apply supported_direction_of_not_injective free active coeff
  let L := activeLinearMap free active coeff
  intro hi
  have dim : Module.finrank ℚ (free → ℚ) = Module.finrank ℚ (active → ℚ) := by
    simpa [Module.finrank_pi] using hcard.symm
  have surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi
  obtain ⟨k, hk⟩ : ∃ k, relation k ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  obtain ⟨v, hv⟩ := surj (Pi.single k 1)
  have hz : (∑ j : active, relation j * L v j) = 0 := by
    simp only [L, activeLinearMap, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    simp_rw [← mul_assoc, ← Finset.sum_mul, annihilates e, zero_mul]
  rw [hv] at hz
  have hsum : (∑ j : active, relation j * (Pi.single k (1 : ℚ) : active → ℚ) j) = relation k := by
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  exact hk (hsum.symm.trans hz)

/-- If active vertices each touch at least two free edges, and each free edge
touches at most two active vertices, either there are more free edges than
active vertices or all those incidence bounds are equalities. -/
private theorem free_incidence_count {V E : Type*} (active : Finset V) (free : Finset E)
    (inc : V → E → Prop) [∀ v e, Decidable (inc v e)]
    (atLeast : ∀ v ∈ active, 2 ≤ (free.filter (inc v)).card)
    (atMost : ∀ e ∈ free, (active.filter (fun v => inc v e)).card ≤ 2) :
    active.card < free.card ∨
      active.card = free.card ∧ (∀ v ∈ active, (free.filter (inc v)).card = 2) ∧
      ∀ e ∈ free, (active.filter (fun v => inc v e)).card = 2 := by
  have counts : ∑ v ∈ active, (free.filter (inc v)).card =
      ∑ e ∈ free, (active.filter (fun v => inc v e)).card := by
    calc
      _ = ∑ v ∈ active, ∑ e ∈ free, (if inc v e then 1 else 0 : ℕ) :=
        Finset.sum_congr rfl fun v _ => (Finset.sum_boole (R := ℕ) (inc v) free).symm
      _ = ∑ e ∈ free, ∑ v ∈ active, (if inc v e then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun e _ =>
        Finset.sum_boole (R := ℕ) (fun v => inc v e) active
  have low : 2 * active.card ≤ ∑ v ∈ active, (free.filter (inc v)).card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := active) atLeast
  have high : ∑ e ∈ free, (active.filter (fun v => inc v e)).card ≤ 2 * free.card := by
    simpa [mul_comm] using Finset.sum_le_sum (s := free) atMost
  by_cases hlt : active.card < free.card
  · exact Or.inl hlt
  right
  have hleft : ∑ v ∈ active, (free.filter (inc v)).card = ∑ _v ∈ active, 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    omega
  have hright : ∑ e ∈ free, (active.filter (fun v => inc v e)).card = ∑ _e ∈ free, 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    omega
  refine ⟨by omega, fun v hv => ((Finset.sum_eq_sum_iff_of_le atLeast).mp hleft.symm v hv).symm, ?_⟩
  exact
    (Finset.sum_eq_sum_iff_of_le atMost).mp hright

/-- Move as far as the affine inequalities permit in one direction. The
first newly tight row is found by minimizing slack over decreasing rows. -/
private theorem first_tight_row {K : Type*} (rows : Finset K)
    (slack slope : K → ℚ) (feasible : ∀ k ∈ rows, 0 ≤ slack k)
    (tangent : ∀ k ∈ rows, slack k = 0 → slope k = 0)
    (decreasing : ∃ k ∈ rows, slope k < 0) :
    ∃ t : ℚ, 0 < t ∧ (∀ k ∈ rows, 0 ≤ slack k + t * slope k) ∧
      ∃ k ∈ rows, 0 < slack k ∧ slack k + t * slope k = 0 := by
  classical
  let falling := rows.filter fun k => slope k < 0
  let step (k : K) := slack k / (-slope k)
  have nonempty : falling.Nonempty := by
    obtain ⟨k, hk, hs⟩ := decreasing
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hs⟩⟩
  obtain ⟨m, hm, least⟩ := Finset.exists_min_image falling step nonempty
  have ⟨hmrows, hmslope⟩ := Finset.mem_filter.mp hm
  have hmpos : 0 < slack m := by
    refine lt_of_le_of_ne (feasible m hmrows) fun he => ?_
    have hz := tangent m hmrows he.symm
    linarith
  have ratio (k : K) (hk : slope k < 0) : step k * (-slope k) = slack k :=
    div_mul_cancel₀ _ (by linarith)
  have ht : 0 < step m := div_pos hmpos (by linarith)
  refine ⟨step m, ht, ?_, m, hmrows, hmpos, ?_⟩
  · intro k hk
    by_cases h : slope k < 0
    · have hmin := least k (Finset.mem_filter.mpr ⟨hk, h⟩)
      have hh := mul_le_mul_of_nonneg_right hmin (show 0 ≤ -slope k by linarith)
      rw [ratio k h] at hh
      linarith
    · exact add_nonneg (feasible k hk) (mul_nonneg ht.le (le_of_not_gt h))
  · have hh := ratio m hmslope
    linarith

/-- A two-sided nonzero direction in a bounded system produces two feasible
points with strictly larger tight-row sets and reconstructs the old point. -/
private theorem split_at_new_tight_rows {K E : Type*} [Fintype E] (rows : Finset K)
    (coeff : K → E → ℚ) (bound : K → ℚ) (x d : E → ℚ)
    (feasible : ∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * x e)
    (tangent : ∀ k ∈ rows, (∑ e, coeff k e * x e) = bound k →
      ∑ e, coeff k e * d e = 0)
    (falling : ∃ k ∈ rows, (∑ e, coeff k e * d e) < 0)
    (rising : ∃ k ∈ rows, 0 < (∑ e, coeff k e * d e)) :
    ∃ (a b : ℚ) (y z : E → ℚ), 0 < a ∧ 0 < b ∧ a + b = 1 ∧
      (∀ e, x e = a * y e + b * z e) ∧
      ∀ p ∈ ({y, z} : Set (E → ℚ)),
        (∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * p e) ∧
        rows.filter (fun k => (∑ e, coeff k e * x e) = bound k) ⊂
          rows.filter (fun k => (∑ e, coeff k e * p e) = bound k) := by
  classical
  let slack (k : K) := (∑ e, coeff k e * x e) - bound k
  let slope (k : K) := ∑ e, coeff k e * d e
  have hs (k) (hk : k ∈ rows) : 0 ≤ slack k := sub_nonneg.mpr (feasible k hk)
  have ht (k) (hk : k ∈ rows) (h : slack k = 0) : slope k = 0 :=
    tangent k hk (sub_eq_zero.mp h)
  obtain ⟨t, htp, htf, kt, hkt, hktp, hkte⟩ :=
    first_tight_row rows slack slope hs ht falling
  obtain ⟨u, hup, huf, ku, hku, hkup, hkue⟩ :=
    first_tight_row rows slack (fun k => -slope k) hs
      (fun k hk h => by simp [ht k hk h]) (by simpa only [Left.neg_neg_iff] using rising)
  let point (r : ℚ) (e : E) := x e + r * d e
  have value (r : ℚ) (k : K) :
      (∑ e, coeff k e * point r e) - bound k = slack k + r * slope k := by
    simp only [point, slack, slope, mul_add, Finset.sum_add_distrib,
      mul_left_comm (coeff k _), ← Finset.mul_sum]
    ring
  have endpoint (r : ℚ) (hf : ∀ k ∈ rows, 0 ≤ slack k + r * slope k)
      (k : K) (hk : k ∈ rows) (hp : 0 < slack k) (he : slack k + r * slope k = 0) :
      (∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * point r e) ∧
      rows.filter (fun k => (∑ e, coeff k e * x e) = bound k) ⊂
        rows.filter (fun k => (∑ e, coeff k e * point r e) = bound k) := by
    refine ⟨fun l hl => sub_nonneg.mp ((value r l).symm ▸ hf l hl), ?_⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨hl, hz⟩ := Finset.mem_filter.mp hl
      refine Finset.mem_filter.mpr ⟨hl, sub_eq_zero.mp ?_⟩
      have hh : slack l = 0 := sub_eq_zero.mpr hz
      simp [value, hh, ht l hl hh]
    · intro hh
      have hnew : k ∈ rows.filter (fun l => (∑ e, coeff l e * point r e) = bound l) :=
        Finset.mem_filter.mpr ⟨hk, sub_eq_zero.mp ((value r k).trans he)⟩
      have hold : k ∈ rows.filter (fun l => (∑ e, coeff l e * x e) = bound l) := hh.symm ▸ hnew
      exact hp.ne' (sub_eq_zero.mpr (Finset.mem_filter.mp hold).2)
  have hp : 0 < t + u := add_pos htp hup
  refine ⟨u / (t + u), t / (t + u), point t, point (-u), div_pos hup hp,
    div_pos htp hp, ?_, ?_, ?_⟩
  · rw [← add_div, add_comm u t, div_self hp.ne']
  · intro e
    dsimp [point]
    field_simp
    ring
  · intro p hp'
    rcases hp' with (rfl | rfl | hfalse)
    · exact endpoint t htf kt hkt hktp hkte
    · exact endpoint (-u) (fun k hk => by simpa only [neg_mul, mul_neg] using huf k hk)
        ku hku hkup (by simpa only [neg_mul, mul_neg] using hkue)

/-- If every feasible point outside the generating set has a two-sided
direction along its tight rows, the generating set spans all feasible points
by finite rational convex combinations. -/
private theorem mem_convexHull_of_tight_row_directions {K E : Type*} [Fintype E]
    (rows : Finset K) (coeff : K → E → ℚ) (bound : K → ℚ)
    (generators : Set (E → ℚ))
    (direction : ∀ x : E → ℚ, (∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * x e) →
      x ∉ generators → ∃ d : E → ℚ,
        (∀ k ∈ rows, (∑ e, coeff k e * x e) = bound k → ∑ e, coeff k e * d e = 0) ∧
        (∃ k ∈ rows, (∑ e, coeff k e * d e) < 0) ∧
        (∃ k ∈ rows, 0 < (∑ e, coeff k e * d e))) :
    ∀ x : E → ℚ, (∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * x e) →
      x ∈ convexHull ℚ generators := by
  classical
  let tight (x : E → ℚ) := rows.filter fun k => (∑ e, coeff k e * x e) = bound k
  let remaining (x : E → ℚ) := rows.card - (tight x).card
  have decrease {x y : E → ℚ} (h : tight x ⊂ tight y) : remaining y < remaining x := by
    have hl := Finset.card_lt_card h
    have hb := Finset.card_le_card (Finset.filter_subset _ rows :
      tight y ⊆ rows)
    change (tight y).card ≤ rows.card at hb
    dsimp [remaining]
    omega
  have aux (n : ℕ) : ∀ x : E → ℚ, remaining x = n →
      (∀ k ∈ rows, bound k ≤ ∑ e, coeff k e * x e) → x ∈ convexHull ℚ generators := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx feasible
      by_cases hg : x ∈ generators
      · exact subset_convexHull ℚ generators hg
      obtain ⟨d, ht, hl, hr⟩ := direction x feasible hg
      obtain ⟨a, b, y, z, ha, hb, hab, combine, endpoints⟩ :=
        split_at_new_tight_rows rows coeff bound x d feasible ht hl hr
      have hy := endpoints y (by simp)
      have hz := endpoints z (by simp)
      have hY := ih (remaining y) (hx ▸ decrease hy.2) y rfl hy.1
      have hZ := ih (remaining z) (hx ▸ decrease hz.2) z rfl hz.1
      have hmem := convex_convexHull ℚ generators hY hZ ha.le hb.le hab
      convert hmem using 1
      funext e
      exact combine e
  intro x hx
  exact aux (remaining x) x rfl hx

/-- Keep only positive coefficients in the finite rational decomposition. -/
private theorem positive_convex_family {E : Type*} {S : Set (E → ℚ)} {x : E → ℚ}
    (hx : x ∈ convexHull ℚ S) :
    ∃ (I : Type) (_ : Fintype I) (w : I → ℚ) (p : I → E → ℚ),
      (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, p i ∈ S) ∧
        ∀ e, (∑ i, w i * p i e) = x e := by
  classical
  obtain ⟨I, fintype, w, p, nonneg, normal, hp, hx⟩ :=
    mem_convexHull_iff_exists_fintype.mp hx
  let support := Finset.univ.filter fun i => 0 < w i
  have zero_outside (i : I) (hi : i ∉ support) : w i = 0 := by
    have h := fun hpos : 0 < w i => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
    exact le_antisymm (le_of_not_gt h) (nonneg i)
  refine ⟨support, inferInstance, fun i => w i.val, fun i => p i.val, ?_, ?_,
    fun i => hp i.val, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp i.property).2
  · rw [Finset.sum_coe_sort, Finset.sum_subset (Finset.subset_univ support)
      (fun i _ hi => zero_outside i hi)]
    exact normal
  · intro e
    calc
      _ = ∑ i ∈ support, w i * p i e :=
        Finset.sum_coe_sort support (fun i => w i * p i e)
      _ = ∑ i, w i * p i e :=
        Finset.sum_subset (Finset.subset_univ support)
          (fun i _ hi => by rw [zero_outside i hi, zero_mul])
      _ = x e := by simpa using congrFun hx e

/-- A tight vertex incident to a fractional edge cannot also touch a
unit-capacity edge. -/
private theorem fractional_neighbor_excludes_unit {E : Type*} [DecidableEq E]
    (incident : Finset E) (x : E → ℚ) (nonneg : ∀ e ∈ incident, 0 ≤ x e)
    (tight : ∑ e ∈ incident, x e = 1) {f : E} (hf : f ∈ incident)
    (hfp : 0 < x f) (hfl : x f < 1) :
    ∀ e ∈ incident, x e ≠ 1 := by
  intro e he hunit
  have hne : f ≠ e := fun h => by rw [h, hunit] at hfl; exact (lt_irrefl _ hfl)
  have he' : e ∈ incident.erase f := Finset.mem_erase.mpr ⟨hne.symm, he⟩
  have hl : x e ≤ ∑ j ∈ incident.erase f, x j :=
    Finset.single_le_sum (fun j hj => nonneg j (Finset.mem_of_mem_erase hj)) he'
  have hs := Finset.sum_erase_add _ x hf
  linarith

/-- A closed set of tight terminals that touch fractional edges has even
cardinality. Every crossing edge must have zero capacity, so an odd
cardinality would contradict the cut inequality. -/
private theorem even_closed_fractional_component {V : Type} {E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) (x : E → ℚ) (terminal : V → Prop)
    [DecidablePred terminal] (U : Finset V)
    (bounds : ∀ e ∈ F, 0 ≤ x e ∧ x e ≤ 1)
    (feasible : ∀ S : Finset V, Odd (S.filter terminal).card →
      1 ≤ ∑ e ∈ F.filter (fun e => crosses S (ends e)), x e)
    (allTerminal : ∀ v ∈ U, terminal v)
    (tight : ∀ v ∈ U, (∑ e ∈ F.filter (fun e => v ∈ ends e), x e) = 1)
    (touches : ∀ v ∈ U, ∃ e ∈ F.filter (fun e => v ∈ ends e), 0 < x e ∧ x e < 1)
    (closed : ∀ e ∈ F, 0 < x e → x e < 1 → ¬ crosses U (ends e)) :
    Even U.card := by
  classical
  have zero (e : E) (he : e ∈ F.filter (fun e => crosses U (ends e))) : x e = 0 := by
    obtain ⟨heF, hecut⟩ := Finset.mem_filter.mp he
    have inside : ∃ v ∈ U, v ∈ ends e := by
      generalize ends e = s at hecut ⊢
      induction s using Sym2.ind with
      | h a b =>
        rcases crosses_mk.mp hecut with h | h
        · exact ⟨a, h.1, Sym2.mem_mk_left _ _⟩
        · exact ⟨b, h.1, Sym2.mem_mk_right _ _⟩
    obtain ⟨v, hv, hve⟩ := inside
    obtain ⟨f, hf, hfp, hfl⟩ := touches v hv
    have hunit := fractional_neighbor_excludes_unit (F.filter (fun e => v ∈ ends e)) x
      (fun j hj => (bounds j (Finset.mem_filter.mp hj).1).1) (tight v hv) hf hfp hfl
      e (Finset.mem_filter.mpr ⟨heF, hve⟩)
    by_contra hn
    obtain ⟨hle, hge⟩ := bounds e heF
    exact closed e heF (lt_of_le_of_ne hle (fun hz => hn hz.symm)) (lt_of_le_of_ne hge hunit) hecut
  by_contra hU
  have hodd : Odd U.card := Nat.not_even_iff_odd.mp hU
  have hf : U.filter terminal = U := Finset.filter_eq_self.mpr allTerminal
  have hh := feasible U (by rwa [hf])
  have hz : (∑ e ∈ F.filter (fun e => crosses U (ends e)), x e) = 0 :=
    Finset.sum_eq_zero zero
  linarith

/-- A nonzero vertex sign assignment that cancels at each free edge gives
a perturbation in the equal-cardinality case. Signs may vanish outside a
single bipartite component. -/
private theorem signed_incidence_direction {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (free : Finset E) (active : Finset V) (ends : E → Sym2 V)
    (hcard : active.card = free.card) (sign : active → ℚ) (hne : sign ≠ 0)
    (endpointSign : ∀ e ∈ free, ∃ a b : active, a ≠ b ∧ ends e = s(a.val, b.val) ∧
      sign a + sign b = 0) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e ∉ free, d e = 0) ∧
      ∀ v ∈ active, ∑ e, (if v ∈ ends e then 1 else 0 : ℚ) * d e = 0 := by
  classical
  apply supported_direction_of_row_relation free active
    (fun v e => if v ∈ ends e then 1 else 0) hcard sign hne
  intro e
  obtain ⟨a, b, hab, hend, hsign⟩ := endpointSign e.val e.property
  have split (v : active) :
      sign v * (if v.val ∈ ends e.val then 1 else 0 : ℚ) =
        (if v = a then sign v else 0) + (if v = b then sign v else 0) := by
    have ha : v.val = a.val ↔ v = a := Subtype.ext_iff.symm
    have hb : v.val = b.val ↔ v = b := Subtype.ext_iff.symm
    by_cases h : v = a
    · simp [hend, Sym2.mem_iff, h, hab]
    · by_cases h' : v = b <;> simp [hend, Sym2.mem_iff, ha, hb, h, h', Ne.symm hab]
  simp_rw [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hsign

/-- Parallel fractional edges already give a direction, independently of
the other incidences of their endpoints. -/
private theorem parallel_incidence_direction {V E : Type*}
    [Fintype E] [DecidableEq E] [DecidableEq V]
    (free : Finset E) (ends : E → Sym2 V) {a b : E} (ha : a ∈ free) (hb : b ∈ free)
    (hne : a ≠ b) (same : ends a = ends b) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e ∉ free, d e = 0) ∧
      ∀ v, ∑ e, (if v ∈ ends e then 1 else 0 : ℚ) * d e = 0 := by
  let d (e : E) : ℚ := (if e = a then 1 else 0) - (if e = b then 1 else 0)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun h a
    norm_num [d, hne] at hh
  · intro e he
    have nea : e ≠ a := fun h => he (h.symm ▸ ha)
    have neb : e ≠ b := fun h => he (h.symm ▸ hb)
    simp [d, nea, neb]
  · intro v
    simp only [d, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, same, sub_self]

/-- On an even cyclic index set, neighboring indices have opposite signs. -/
private theorem even_cycle_sign {n : ℕ} (even : Even n) (a b : Fin n)
    (adj : (SimpleGraph.cycleGraph n).Adj a b) :
    (if Even a.val then (1 : ℚ) else -1) + (if Even b.val then (1 : ℚ) else -1) = 0 := by
  rw [SimpleGraph.cycleGraph_adj'] at adj
  have parity (u v : Fin n) (h : (u - v).val = 1) : u.val % 2 ≠ v.val % 2 := by
    rw [Fin.val_sub] at h
    have hh := congrArg (fun k : ℕ => k % 2) h
    change ((n - v.val + u.val) % n) % 2 = 1 % 2 at hh
    rw [Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp even)] at hh
    have hn := Nat.even_iff.mp even
    have hv := v.isLt
    omega
  have hp : a.val % 2 ≠ b.val % 2 := adj.elim (parity a b) fun h => (parity b a h).symm
  simp only [Nat.even_iff]
  split <;> split <;> norm_num at * <;> omega

/-- A cycle embedded in a graph of degree at most two uses all neighbors of
every vertex in its image. -/
private theorem cycle_embedding_neighbor_lift {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (f : (SimpleGraph.cycleGraph (n + 3)) →g G)
    (inj : Function.Injective f)
    (degree : ∀ i, G.degree (f i) ≤ 2) {i : Fin (n + 3)} {v : V}
    (adj : G.Adj (f i) v) :
    ∃ j, (SimpleGraph.cycleGraph (n + 3)).Adj i j ∧ f j = v := by
  classical
  let C := SimpleGraph.cycleGraph (n + 3)
  let emb : Fin (n + 3) ↪ V := ⟨f, inj⟩
  have sub : (C.neighborFinset i).map emb ⊆ G.neighborFinset (f i) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hw
    change f j ∈ G.neighborFinset (f i)
    simpa only [SimpleGraph.mem_neighborFinset] using f.map_adj
      (show C.Adj i j by simpa only [SimpleGraph.mem_neighborFinset] using hj)
  have eq : (C.neighborFinset i).map emb = G.neighborFinset (f i) := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_map, ← SimpleGraph.degree, ← SimpleGraph.degree]
    rw [SimpleGraph.cycleGraph_degree_three_le]
    exact degree i
  have hw : v ∈ (C.neighborFinset i).map emb := by
    rw [eq]
    simpa only [SimpleGraph.mem_neighborFinset] using adj
  obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hw
  exact ⟨j, by simpa only [SimpleGraph.mem_neighborFinset] using hj, he⟩

/-- Extend alternating signs around an embedded even cycle by zero off its
image. At degree at most two, every graph edge has opposite endpoint signs. -/
private theorem signs_of_even_cycle_embedding {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (f : (SimpleGraph.cycleGraph (n + 3)) →g G)
    (inj : Function.Injective f)
    (even : Even (n + 3)) (degree : ∀ i, G.degree (f i) ≤ 2) :
    ∃ sign : V → ℚ, sign ≠ 0 ∧ ∀ u v, G.Adj u v → sign u + sign v = 0 := by
  classical
  let sign (v : V) : ℚ := if h : ∃ i, f i = v then
    (if Even (Classical.choose h).val then 1 else -1) else 0
  have at_image (i : Fin (n + 3)) :
      sign (f i) = if Even i.val then 1 else -1 := by
    let h : ∃ j, f j = f i := ⟨i, rfl⟩
    dsimp only [sign]
    rw [dif_pos h, inj (Classical.choose_spec h)]
  refine ⟨sign, ?_, ?_⟩
  · intro h
    have hz := congrFun h (f 0)
    rw [at_image] at hz
    norm_num at hz
  · intro u v huv
    by_cases hu : ∃ i, f i = u
    · obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, hj, rfl⟩ := cycle_embedding_neighbor_lift f inj degree huv
      simpa only [at_image] using even_cycle_sign even i j hj
    · have hv : ¬∃ j, f j = v := by
        rintro ⟨j, rfl⟩
        obtain ⟨i, _, he⟩ := cycle_embedding_neighbor_lift f inj degree huv.symm
        exact hu ⟨i, he⟩
      simp [sign, hu, hv]

/-- A nonempty two-regular simple graph whose closed vertex sets are even
admits a nonzero sign assignment cancelling on all edges. -/
private theorem degree_two_signs {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (degree : ∀ v, G.degree v = 2)
    (evenClosed : ∀ U : Finset V, U.Nonempty →
      (∀ u ∈ U, ∀ v, G.Adj u v → v ∈ U) → Even U.card) :
    ∃ sign : V → ℚ, sign ≠ 0 ∧ ∀ u v, G.Adj u v → sign u + sign v = 0 := by
  classical
  have cycles : G.IsCycles := by
    intro v _
    simpa [← SimpleGraph.coe_neighborFinset] using degree v
  let v : V := Classical.choice inferInstance
  have neigh : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, ← SimpleGraph.degree, degree]
    decide
  obtain ⟨p, hp, _⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (v := v) (by simp) neigh
  let n := p.length - 3
  have length_eq : p.length = n + 3 := by
    have := hp.three_le_length
    dsimp [n]
    omega
  obtain ⟨f⟩ := (SimpleGraph.cycleGraph_isContained_iff (G := G)
    (n := n + 3) (by omega)).mpr ⟨v, p, hp, length_eq⟩
  let U := Finset.univ.image f
  have hU : U.Nonempty := ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hd : ∀ i, G.degree (f i) ≤ 2 := fun i => (degree _).le
  have closed (u) (hu : u ∈ U) (w) (huw : G.Adj u w) : w ∈ U := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, hj⟩ := cycle_embedding_neighbor_lift f.toHom f.injective hd huw
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have he := evenClosed U hU closed
  have hcard : U.card = n + 3 := by
    exact (Finset.card_image_of_injective Finset.univ f.injective).trans (by simp)
  exact signs_of_even_cycle_embedding f.toHom f.injective (hcard ▸ he) hd

/-- The simple graph obtained when free edges have distinct endpoint pairs.
Each active vertex has one neighbor per incident free edge. -/
private theorem simple_incidence_signs {V : Type} {E : Type*} [DecidableEq V]
    (free : Finset E) (active : Finset V) (ends : E → Sym2 V)
    (nonempty : active.Nonempty)
    (distinct : Set.InjOn ends (free : Set E))
    (endpoints : ∀ e ∈ free, ∃ a b : active, a ≠ b ∧ ends e = s(a.val, b.val))
    (two : ∀ v ∈ active, (free.filter (fun e => v ∈ ends e)).card = 2)
    (evenClosed : ∀ U : Finset V, U.Nonempty → U ⊆ active →
      (∀ e ∈ free, ¬ crosses U (ends e)) → Even U.card) :
    ∃ sign : active → ℚ, sign ≠ 0 ∧
      ∀ e ∈ free, ∃ a b : active, a ≠ b ∧ ends e = s(a.val, b.val) ∧ sign a + sign b = 0 := by
  classical
  let G : SimpleGraph active :=
    { Adj := fun a b => ∃ e ∈ free, ends e = s(a.val, b.val)
      symm := ⟨by rintro a b ⟨e, he, hs⟩; exact ⟨e, he, hs.trans Sym2.eq_swap⟩⟩
      loopless := ⟨by
        rintro a ⟨e, he, hs⟩
        obtain ⟨b, c, hn, hb⟩ := endpoints e he
        have hdiag : (ends e).IsDiag := by simp [hs]
        have hbc : b.val = c.val := by simpa [hb, Sym2.mk_isDiag_iff] using hdiag
        exact hn (Subtype.ext hbc)⟩ }
  let : Nonempty active := nonempty.to_subtype
  let : DecidableRel G.Adj := Classical.decRel _
  have degree (a : active) : G.degree a = 2 := by
    rw [SimpleGraph.degree, ← two a.val a.property]
    let edge (b : active) (hb : b ∈ G.neighborFinset a) : E :=
      Classical.choose ((G.mem_neighborFinset a b).mp hb)
    have edge_spec (b) (hb : b ∈ G.neighborFinset a) :
        edge b hb ∈ free ∧ ends (edge b hb) = s(a.val, b.val) :=
      Classical.choose_spec ((G.mem_neighborFinset a b).mp hb)
    refine Finset.card_bij edge (fun b hb => ?_) (fun b hb c hc he => ?_) (fun e he => ?_)
    · exact Finset.mem_filter.mpr ⟨(edge_spec b hb).1,
        (edge_spec b hb).2.symm ▸ Sym2.mem_mk_left _ _⟩
    · have hbc : s(a.val, b.val) = s(a.val, c.val) := by
        rw [← (edge_spec b hb).2, ← (edge_spec c hc).2, he]
      rcases (Sym2.mk_eq_mk_iff (p := (a.val, b.val)) (q := (a.val, c.val))).mp hbc with h | h
      · exact Subtype.ext (congrArg Prod.snd h)
      · exact Subtype.ext ((congrArg Prod.snd h).trans (congrArg Prod.fst h))
    · obtain ⟨hf, hi⟩ := Finset.mem_filter.mp he
      obtain ⟨b, c, _, hh⟩ := endpoints e hf
      rw [hh, Sym2.mem_iff] at hi
      have lift (z : active) (hz : ends e = s(a.val, z.val)) :
          ∃ b, ∃ hb : b ∈ G.neighborFinset a, edge b hb = e := by
        have hn := (G.mem_neighborFinset a z).mpr (show G.Adj a z from ⟨e, hf, hz⟩)
        exact ⟨z, hn, distinct (edge_spec z hn).1 hf ((edge_spec z hn).2.trans hz.symm)⟩
      rcases hi with h | h
      · exact lift c (by simpa only [h] using hh)
      · exact lift b ((hh.trans Sym2.eq_swap).trans (by rw [h]))
  have evenGraph (U : Finset active) (hn : U.Nonempty)
      (hc : ∀ u ∈ U, ∀ v, G.Adj u v → v ∈ U) : Even U.card := by
    let image := U.map ⟨Subtype.val, Subtype.val_injective⟩
    have him : image ⊆ active := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
      exact u.property
    have noCross (e) (he : e ∈ free) : ¬ crosses image (ends e) := by
      obtain ⟨a, b, _, h⟩ := endpoints e he
      have ha : a.val ∈ image ↔ a ∈ U := by simp [image]
      have hb : b.val ∈ image ↔ b ∈ U := by simp [image]
      rw [h, crosses_mk, ha, hb]
      rintro (⟨hau, hbu⟩ | ⟨hbu, hau⟩)
      · exact hbu (hc a hau b ⟨e, he, h⟩)
      · exact hau (hc b hbu a ⟨e, he, h.trans Sym2.eq_swap⟩)
    simpa [image] using evenClosed image hn.map him noCross
  obtain ⟨sign, hsign, cancel⟩ := degree_two_signs G degree evenGraph
  refine ⟨sign, hsign, fun e he => ?_⟩
  obtain ⟨a, b, hn, hh⟩ := endpoints e he
  exact ⟨a, b, hn, hh, cancel a b ⟨e, he, hh⟩⟩

/-- A nonintegral feasible capacity vector admits a nonzero direction
vanishing on all tight singleton terminal cuts. -/
private theorem fractional_support_direction {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (x : E → ℚ) (terminal : V → Prop)
    [DecidablePred terminal]
    (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag)
    (bounds : ∀ e ∈ F, 0 ≤ x e ∧ x e ≤ 1)
    (feasible : ∀ U : Finset V, Odd (U.filter terminal).card →
      1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), x e)
    (fractional : ∃ e ∈ F, 0 < x e ∧ x e < 1) :
    ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e, ¬ (e ∈ F ∧ 0 < x e ∧ x e < 1) → d e = 0) ∧
      ∀ v, terminal v → (∑ e ∈ F.filter (fun e => v ∈ ends e), x e) = 1 →
        ∑ e, (if v ∈ ends e then 1 else 0 : ℚ) * d e = 0 := by
  classical
  let free := F.filter fun e => 0 < x e ∧ x e < 1
  let incident (v : V) := F.filter (fun e => v ∈ ends e)
  let freeAt (v : V) := free.filter (fun e => v ∈ ends e)
  let active := Finset.univ.filter fun v =>
    terminal v ∧ (∑ e ∈ incident v, x e) = 1 ∧ (freeAt v).Nonempty
  have memFree (e) : e ∈ free ↔ e ∈ F ∧ 0 < x e ∧ x e < 1 :=
    Finset.mem_filter
  have memActive (v) : v ∈ active ↔
      terminal v ∧ (∑ e ∈ incident v, x e) = 1 ∧ (freeAt v).Nonempty := by
    simp [active]
  suffices H : ∃ d : E → ℚ, d ≠ 0 ∧ (∀ e ∉ free, d e = 0) ∧
      ∀ v ∈ active, ∑ e, (if v ∈ ends e then 1 else 0 : ℚ) * d e = 0 by
    obtain ⟨d, hn, supp, hv⟩ := H
    refine ⟨d, hn, fun e he => supp e (fun h => he ((memFree e).mp h)), ?_⟩
    intro v hterm ht
    by_cases h : (freeAt v).Nonempty
    · exact hv v ((memActive v).mpr ⟨hterm, ht, h⟩)
    · apply Finset.sum_eq_zero
      intro e _
      by_cases hi : v ∈ ends e
      · have he : e ∉ free := fun hf => h ⟨e, Finset.mem_filter.mpr ⟨hf, hi⟩⟩
        simp [supp e he]
      · simp [hi]
  have atLeast (v) (hv : v ∈ active) : 2 ≤ (freeAt v).card := by
    obtain ⟨_, ht, hn⟩ := (memActive v).mp hv
    by_contra! hsmall
    have hc : (freeAt v).card = 1 := by
      have hp := Finset.card_pos.mpr hn
      omega
    obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hc
    have hf' : f ∈ freeAt v := by simp [hf]
    obtain ⟨hff, hvf⟩ := Finset.mem_filter.mp hf'
    obtain ⟨hfF, hfp, hfl⟩ := (memFree f).mp hff
    have hfi : f ∈ incident v := Finset.mem_filter.mpr ⟨hfF, hvf⟩
    have hunit := fractional_neighbor_excludes_unit (incident v) x
      (fun e he => (bounds e (Finset.mem_filter.mp he).1).1) ht hfi hfp hfl
    have hsum : ∑ e ∈ incident v, x e = x f := by
      rw [← Finset.sum_singleton (f := x) (a := f)]
      symm
      apply Finset.sum_subset (Finset.singleton_subset_iff.mpr hfi)
      intro e he hne
      obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
      by_contra! hz
      have ⟨hp, hl⟩ := bounds e heF
      have hefree := (memFree e).mpr ⟨heF, lt_of_le_of_ne hp (fun h => hz h.symm),
        lt_of_le_of_ne hl (hunit e he)⟩
      exact hne (hf ▸ (Finset.mem_filter.mpr ⟨hefree, hve⟩ : e ∈ freeAt v))
    linarith
  have twoEndpoints (e) (he : e ∈ free) :
      ∃ a b : V, a ≠ b ∧ ends e = s(a, b) := by
    have hloop := loopless e ((memFree e).mp he).1
    generalize ends e = z at hloop ⊢
    induction z using Sym2.ind with
    | h a b => exact ⟨a, b, fun h => hloop (Sym2.mk_isDiag_iff.mpr h), rfl⟩
  have subsetPair (e) (a b : V) (h : ends e = s(a, b)) :
      active.filter (fun v => v ∈ ends e) ⊆ {a, b} := by
    intro v hv
    simpa [h, Sym2.mem_iff] using (Finset.mem_filter.mp hv).2
  have atMost (e) (he : e ∈ free) : (active.filter (fun v => v ∈ ends e)).card ≤ 2 := by
    obtain ⟨a, b, hab, hs⟩ := twoEndpoints e he
    exact (Finset.card_le_card (subsetPair e a b hs)).trans (by simp [hab])
  rcases free_incidence_count active free (fun v e => v ∈ ends e) atLeast atMost with
    hlt | ⟨hcard, htwo, hedge⟩
  · exact supported_direction_of_card_lt free active (fun v e => if v ∈ ends e then 1 else 0) hlt
  by_cases distinct : Set.InjOn ends (free : Set E)
  swap
  · unfold Set.InjOn at distinct
    push Not at distinct
    obtain ⟨a, ha, b, hb, hs, hab⟩ := distinct
    obtain ⟨d, hn, hd, hc⟩ := parallel_incidence_direction free ends ha hb hab hs
    exact ⟨d, hn, hd, fun v _ => hc v⟩
  have endsActive (e) (he : e ∈ free) :
      ∃ a b : active, a ≠ b ∧ ends e = s(a.val, b.val) := by
    obtain ⟨a, b, hab, hs⟩ := twoEndpoints e he
    have heq : active.filter (fun v => v ∈ ends e) = {a, b} :=
      Finset.eq_of_subset_of_card_le (subsetPair e a b hs) (by rw [hedge e he]; simp [hab])
    have ha : a ∈ active := (Finset.mem_filter.mp (heq.symm ▸ (by simp : a ∈ ({a,b} : Finset V)))).1
    have hb : b ∈ active := (Finset.mem_filter.mp (heq.symm ▸ (by simp : b ∈ ({a,b} : Finset V)))).1
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), hs⟩
  have hain : active.Nonempty := by
    obtain ⟨e, he, hp, hl⟩ := fractional
    obtain ⟨a, _, _⟩ := endsActive e ((memFree e).mpr ⟨he, hp, hl⟩)
    exact ⟨a.val, a.property⟩
  have evenClosed (U : Finset V) (hU : U ⊆ active) (closed : ∀ e ∈ free, ¬ crosses U (ends e)) :
      Even U.card := by
    apply even_closed_fractional_component ends F x terminal U bounds feasible
      (fun v hv => ((memActive v).mp (hU hv)).1) (fun v hv => ((memActive v).mp (hU hv)).2.1)
    · intro v hv
      obtain ⟨e, he⟩ := ((memActive v).mp (hU hv)).2.2
      obtain ⟨hef, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨heF, hp, hl⟩ := (memFree e).mp hef
      exact ⟨e, Finset.mem_filter.mpr ⟨heF, hv⟩, hp, hl⟩
    · exact fun e he hp hl => closed e ((memFree e).mpr ⟨he, hp, hl⟩)
  obtain ⟨sign, hs, hcancel⟩ := simple_incidence_signs free active ends hain distinct endsActive
    htwo (fun U _ => evenClosed U)
  exact signed_incidence_direction free active ends hcard sign hs hcancel

private theorem crosses_compl {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (e : Sym2 V) : crosses Uᶜ e ↔ crosses U e := by
  induction e using Sym2.ind with
  | h a b => simp only [crosses_mk, Finset.mem_compl, not_not, and_comm, or_comm]

private theorem crosses_singleton {V : Type} [DecidableEq V]
    (v : V) {e : Sym2 V} (nd : ¬ e.IsDiag) : crosses {v} e ↔ v ∈ e := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at nd
    simp only [crosses_mk, Finset.mem_singleton, Sym2.mem_iff]
    grind

private theorem odd_filter_compl {V : Type} [Fintype V] [DecidableEq V]
    (T : V → Prop) [DecidablePred T] (U : Finset V)
    (even : Even (Finset.univ.filter T).card) (odd : Odd (U.filter T).card) :
    Odd (Uᶜ.filter T).card := by
  have partition : (U.filter T).card + (Uᶜ.filter T).card = (Finset.univ.filter T).card := by
    have hu : U.filter T ∪ Uᶜ.filter T = Finset.univ.filter T := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    have hd : Disjoint (U.filter T) (Uᶜ.filter T) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_filter, Finset.mem_compl]
      tauto
    rw [← Finset.card_union_of_disjoint hd, hu]
  rw [Nat.even_iff] at even
  rw [Nat.odd_iff] at odd ⊢
  omega

/-- Feasible bounded T-join capacities decompose into integral vectors and
vectors having a tight odd cut with at least two vertices on each side. -/
private theorem join_convexHull_integral_or_tight {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (terminal : V → Prop) [DecidablePred terminal]
    (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag)
    (x : E → ℚ) (bounds : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (feasible : ∀ U : Finset V, Odd (U.filter terminal).card →
      1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), x e) :
    x ∈ convexHull ℚ {p : E → ℚ |
      (∀ e, 0 ≤ p e ∧ p e ≤ 1) ∧
      (∀ U : Finset V, Odd (U.filter terminal).card →
        1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), p e) ∧
      ((∀ e ∈ F, p e = 0 ∨ p e = 1) ∨ ∃ U : Finset V,
        Odd (U.filter terminal).card ∧ 2 ≤ U.card ∧ 2 ≤ Uᶜ.card ∧
        ∑ e ∈ F.filter (fun e => crosses U (ends e)), p e = 1)} := by
  classical
  let rows := (Finset.univ : Finset (Sum (E × Bool) (Finset V))).filter fun k =>
    match k with | .inl _ => True | .inr U => Odd (U.filter terminal).card
  let coeff (k : Sum (E × Bool) (Finset V)) (e : E) : ℚ :=
    match k with
    | .inl (a, s) => if e = a then (if s then -1 else 1) else 0
    | .inr U => if e ∈ F ∧ crosses U (ends e) then 1 else 0
  let limit (k : Sum (E × Bool) (Finset V)) : ℚ :=
    match k with | .inl (_, s) => if s then -1 else 0 | .inr _ => 1
  have evalBox (a : E) (s : Bool) (p : E → ℚ) :
      ∑ e, coeff (.inl (a, s)) e * p e = (if s then -1 else 1) * p a := by
    simp [coeff, ite_mul, Finset.sum_ite_eq']
  have evalCut (U : Finset V) (p : E → ℚ) :
      ∑ e, coeff (.inr U) e * p e = ∑ e ∈ F.filter (fun e => crosses U (ends e)), p e := by
    simp only [coeff, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext e
    simp
  have system (p : E → ℚ) :
      (∀ k ∈ rows, limit k ≤ ∑ e, coeff k e * p e) ↔
      (∀ e, 0 ≤ p e ∧ p e ≤ 1) ∧
      (∀ U : Finset V, Odd (U.filter terminal).card →
        1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), p e) := by
    constructor
    · intro h
      refine ⟨fun e => ⟨?_, ?_⟩, fun U ho => ?_⟩
      · simpa [evalBox, limit] using h (.inl (e, false)) (by simp [rows])
      · simpa [evalBox, limit] using h (.inl (e, true)) (by simp [rows])
      · simpa [evalCut, limit] using h (.inr U) (by simp [rows, ho])
    · rintro ⟨hb, hc⟩ (⟨e, s⟩ | U) hk
      · cases s <;> simp [evalBox, limit, (hb e).1, (hb e).2]
      · simpa [evalCut, limit] using hc U (by simpa [rows] using hk)
  have parity : Even (Finset.univ.filter terminal).card := by
    by_contra h
    have hh := feasible Finset.univ (Nat.not_even_iff_odd.mp h)
    have hc : F.filter (fun e => crosses Finset.univ (ends e)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e _
      induction ends e using Sym2.ind
      simp [crosses_mk]
    rw [hc, Finset.sum_empty] at hh
    norm_num at hh
  apply mem_convexHull_of_tight_row_directions rows coeff limit
  · intro p hf hg
    obtain ⟨bp, fp⟩ := (system p).mp hf
    have hn : ¬ (∀ e ∈ F, p e = 0 ∨ p e = 1) := fun h => hg ⟨bp, fp, Or.inl h⟩
    push Not at hn
    obtain ⟨e, he, hp0, hp1⟩ := hn
    obtain ⟨d, hdn, ds, dt⟩ := fractional_support_direction ends F p terminal loopless
      (fun e _ => bp e) fp ⟨e, he, lt_of_le_of_ne (bp e).1 (fun h => hp0 h.symm),
        lt_of_le_of_ne (bp e).2 hp1⟩
    have single (v : V) (hv : terminal v)
        (ht : ∑ e ∈ F.filter (fun e => crosses {v} (ends e)), p e = 1) :
        ∑ e ∈ F.filter (fun e => crosses {v} (ends e)), d e = 0 := by
      have filters : F.filter (fun e => crosses {v} (ends e)) = F.filter (fun e => v ∈ ends e) := by
        ext e
        simp only [Finset.mem_filter]
        exact and_congr_right (fun he => crosses_singleton v (loopless e he))
      rw [filters] at ht ⊢
      have hd := dt v hv ht
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at hd
      rw [← hd]
      apply Finset.sum_subset
      · exact fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e he hf
        exact ds e (fun h => hf (Finset.mem_filter.mpr ⟨h.1, (Finset.mem_filter.mp he).2⟩))
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      by_contra! h
      exact hdn (funext h)
    refine ⟨d, ?_, ?_, ?_⟩
    · rintro (⟨a, s⟩ | U) hk ht
      · have hb : (if s then -1 else 1 : ℚ) * p a = (if s then -1 else 0) := by
          simpa only [evalBox, limit] using ht
        have hd : d a = 0 := ds a (by cases s <;> simp at hb <;> simp [hb])
        simp [evalBox, hd]
      · have ho : Odd (U.filter terminal).card := by simpa [rows] using hk
        have hcut : ∑ e ∈ F.filter (fun e => crosses U (ends e)), p e = 1 := by
          simpa only [evalCut, limit] using ht
        have small : U.card < 2 ∨ Uᶜ.card < 2 := by
          by_contra! hw
          exact hg ⟨bp, fp, Or.inr ⟨U, ho, hw.1, hw.2, hcut⟩⟩
        have oneSide (S : Finset V) (hS : S.card < 2) (hO : Odd (S.filter terminal).card) :
            ∃ v, terminal v ∧ S = {v} := by
          have hp : 0 < (S.filter terminal).card := hO.pos
          have hl := Finset.card_filter_le S terminal
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
          obtain ⟨hmem, hterm⟩ := Finset.mem_filter.mp hw
          have heq : w = v := Finset.mem_singleton.mp hmem
          exact ⟨v, heq ▸ hterm, rfl⟩
        rw [evalCut]
        rcases small with hs | hs
        · obtain ⟨v, hv, rfl⟩ := oneSide U hs ho
          exact single v hv hcut
        · obtain ⟨v, hv, hcomp⟩ := oneSide Uᶜ hs (odd_filter_compl terminal U parity ho)
          have heq : F.filter (fun e => crosses U (ends e)) =
              F.filter (fun e => crosses {v} (ends e)) := by
            rw [← hcomp]
            ext e
            simp only [Finset.mem_filter, crosses_compl]
          rw [heq] at hcut ⊢
          exact single v hv hcut
    · by_cases h : d j < 0
      · exact ⟨.inl (j, false), by simp [rows], by simpa [evalBox] using h⟩
      · exact ⟨.inl (j, true), by simp [rows], by
          simpa [evalBox] using (lt_of_le_of_ne (le_of_not_gt h) (fun h => hj h.symm))⟩
    · by_cases h : 0 < d j
      · exact ⟨.inl (j, false), by simp [rows], by simpa [evalBox] using h⟩
      · exact ⟨.inl (j, true), by simp [rows], by
          simpa [evalBox] using (lt_of_le_of_ne (le_of_not_gt h) hj)⟩
  · exact (system x).mpr ⟨bounds, feasible⟩

/-- If every odd terminal cut meets the available edges, their binary
incidence vectors span the terminal indicator, yielding a T-join. -/
private theorem join_of_odd_cut_hits {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (terminal : V → Prop)
    [DecidablePred terminal] (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag)
    (hits : ∀ U : Finset V, Odd (U.filter terminal).card →
      (F.filter (fun e => crosses U (ends e))).Nonempty) :
    ∃ J ⊆ F, ∀ v, ((J.filter (fun e => v ∈ ends e)).card % 2) =
      if terminal v then 1 else 0 := by
  classical
  let unit (v : V) : V → ZMod 2 := Pi.single v 1
  let col (e : F) : V → ZMod 2 := fun v => if v ∈ ends e.val then 1 else 0
  let target : V → ZMod 2 := fun v => if terminal v then 1 else 0
  have bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have targetSum : (∑ v ∈ Finset.univ.filter terminal, unit v) = target := by
    funext v
    simp [unit, target, Pi.single_apply]
  let S := Submodule.span (ZMod 2) (Set.range col)
  have htarget : target ∈ S := by
    by_contra hn
    obtain ⟨L, nonzero, vanishes⟩ := Submodule.exists_le_ker_of_notMem hn
    let U := Finset.univ.filter fun v => L (unit v) = 1
    have hl (v) : L (unit v) = if v ∈ U then 1 else 0 := by
      rcases bits (L (unit v)) with h | h <;> simp [U, h]
    have hsum : L target = (((U.filter terminal).card : ℕ) : ZMod 2) := by
      rw [← targetSum, map_sum]
      simp_rw [hl, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext v
      simp [and_comm]
    have ho : Odd (U.filter terminal).card := by
      have hh := (bits (L target)).resolve_left nonzero
      rw [hsum] at hh
      exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff' _ 1 2).mp hh)
    obtain ⟨e, he⟩ := hits U ho
    obtain ⟨heF, heU⟩ := Finset.mem_filter.mp he
    have hz : L (col ⟨e, heF⟩) = 0 := vanishes (Submodule.subset_span ⟨⟨e, heF⟩, rfl⟩)
    have hnd := loopless e heF
    have hc : col ⟨e, heF⟩ = unit (ends e).out.1 + unit (ends e).out.2 := by
      have h := (ends e).out_eq
      have hab : (ends e).out.1 ≠ (ends e).out.2 := by
        intro heq
        exact hnd (h ▸ Sym2.mk_isDiag_iff.mpr heq)
      funext v
      change (if v ∈ ends e then (1 : ZMod 2) else 0) = _
      have mem : v ∈ ends e ↔ v = (ends e).out.1 ∨ v = (ends e).out.2 := by
        exact (Iff.of_eq (congrArg (fun z : Sym2 V => v ∈ z) h.symm)).trans Sym2.mem_iff
      simp only [mem, unit, Pi.single_apply, Pi.add_apply]
      by_cases ha : v = (ends e).out.1
      · simp [ha, hab]
      · by_cases hb : v = (ends e).out.2 <;> simp [ha, hb, Ne.symm hab]
    have hcut := (ends e).out_eq.symm ▸ heU
    rw [crosses_mk] at hcut
    rw [hc, map_add, hl, hl] at hz
    rcases hcut with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> simp [ha, hb] at hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp htarget
  let J := F.filter fun e => ∃ h : e ∈ F, c ⟨e, h⟩ = 1
  refine ⟨J, Finset.filter_subset _ _, fun v => ?_⟩
  have hcoeff (e : F) : c e = if e.val ∈ J then 1 else 0 := by
    rcases bits (c e) with h | h <;> simp [J, h, e.property]
  have sumV := congrFun hc v
  have sumV' : ∑ e : F, c e * (if v ∈ ends e.val then 1 else 0) = target v := by
    simpa [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using sumV
  simp_rw [hcoeff, ite_mul, one_mul, zero_mul] at sumV'
  have sumCast : (∑ e : F, (if e.val ∈ J then if v ∈ ends e.val then (1 : ZMod 2) else 0 else 0)) =
      (((J.filter (fun e => v ∈ ends e)).card : ℕ) : ZMod 2) := by
    calc
      _ = ∑ e ∈ F, (if e ∈ J then if v ∈ ends e then (1 : ZMod 2) else 0 else 0) :=
        Finset.sum_coe_sort F _
      _ = ∑ e ∈ J.filter (fun e => v ∈ ends e), (1 : ZMod 2) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1
        ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Finset.filter_subset _ _ h.1, h.1⟩, h.2⟩⟩
      _ = _ := by simp
  rw [sumCast] at sumV'
  by_cases ht : terminal v
  · have hh : (((J.filter (fun e => v ∈ ends e)).card : ℕ) : ZMod 2) = (1 : ℕ) := by
      simpa [target, ht] using sumV'
    simpa [ht] using (ZMod.natCast_eq_natCast_iff' _ 1 2).mp hh
  · have hh : (((J.filter (fun e => v ∈ ends e)).card : ℕ) : ZMod 2) = (0 : ℕ) := by
      simpa [target, ht] using sumV'
    simpa [ht] using (ZMod.natCast_eq_natCast_iff' _ 0 2).mp hh

private theorem join_dominated_by_integral_capacity {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (x : E → ℚ) (terminal : V → Prop)
    [DecidablePred terminal] (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag)
    (integral : ∀ e ∈ F, x e = 0 ∨ x e = 1)
    (feasible : ∀ U : Finset V, Odd (U.filter terminal).card →
      1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), x e) :
    ∃ J ⊆ F, (∀ e ∈ J, x e = 1) ∧
      ∀ v, (J.filter (fun e => v ∈ ends e)).card % 2 = if terminal v then 1 else 0 := by
  classical
  let P := F.filter fun e => x e = 1
  have hits (U : Finset V) (hU : Odd (U.filter terminal).card) :
      (P.filter (fun e => crosses U (ends e))).Nonempty := by
    by_contra hn
    have hz : (∑ e ∈ F.filter (fun e => crosses U (ends e)), x e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      obtain ⟨heF, heU⟩ := Finset.mem_filter.mp he
      refine (integral e heF).resolve_right fun hu => hn ?_
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heF, hu⟩, heU⟩⟩
    have hh := feasible U hU
    linarith
  obtain ⟨J, hJ, parity⟩ := join_of_odd_cut_hits ends P terminal
    (fun e he => loopless e (Finset.mem_filter.mp he).1) hits
  exact ⟨J, hJ.trans (Finset.filter_subset _ _),
    fun e he => (Finset.mem_filter.mp (hJ he)).2, parity⟩

private def joinSide {V : Type} [DecidableEq V] (U : Finset V) (v : V) :
    Option {u : V // u ∈ U} := if h : v ∈ U then some ⟨v, h⟩ else none

private theorem joinSide_some {V : Type} [DecidableEq V] (U : Finset V)
    (a : {u : V // u ∈ U}) (v : V) : joinSide U v = some a ↔ v = a.val := by
  by_cases hv : v ∈ U
  · simp [joinSide, hv, Subtype.ext_iff]
  · have hn : v ≠ a.val := fun h => hv (h ▸ a.property)
    simp [joinSide, hv, hn]

private def joinSideEdges {V : Type} {E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) (U : Finset V) : Finset E :=
  F.filter fun e => ¬ ((ends e).map (joinSide U)).IsDiag

private theorem mem_joinSideEdges {V : Type} {E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag) (e : E) :
    e ∈ joinSideEdges ends F U ↔ e ∈ F ∧ ∃ v ∈ U, v ∈ ends e := by
  simp only [joinSideEdges, Finset.mem_filter]
  apply and_congr_right
  intro he
  have hn := loopless e he
  generalize ends e = z at hn ⊢
  induction z using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at hn
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mem_iff]
    have hmem : (∃ v ∈ U, v = a ∨ v = b) ↔ a ∈ U ∨ b ∈ U := by
      exact ⟨by rintro ⟨v, hv, rfl | rfl⟩ <;> tauto,
        by rintro (ha | hb); exact ⟨a, ha, Or.inl rfl⟩; exact ⟨b, hb, Or.inr rfl⟩⟩
    rw [hmem]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
      simp [joinSide, ha, hb, hn, Subtype.ext_iff]

private theorem joinSide_boundary {V : Type} {E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) (U : Finset V) :
    (joinSideEdges ends F U).filter (fun e => none ∈ (ends e).map (joinSide U)) =
      F.filter (fun e => crosses U (ends e)) := by
  ext e
  simp only [joinSideEdges, Finset.mem_filter, and_assoc]
  apply and_congr_right
  intro _
  induction ends e using Sym2.ind with
  | h a b =>
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mem_iff, crosses_mk]
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [joinSide, ha, hb]

private theorem joinSide_incident {V : Type} {E : Type*} [DecidableEq V]
    (ends : E → Sym2 V) (U : Finset V) (a : {u : V // u ∈ U})
    (J : Finset E) :
    J.filter (fun e => some a ∈ (ends e).map (joinSide U)) =
      J.filter (fun e => a.val ∈ ends e) := by
  ext e
  simp [Sym2.mem_map, joinSide_some]

private theorem joinSide_union_inter {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (U : Finset V)
    (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag) :
    joinSideEdges ends F U ∪ joinSideEdges ends F Uᶜ = F ∧
    joinSideEdges ends F U ∩ joinSideEdges ends F Uᶜ =
      F.filter (fun e => crosses U (ends e)) := by
  constructor
  · ext e
    simp only [Finset.mem_union, mem_joinSideEdges ends F _ loopless, Finset.mem_compl]
    refine ⟨by tauto, fun he => ?_⟩
    let a := (ends e).out.1
    have ha : a ∈ ends e := (ends e).out_eq ▸ Sym2.mem_mk_left _ _
    by_cases hu : a ∈ U
    · exact Or.inl ⟨he, a, hu, ha⟩
    · exact Or.inr ⟨he, a, hu, ha⟩
  · ext e
    simp only [Finset.mem_inter, mem_joinSideEdges ends F _ loopless, Finset.mem_compl,
      Finset.mem_filter]
    by_cases he : e ∈ F
    · simp only [he, true_and]
      induction ends e using Sym2.ind with
      | h a b =>
        rw [crosses_mk]
        simp only [Sym2.mem_iff]
        constructor
        · rintro ⟨⟨v, hv, rfl | rfl⟩, ⟨w, hw, rfl | rfl⟩⟩ <;> tauto
        · rintro (h | h)
          · exact ⟨⟨a, h.1, Or.inl rfl⟩, ⟨b, h.2, Or.inr rfl⟩⟩
          · exact ⟨⟨b, h.1, Or.inr rfl⟩, ⟨a, h.2, Or.inl rfl⟩⟩
    · simp [he]

private def fiberTerminal {V W : Type} [Fintype V] [DecidableEq W]
    (f : V → W) (T : V → Prop) [DecidablePred T] (w : W) : Prop :=
  Odd (Finset.univ.filter (fun v => f v = w ∧ T v)).card

private instance {V W : Type} [Fintype V] [DecidableEq W]
    (f : V → W) (T : V → Prop) [DecidablePred T] : DecidablePred (fiberTerminal f T) :=
  fun w => inferInstanceAs (Decidable (Odd (Finset.univ.filter (fun v => f v = w ∧ T v)).card))

private theorem fiberTerminal_odd_cut {V W : Type} [Fintype V] [DecidableEq W]
    (f : V → W) (T : V → Prop) [DecidablePred T] (U : Finset W) :
    Odd (U.filter (fiberTerminal f T)).card ↔
      Odd ((Finset.univ.filter (fun v => f v ∈ U)).filter T).card := by
  classical
  let indicator (v : V) : ℕ := if T v then 1 else 0
  have count (S : Finset V) : ∑ v ∈ S, indicator v = (S.filter T).card :=
    Finset.sum_boole (R := ℕ) T S
  have hf (w : W) :
      (Finset.univ.filter (fun v => f v = w)).filter T =
        Finset.univ.filter (fun v => f v = w ∧ T v) := by
    ext v
    simp
  have localParity (w : W) :
      (∑ v ∈ Finset.univ.filter (fun v => f v = w), indicator v) % 2 =
        if fiberTerminal f T w then 1 else 0 := by
    rw [count, hf]
    by_cases h : fiberTerminal f T w
    · exact (Nat.odd_iff.mp h).trans (if_pos h).symm
    · have he := Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
      simpa only [if_neg h] using he
  rw [Nat.odd_iff, Nat.odd_iff]
  have h := contracted_terminal_parity f indicator U
  simp_rw [localParity] at h
  rw [count, Finset.sum_boole] at h
  exact Iff.of_eq (congrArg (· = 1) h)

private theorem joinSide_fiberTerminal {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (T : V → Prop) [DecidablePred T] (a : {v : V // v ∈ U}) :
    fiberTerminal (joinSide U) T (some a) ↔ T a.val := by
  classical
  by_cases h : T a.val
  · have eq : Finset.univ.filter (fun v => joinSide U v = some a ∧ T v) = {a.val} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, joinSide_some, Finset.mem_singleton]
      exact ⟨And.left, fun he => ⟨he, he.symm ▸ h⟩⟩
    simp [fiberTerminal, eq, h]
  · have eq : Finset.univ.filter (fun v => joinSide U v = some a ∧ T v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro v _ hv
      exact h ((joinSide_some U a v).mp hv.1 ▸ hv.2)
    simp [fiberTerminal, eq, h]

private theorem joinSide_boundary_terminal {V : Type} [Fintype V] [DecidableEq V]
    (U : Finset V) (T : V → Prop) [DecidablePred T] :
    fiberTerminal (joinSide U) T none ↔ Odd (Uᶜ.filter T).card := by
  unfold fiberTerminal
  have he : Finset.univ.filter (fun v => joinSide U v = none ∧ T v) = Uᶜ.filter T := by
    ext v
    by_cases hv : v ∈ U <;> simp [joinSide, hv]
  rw [he]

private def DominatesJoins {V : Type} {E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (T : V → Prop) [DecidablePred T]
    (x : E → ℚ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (J : I → Finset E) (w : I → ℚ),
    (∀ i, J i ⊆ F) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    (∀ e ∈ F, ∑ i, (if e ∈ J i then w i else 0) ≤ x e) ∧
    ∀ i v, (J i |>.filter (fun e => v ∈ ends e)).card % 2 = if T v then 1 else 0

private theorem joinSide_crossing_choice {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (T : V → Prop) [DecidablePred T]
    (U : Finset V) (x : E → ℚ)
    (tight : ∑ e ∈ F.filter (fun e => crosses U (ends e)), x e = 1)
    (boundary : Odd (Uᶜ.filter T).card)
    {I : Type} [Fintype I] (J : I → Finset E) (w : I → ℚ)
    (sub : ∀ i, J i ⊆ joinSideEdges ends F U) (pos : ∀ i, 0 < w i)
    (normal : ∑ i, w i = 1)
    (dom : ∀ e ∈ joinSideEdges ends F U, ∑ i, (if e ∈ J i then w i else 0) ≤ x e)
    (parity : ∀ i v, ((J i).filter (fun e => v ∈ (ends e).map (joinSide U))).card % 2 =
      if fiberTerminal (joinSide U) T v then 1 else 0) :
    ∃ choice : I → E,
      (∀ i, F.filter (fun e => crosses U (ends e)) ∩ J i = {choice i}) ∧
      ∀ e, (∑ i ∈ Finset.univ.filter (fun i => choice i = e), w i) =
        if e ∈ F.filter (fun e => crosses U (ends e)) then x e else 0 := by
  classical
  let C := F.filter (fun e => crosses U (ends e))
  have Csub : C ⊆ joinSideEdges ends F U := by
    change F.filter (fun e => crosses U (ends e)) ⊆ _
    rw [← joinSide_boundary]
    exact Finset.filter_subset _ _
  have meets (i : I) : (C ∩ J i).Nonempty := by
    have same : joinSideEdges ends (J i) U = J i := by
      exact Finset.filter_eq_self.mpr fun e he => (Finset.mem_filter.mp (sub i he)).2
    have h := parity i none
    rw [if_pos ((joinSide_boundary_terminal U T).mpr boundary), ← same,
      joinSide_boundary] at h
    have hEq : C ∩ J i = (J i).filter (fun e => crosses U (ends e)) := by
      ext e
      simp only [C, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩,
        fun h => ⟨⟨(Finset.mem_filter.mp (sub i h.1)).1, h.2⟩, h.1⟩⟩
    rw [hEq]
    exact Finset.card_pos.mp (by omega)
  obtain ⟨single, saturated⟩ := tight_cut_saturates w J C x pos normal tight meets
    (fun e he => dom e (Csub he))
  choose choice hchoice using fun i => Finset.card_eq_one.mp (single i)
  refine ⟨choice, hchoice, fun e => ?_⟩
  change (∑ i ∈ Finset.univ.filter (fun i => choice i = e), w i) = (if e ∈ C then x e else 0)
  rw [Finset.sum_filter]
  by_cases he : e ∈ C
  · rw [if_pos he, ← saturated e he]
    apply Finset.sum_congr rfl
    intro i _
    have hmem : choice i = e ↔ e ∈ J i := by
      have hh := Finset.ext_iff.mp (hchoice i) e
      simpa [he, eq_comm] using hh.symm
    rw [if_congr hmem rfl rfl]
  · have hn (i : I) : choice i ≠ e := by
      intro h
      have hmem : e ∈ C ∩ J i := by rw [hchoice i, h]; simp
      exact he (Finset.mem_inter.mp hmem).1
    simp [he, hn]

private theorem glue_domination_across_tight_cut {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (T : V → Prop) [DecidablePred T]
    (U : Finset V) (x : E → ℚ) (loopless : ∀ e ∈ F, ¬ (ends e).IsDiag)
    (tight : ∑ e ∈ F.filter (fun e => crosses U (ends e)), x e = 1)
    (oddU : Odd (U.filter T).card) (oddComp : Odd (Uᶜ.filter T).card)
    (left : DominatesJoins (fun e => (ends e).map (joinSide U)) (joinSideEdges ends F U)
      (fiberTerminal (joinSide U) T) x)
    (right : DominatesJoins (fun e => (ends e).map (joinSide Uᶜ)) (joinSideEdges ends F Uᶜ)
      (fiberTerminal (joinSide Uᶜ) T) x) :
    DominatesJoins ends F T x := by
  classical
  let L := joinSideEdges ends F U
  let R := joinSideEdges ends F Uᶜ
  let C := F.filter (fun e => crosses U (ends e))
  obtain ⟨union, inter⟩ := joinSide_union_inter ends F U loopless
  obtain ⟨I, _, A, a, hA, pa, na, ba, Ta⟩ := left
  obtain ⟨K, _, B, b, hB, pb, nb, bb, Tb⟩ := right
  obtain ⟨p, hp, mp⟩ := joinSide_crossing_choice ends F T U x tight oddComp A a hA pa na ba Ta
  have Ccomp : F.filter (fun e => crosses Uᶜ (ends e)) = C := by
    simp only [C, crosses_compl]
  obtain ⟨q, hq, mq⟩ := joinSide_crossing_choice ends F T Uᶜ x
    (Ccomp.symm ▸ tight) (by simpa using oddU) B b hB pb nb bb Tb
  rw [Ccomp] at hq mq
  obtain ⟨w, nw, nsum, agree, lm, rm⟩ :=
    couple_join_unions A B L R a b p q (fun e => if e ∈ C then x e else 0) pa pb na hA hB
      (fun i => inter.symm ▸ hp i) (fun j => inter.symm ▸ hq j) mp mq
  let S := (Finset.univ : Finset (I × K)).filter fun i => 0 < w i.1 i.2
  have zero (i : I × K) (hi : i ∉ S) : w i.1 i.2 = 0 := by
    exact le_antisymm (le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      (nw _ _)
  have extend (g : I × K → ℚ) (hg : ∀ i ∉ S, g i = 0) :
      ∑ i : S, g i.val = ∑ i : I, ∑ j : K, g (i, j) :=
    (Finset.sum_coe_sort S g).trans ((Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => hg i hi)).trans (Fintype.sum_prod_type g))
  have incidentSide (W : Finset V) (v : V) (hv : v ∈ W) (e : E) (he : e ∈ F)
      (hi : v ∈ ends e) : e ∈ joinSideEdges ends F W :=
    (mem_joinSideEdges ends F W loopless e).mpr ⟨he, v, hv, hi⟩
  have restore (W : Finset V) (v : V) (hv : v ∈ W)
      (P Q : Finset E) (QF : Q ⊆ F)
      (fix : ∀ e ∈ Q, e ∈ joinSideEdges ends F W → e ∈ P) :
      (P ∪ Q).filter (fun e => v ∈ ends e) = P.filter (fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h, hi⟩ => ⟨h.elim id fun he => fix e he (incidentSide W v hv e (QF he) hi), hi⟩,
      fun h => ⟨Or.inl h.1, h.2⟩⟩
  refine ⟨S, inferInstance, fun i => A i.val.1 ∪ B i.val.2, fun i => w i.val.1 i.val.2,
    ?_, fun i => (Finset.mem_filter.mp i.property).2, ?_, ?_, ?_⟩
  · intro i
    exact union ▸ Finset.union_subset_union (hA _) (hB _)
  · exact (extend (fun i => w i.1 i.2) zero).trans nsum
  · intro e he
    have hh := extend (fun i => if e ∈ A i.1 ∪ B i.2 then w i.1 i.2 else 0)
      (fun i hi => by simp [zero i hi])
    change (∑ i : S, (fun j : I × K => if e ∈ A j.1 ∪ B j.2 then w j.1 j.2 else 0) i.val) ≤ x e
    rw [hh]
    have hm : e ∈ L ∪ R := union.symm ▸ he
    rcases Finset.mem_union.mp hm with hl | hr
    · exact (lm e hl).trans_le (ba e hl)
    · exact (rm e hr).trans_le (bb e hr)
  · intro i v
    let j := i.val
    have hpw := (Finset.mem_filter.mp i.property).2
    have con := agree j.1 j.2 hpw.ne'
    change ((A j.1 ∪ B j.2).filter (fun e => v ∈ ends e)).card % 2 = _
    by_cases hv : v ∈ U
    · have hfix (e) (he : e ∈ B j.2) (hl : e ∈ L) : e ∈ A j.1 :=
        (con e (Finset.mem_inter.mpr ⟨hl, hB _ he⟩)).mpr he
      rw [restore U v hv _ _ ((hB _).trans (Finset.filter_subset _ _)) hfix,
        ← joinSide_incident ends U ⟨v, hv⟩ (A j.1), Ta,
        if_congr (joinSide_fiberTerminal U T ⟨v, hv⟩) rfl rfl]
    · have hc : v ∈ Uᶜ := Finset.mem_compl.mpr hv
      have hfix (e) (he : e ∈ A j.1) (hr : e ∈ R) : e ∈ B j.2 :=
        (con e (Finset.mem_inter.mpr ⟨hA _ he, hr⟩)).mp he
      rw [Finset.union_comm, restore Uᶜ v hc _ _ ((hA _).trans (Finset.filter_subset _ _)) hfix,
        ← joinSide_incident ends Uᶜ ⟨v, hc⟩ (B j.2), Tb,
        if_congr (joinSide_fiberTerminal Uᶜ T ⟨v, hc⟩) rfl rfl]

private theorem convex_dominatesJoins {V : Type} {E : Type*} [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (F : Finset E) (T : V → Prop) [DecidablePred T] :
    Convex ℚ {x : E → ℚ | DominatesJoins ends F T x} := by
  intro x hx y hy a b ha hb hab
  by_cases haz : a = 0
  · have hbo : b = 1 := by linarith
    simpa [haz, hbo] using hy
  by_cases hbz : b = 0
  · have hao : a = 1 := by linarith
    simpa [hbz, hao] using hx
  obtain ⟨I, _, A, w, hA, pw, nw, dw, parA⟩ := hx
  obtain ⟨K, _, B, z, hB, pz, nz, dz, parB⟩ := hy
  let J := Sum.elim A B
  let weight := Sum.elim (fun i => a * w i) (fun j => b * z j)
  refine ⟨I ⊕ K, inferInstance, J, weight, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | j)
    · exact hA i
    · exact hB j
  · rintro (i | j)
    · exact mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) (pw i)
    · exact mul_pos (lt_of_le_of_ne hb (Ne.symm hbz)) (pz j)
  · rw [Fintype.sum_sum_type]
    simp only [weight, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, nw, nz, mul_one]
    exact hab
  · intro e he
    rw [Fintype.sum_sum_type]
    have hl := mul_le_mul_of_nonneg_left (dw e he) ha
    have hr := mul_le_mul_of_nonneg_left (dz e he) hb
    rw [Finset.mul_sum] at hl hr
    simp only [J, weight, Sum.elim_inl, Sum.elim_inr]
    convert add_le_add hl hr using 2 <;> first | rfl | (
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all)
  · rintro (i | j) v
    · exact parA i v
    · exact parB j v

private theorem joinSide_feasible {V : Type} {E : Type*}
    [Fintype V] [DecidableEq V]
    (ends : E → Sym2 V) (F : Finset E) (T : V → Prop) [DecidablePred T]
    (U : Finset V) (x : E → ℚ)
    (feasible : ∀ S : Finset V, Odd (S.filter T).card →
      1 ≤ ∑ e ∈ F.filter (fun e => crosses S (ends e)), x e)
    (W : Finset (Option {v : V // v ∈ U}))
    (odd : Odd (W.filter (fiberTerminal (joinSide U) T)).card) :
    1 ≤ ∑ e ∈ (joinSideEdges ends F U).filter
      (fun e => crosses W ((ends e).map (joinSide U))), x e := by
  classical
  let indicator (v : V) : ℕ := if T v then 1 else 0
  have count (S : Finset V) : ∑ v ∈ S, indicator v = (S.filter T).card :=
    Finset.sum_boole (R := ℕ) T S
  apply odd_cut_feasible_after_contraction ends F (joinSide U) indicator x
  · intro S h
    rw [count] at h
    exact feasible S (Nat.odd_iff.mpr h)
  · rw [contracted_terminal_parity, count]
    exact Nat.odd_iff.mp ((fiberTerminal_odd_cut (joinSide U) T W).mp odd)

/-- A checked bounded rational form of the T-join dominant theorem. -/
private theorem bounded_join_dominant {E : Type*} [Fintype E] [DecidableEq E] :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (ends : E → Sym2 V) (F : Finset E)
      (T : V → Prop) [DecidablePred T] (x : E → ℚ),
      (∀ e ∈ F, ¬ (ends e).IsDiag) → (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ U : Finset V, Odd (U.filter T).card →
        1 ≤ ∑ e ∈ F.filter (fun e => crosses U (ends e)), x e) →
      DominatesJoins ends F T x := by
  intro V _ _ ends F T _ x loopless bounds feasible
  classical
  have evenT : Even (Finset.univ.filter T).card := by
    by_contra hn
    have h := feasible Finset.univ (Nat.not_even_iff_odd.mp hn)
    have he : F.filter (fun e => crosses Finset.univ (ends e)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e _
      induction ends e using Sym2.ind
      simp [crosses_mk]
    rw [he, Finset.sum_empty] at h
    norm_num at h
  have hull := join_convexHull_integral_or_tight ends F T loopless x bounds feasible
  refine (convexHull_min ?_ (convex_dominatesJoins ends F T)) hull
  intro z hz
  obtain ⟨hb, hf, integral | ⟨U, odd, hU, hC, tight⟩⟩ := hz
  · obtain ⟨J, hJ, ones, parity⟩ := join_dominated_by_integral_capacity ends F z T
      loopless integral hf
    refine ⟨Unit, inferInstance, fun _ => J, fun _ => 1,
      fun _ => hJ, by simp, by simp, ?_, fun _ => parity⟩
    intro e he
    by_cases hm : e ∈ J
    · simp [hm, ones e hm]
    · simp [hm, (hb e).1]
  · have decrease (S : Finset V) (hS : 2 ≤ Sᶜ.card) :
        Fintype.card (Option {v : V // v ∈ S}) < Fintype.card V := by
      rw [Fintype.card_option, Fintype.card_coe]
      rw [Finset.card_compl] at hS
      omega
    have hleft := decrease U hC
    have hright := decrease Uᶜ (by simpa using hU)
    have contracted (S : Finset V) :
        ∀ e ∈ joinSideEdges ends F S, ¬ ((ends e).map (joinSide S)).IsDiag :=
      fun e he => (Finset.mem_filter.mp he).2
    have left := bounded_join_dominant (Option {v : V // v ∈ U})
      (fun e => (ends e).map (joinSide U)) (joinSideEdges ends F U)
      (fiberTerminal (joinSide U) T) z (contracted U) hb (joinSide_feasible ends F T U z hf)
    have right := bounded_join_dominant (Option {v : V // v ∈ Uᶜ})
      (fun e => (ends e).map (joinSide Uᶜ)) (joinSideEdges ends F Uᶜ)
      (fiberTerminal (joinSide Uᶜ) T) z (contracted Uᶜ) hb (joinSide_feasible ends F T Uᶜ z hf)
    exact glue_domination_across_tight_cut ends F T U z loopless tight odd
      (odd_filter_compl T U evenT odd) left right
termination_by V inst => @Fintype.card V inst
decreasing_by all_goals first | simpa using hleft | simpa using hright

private theorem bridgeless_large_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bridgeless : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
      (∀ v, Even (A.filter (v ∈ ·)).card) ∧
      2 * G.edgeFinset.card ≤ 3 * A.card ∧
      ∀ U : Finset V, (G.edgeFinset.filter (crosses U)).card = 3 →
        (A.filter (crosses U)).Nonempty := by
  classical
  let T (v : V) : Prop := Odd (G.edgeFinset.filter (v ∈ ·)).card
  obtain ⟨I, _, J, w, sub, pos, normal, cap, parity⟩ :=
    bounded_join_dominant V id G.edgeFinset T (fun _ => 1 / 3)
      (fun e he => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))
      (by intro; norm_num) (thirds_feasible_for_odd_cuts G bridgeless)
  apply simpleGraph_large_even_of_fractional_joins G J w sub pos normal cap
  intro i v
  have hp := parity i v
  simp only [id_eq] at hp
  rw [hp]
  change (if T v then 1 else 0) = (G.edgeFinset.filter (v ∈ ·)).card % 2
  by_cases h : T v
  · rw [if_pos h]
    exact (Nat.odd_iff.mp h).symm
  · rw [if_neg h]
    exact (Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)).symm

end OMA.AlonTarsi


theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro V _ _ G _ hG
  obtain ⟨A, hA, parity, size, hit⟩ :=
    OMA.AlonTarsi.bridgeless_large_even G hG
  refine ⟨A, hA, parity, size, fun U hU => ?_⟩
  have transfer (B C D E : Finset (Sym2 V)) (hBC : B = C) (hDE : D = E)
      (h : B.card = 3 → D.Nonempty) (hC : C.card = 3) : E.Nonempty := by
    exact hDE ▸ h (hBC.symm ▸ hC)
  refine transfer _ _ _ _ ?_ ?_ (hit U) hU
  all_goals
    ext e
    simp only [Finset.mem_filter]
    rfl
