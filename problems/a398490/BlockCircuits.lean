import WeightedChords
import FullRankCircuit
import SmallCircuits
import Fields

namespace A398490

open scoped Real

/-- Reindex a minimal dense support by its cardinality. -/
theorem dense_support_reindex {ι : Type*} {r : ℕ} (v : ι → Fin r → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w) :
    ∃ n ≤ r+1, ∃ (f : Fin n ↪ ι) (u : Fin n → ℝ),
      DenseRelation (v ∘ f) (gain ∘ f) Finset.univ u ∧
      ∀ l ⊂ (Finset.univ : Finset (Fin n)), ¬
        ∃ z : Fin n → ℝ, DenseRelation (v ∘ f) (gain ∘ f) l z := by
  classical
  obtain ⟨t, _, z, hz, hmin⟩ := exists_minimal_dense_relation v gain s w hw
  let e := (Fintype.equivFin (↥t)).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype fun j => j ∈ t)
  have ht : (Finset.univ.map f) = t := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact (e i).property
    · intro hj
      exact Finset.mem_map.mpr ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, by
        change (e (e.symm ⟨j,hj⟩)).val = j
        simp⟩
  refine ⟨Fintype.card (↥t), ?_, f, z ∘ f, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using minimal_dense_relation_card v gain t z hz hmin
  · refine ⟨fun j _ => hz.1 (f j) (e j).property, fun c => ?_, ?_⟩
    · simpa only [← ht, Finset.sum_map, Function.comp_apply] using hz.2.1 c
    · simpa only [← ht, Finset.sum_map, Function.comp_apply] using hz.2.2
  · intro l hl h
    obtain ⟨p, hp⟩ := h
    let extP := Function.extend f p (fun _ => 0)
    have he (j) : extP (f j) = p j := f.injective.extend_apply p _ j
    have hs : l.map f ⊂ t := by
      have hs' : l.map f ⊂ Finset.univ.map f := Finset.map_ssubset_map.mpr hl
      simpa only [ht] using hs'
    apply hmin _ hs
    refine ⟨extP, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [he]
      exact hp.1 i hi
    · intro c
      simpa only [Finset.sum_map, he, Function.comp_apply] using hp.2.1 c
    · simpa only [Finset.sum_map, he, Function.comp_apply] using hp.2.2

namespace ChordFamily

private theorem weighted_gain_data {d n : ℕ} (P : ChordFamily (Fin n) d)
    (m : Fin n → ℕ)
    (hw : DenseRelation (fun j (i : Fin 3) => (P.charge j i.succ : ℝ))
      (fun j => 1-49*P.angle j) Finset.univ (fun j => (m j : ℝ))) :
    (∀ i, ∑ j, (m j : ℤ) * P.charge j i = 0) ∧
      (0 < ∑ j, (m j : ℝ)*P.angle j) ∧
      (49*(∑ j, (m j : ℝ)*P.angle j) < (↑(∑ j, m j) : ℝ)) := by
  have hzero (i : Fin 4) : ∑ j, (m j : ℤ) * P.charge j i = 0 := by
    refine Fin.cases ?_ (fun c => ?_) i
    · simp [charge]
    · have hc : ∑ j, (m j : ℝ) * (P.charge j c.succ : ℝ) = 0 := hw.2.1 c
      exact_mod_cast hc
  have hangle : 0 < ∑ j, (m j : ℝ) * P.angle j := by
    have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra! h
      have hh := hw.2.2
      simp [h] at hh
    exact Finset.sum_pos (fun j hj => mul_pos (hw.1 j hj) (P.positiveAngle j)) hn
  have hdense : 49*(∑ j, (m j : ℝ)*P.angle j) < (↑(∑ j, m j) : ℝ) := by
    have hh := hw.2.2
    push_cast
    have hmul (j : Fin n) : (m j : ℝ) * (49 * P.angle j) = 49 * ((m j : ℝ) * P.angle j) :=
      mul_left_comm _ _ _
    simp only [mul_sub, mul_one, hmul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
    exact sub_pos.mp hh
  exact ⟨hzero, hangle, hdense⟩

private theorem weighted_gain_length {d n : ℕ} (P : ChordFamily (Fin n) d)
    (hd : Squarefree d) (hd1 : d ≠ 1) (hd3 : d ≠ 3) (m : Fin n → ℕ)
    (hw : DenseRelation (fun j (i : Fin 3) => (P.charge j i.succ : ℝ))
      (fun j => 1-49*P.angle j) Finset.univ (fun j => (m j : ℝ))) :
    let k := ∑ j, m j
    (77 ≤ k ∧ k % 2 = 1) ∨ 154 ≤ k := by
  obtain ⟨hzero, hangle, hdense⟩ := P.weighted_gain_data m hw
  rcases P.weighted_angles hd hd1 m hzero with ⟨q, hq, hpar⟩ | ⟨h3, _⟩
  · exact competing_length_of_quadrants hangle hq hpar hdense
  · exact (hd3 h3).elim

private theorem split_of_nonzero_charge {d : ℕ} {ι : Type*} (P : ChordFamily ι d)
    (hd : Squarefree d) (j : ι) (i : Fin 4) (hi : i ≠ 0) (h : P.charge j i ≠ 0) :
    SplitTest d (denominatorPrime i) = true := by
  have he : P.e j i ≠ 0 := by
    intro hz
    have ha := P.abs_charge j i hi
    rw [hz, Nat.cast_zero, abs_eq_zero] at ha
    exact h ha
  apply splitTest_of_primitive_denominator hd (denominator_prime i) (P.positiveM j)
    _ (P.coprime j) (P.norm j)
  have hp : cancellationPrime i ∣ (P.M j : ℤ) := by
    rw [P.factor]
    exact (dvd_pow_self _ he).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [← prime_cast] at hp
  exact_mod_cast hp

/-- A dense ordinary block outside the certified fields is impossible.
Its minimal positive circuit would yield a norm with denominator 5 or 25. -/
theorem ordinary_dense_mem_candidates {d k : ℕ} (P : ChordFamily (Fin k) d)
    (hd : Squarefree d) (hd1 : d ≠ 1) (hd3 : d ≠ 3)
    (hb : ∀ j (i : Fin 3), |P.charge j i.succ| ≤ chargeLimit i)
    (q : ℤ) (hq : ∑ j, P.angle j = (q : ℝ)*π/2)
    (hdense : 49 * (∑ j, P.angle j) < (k : ℝ)) : d ∈ candidateFields := by
  let gain (j : Fin k) : ℝ := 1-49*P.angle j
  let v (j : Fin k) (i : Fin 3) : ℝ := (P.charge j i.succ : ℝ)
  have hrel : DenseRelation v gain Finset.univ (fun _ => 1) := by
    refine ⟨fun _ _ => zero_lt_one, fun c => ?_, ?_⟩
    · have hc := P.charge_balance (Nat.pos_of_ne_zero hd.ne_zero) q hq c.succ
      simp only [v, one_mul]
      exact_mod_cast hc
    · simp only [gain, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact sub_pos.mpr hdense
  obtain ⟨n, hn, f, w, hw, hmin⟩ :=
    dense_support_reindex v gain Finset.univ (fun _ => 1) hrel
  let Q := P.reindex f
  let V (j : Fin n) (i : Fin 3) : ℤ := Q.charge j i.succ
  have hQ (j : Fin n) (i : Fin 3) : |V j i| ≤ chargeLimit i := hb (f j) i
  by_cases hsmall : n ≤ 3
  · obtain ⟨m, hm, hlen⟩ := small_circuit_weights V (gain ∘ f) w hw hmin
      (fun j i => (hQ j i).trans (by fin_cases i <;> decide)) hsmall
    have hh := Q.weighted_gain_length hd hd1 hd3 m hm
    split at hlen <;> omega
  have hn4 : n = 4 := by omega
  subst n
  have hminor := minimal_four_has_minor V (gain ∘ f) w hw hmin
  have hsign := minimal_four_minor_sign V (gain ∘ f) w hw hmin
  have hweights := dense_relation_of_primitive_minors V (gain ∘ f) w hw hmin hminor
  have hlength := Q.weighted_gain_length hd hd1 hd3 (primitiveCircuitWeight V) hweights
  obtain ⟨c, e, he, hc⟩ := competing_circuit_short_vector V hQ hsign hlength
  let C (i : Fin 4) : ℤ := if i = 1 then e else 0
  have hC (i : Fin 4) : ∑ j, c j * Q.charge j i = C i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [charge, C]
    · have hi : i.succ = (1 : Fin 4) ↔ i = 0 := by
        fin_cases i <;> decide
      simpa only [C, hi] using hc i
  have hnz : ∃ i, C i ≠ 0 := by
    refine ⟨1, ?_⟩
    rcases he with rfl | rfl <;> decide
  obtain ⟨a, b, hbpos, hab⟩ := Q.norm_of_integer_combination hd c C hC hnz
  let M := ∏ i, denominatorPrime i ^ (C i).natAbs
  have hM : M = 5 ∨ M = 17 ∨ M = 25 := by
    rcases he with rfl | rfl
    · left; decide +kernel
    · right; right; decide +kernel
  have hs (i : Fin 3) : SplitTest d (denominatorPrime i.succ) = true := by
    have hrow : ∃ j, V j i ≠ 0 := by
      by_contra! h
      obtain ⟨j, hj⟩ := hminor
      apply hj
      fin_cases i
      · change ∀ j, V j 0 = 0 at h
        fin_cases j <;> simp [signedMinors, det3, h]
      · change ∀ j, V j 1 = 0 at h
        fin_cases j <;> simp [signedMinors, det3, h]
      · change ∀ j, V j 2 = 0 at h
        fin_cases j <;> simp [signedMinors, det3, h]
    obtain ⟨j, hj⟩ := hrow
    exact split_of_nonzero_charge Q hd j i.succ (Fin.succ_ne_zero i) hj
  exact mem_candidateFields hM hbpos hd hab (hs 0) (hs 1) (hs 2)

/-- In the Eisenstein class only the charge at 181 can be nonzero. -/
theorem eisenstein_charge_zero {ι : Type*} (P : ChordFamily ι 3) (j : ι)
    (i : Fin 4) (hi : i ≠ 3) : P.charge j i = 0 := by
  have h5 : P.charge j 1 = 0 := by
    by_contra! h
    have hfalse := split_of_nonzero_charge P (by decide +kernel) j 1 (by decide) h
    exact (by decide : SplitTest 3 (denominatorPrime 1) ≠ true) hfalse
  have h17 : P.charge j 2 = 0 := by
    by_contra! h
    have hfalse := split_of_nonzero_charge P (by decide +kernel) j 2 (by decide) h
    exact (by decide : SplitTest 3 (denominatorPrime 2) ≠ true) hfalse
  fin_cases i
  · simp [charge]
  · exact h5
  · exact h17
  · exact (hi rfl).elim

/-- Only one charge coordinate survives in an Eisenstein block. Its
minimal dense circuit would have at most two chords and length at most six. -/
theorem eisenstein_block_density {k : ℕ} (P : ChordFamily (Fin k) 3)
    (hb : ∀ j, |P.charge j 3| ≤ 3) (q : ℤ) (hq : ∑ j, P.angle j = (q : ℝ)*π/2) :
    (k : ℝ) ≤ 49*(∑ j, P.angle j) := by
  by_contra! hdense
  let gain (j : Fin k) : ℝ := 1-49*P.angle j
  let v (j : Fin k) (_ : Fin 1) : ℝ := P.charge j 3
  have hrel : DenseRelation v gain Finset.univ (fun _ => 1) := by
    refine ⟨fun _ _ => zero_lt_one, fun c => ?_, ?_⟩
    · have hc := P.charge_balance (by decide) q hq 3
      simp only [v, one_mul]
      exact_mod_cast hc
    · simp only [gain, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact sub_pos.mpr hdense
  obtain ⟨n, hn, f, w, hw, hmin⟩ := dense_support_reindex v gain Finset.univ (fun _ => 1) hrel
  let Q := P.reindex f
  let V (j : Fin n) (i : Fin 3) := Q.charge j i.succ
  have hfull {s : Finset (Fin n)} {m : Fin n → ℝ}
      (h : DenseRelation (v ∘ f) (gain ∘ f) s m) :
      DenseRelation (fun j c => (V j c : ℝ)) (gain ∘ f) s m := by
    refine ⟨h.1, ?_, h.2.2⟩
    intro i
    by_cases hi : i.succ = 3
    · have h' : ∑ j ∈ s, m j * (Q.charge j 3 : ℝ) = 0 := h.2.1 0
      simpa only [V, hi] using h'
    · simp [V, Q.eisenstein_charge_zero _ _ hi]
  have hminimal : ∀ s ⊂ (Finset.univ : Finset (Fin n)), ¬
      ∃ z : Fin n → ℝ, DenseRelation (fun j i => (V j i : ℝ)) (gain ∘ f) s z := by
    intro s hs h
    obtain ⟨z, hz⟩ := h
    apply hmin s hs
    refine ⟨z, hz.1, fun _ => ?_, hz.2.2⟩
    exact hz.2.1 2
  have hbound (j : Fin n) (i : Fin 3) : |V j i| ≤ 3 := by
    by_cases hi : i.succ = 3
    · have h' : |Q.charge j 3| ≤ 3 := hb (f j)
      simpa only [V, hi] using h'
    · simp [V, Q.eisenstein_charge_zero _ _ hi]
  obtain ⟨m, hm, hmLen⟩ := small_circuit_weights V (gain ∘ f) w (hfull hw) hminimal hbound
    (by omega)
  rw [if_pos hn] at hmLen
  obtain ⟨hzero, hangle, hover⟩ := Q.weighted_gain_data m hm
  have hquant : ∃ q : ℤ, (∑ j, (m j : ℝ) * Q.angle j) = (q : ℝ)*π/6 := by
    rcases Q.weighted_angles (by decide +kernel) (by decide) m hzero with ⟨q, hq', _⟩ | ⟨_, h⟩
    · refine ⟨3*q, ?_⟩
      rw [hq']
      push_cast
      ring
    · exact h
  exact (not_lt_of_ge (eisenstein_small_circuit_bound hangle hquant hmLen)) hover

end ChordFamily

end A398490
