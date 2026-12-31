import OMAStatements.S_oeis_a129759_c2

namespace OMA.S_oeis_a129759_c2

/-! Theorem 5.1 is an explicit hypothesis below. The proof here checks
the translation between the two definitions of Landau's function. -/

open Finset

lemma remove_ones {n : ℕ} (p : Nat.Partition n) :
    (p.parts.filter (fun v => 2 ≤ v)).lcm = p.parts.lcm := by
  apply Nat.dvd_antisymm
  · exact Multiset.lcm_dvd.mpr fun _ hv =>
      Multiset.dvd_lcm (Multiset.mem_filter.mp hv).1
  · refine Multiset.lcm_dvd.mpr fun v hv => ?_
    have hp : 0 < v := p.parts_pos hv
    by_cases h : 2 ≤ v
    · exact Multiset.dvd_lcm (Multiset.mem_filter.mpr ⟨hv, h⟩)
    · have h1 : v = 1 := by omega
      exact h1.symm ▸ one_dvd _

noncomputable def maxOrder (α : Type) [Fintype α] [DecidableEq α] : ℕ :=
  univ.sup (fun σ : Equiv.Perm α => orderOf σ)

theorem identification (α : Type) [Fintype α] [DecidableEq α] :
    landau (Fintype.card α) = maxOrder α := by
  unfold landau maxOrder
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    let m := p.parts.filter (fun v => 2 ≤ v)
    have hm : m.sum ≤ Fintype.card α := by
      have h := Multiset.filter_le (fun v : ℕ => 2 ≤ v) p.parts
      obtain ⟨t, ht⟩ := exists_add_of_le h
      have ht' : p.parts = m + t := ht
      have he := p.parts_sum
      rw [ht', Multiset.sum_add] at he
      omega
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff α).mpr
      (show m.sum ≤ Fintype.card α ∧ ∀ x ∈ m, 2 ≤ x from
        ⟨hm, fun _ hx => (Multiset.mem_filter.mp hx).2⟩)
    have he : orderOf σ = p.parts.lcm := by
      rw [← Equiv.Perm.lcm_cycleType, hσ]
      exact remove_ones p
    rw [← he]
    exact le_sup (f := fun τ : Equiv.Perm α => orderOf τ) (mem_univ σ)
  · refine Finset.sup_le fun σ _ => ?_
    have he : σ.partition.parts.lcm = orderOf σ := by
      rw [← remove_ones σ.partition, Equiv.Perm.filter_parts_partition_eq_cycleType,
        Equiv.Perm.lcm_cycleType]
    rw [← he]
    exact le_sup (f := fun p : Nat.Partition _ => p.parts.lcm) (mem_univ σ.partition)

theorem max_order_fin (n : ℕ) : landau n = maxOrder (Fin n) := by
  simpa only [Fintype.card_fin] using identification (Fin n)

theorem permutation_max (n : ℕ) :
    IsGreatest {m : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = m} (landau n) := by
  rw [max_order_fin]
  constructor
  · obtain ⟨σ, _, he⟩ := Finset.univ.exists_mem_eq_sup
      (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty) orderOf
    exact ⟨σ, he.symm⟩
  · rintro m ⟨σ, rfl⟩
    exact le_sup (f := fun τ : Equiv.Perm (Fin n) => orderOf τ) (mem_univ σ)

theorem n_le {n : ℕ} (h : 0 < n) : n ≤ landau n := by
  let p : Nat.Partition n := ⟨{n}, by simpa using h, by simp⟩
  have e : p.parts.lcm = n := by simp [p]
  exact e.ge.trans (show p.parts.lcm ≤ landau n from
    Finset.le_sup (f := fun p : Nat.Partition n => p.parts.lcm) (Finset.mem_univ p))

theorem prime_max {n : ℕ} (hn : 1 < n) :
    IsGreatest {p : ℕ | p.Prime ∧ p ∣ landau n} (a n) := by
  have h : 1 < landau n := hn.trans_le (n_le (by omega))
  have hz : landau n ≠ 0 := by omega
  rw [a, if_neg (by omega : landau n ≠ 1)]
  constructor
  · obtain ⟨p, hp, he⟩ := (landau n).primeFactors.exists_mem_eq_sup
      (Nat.nonempty_primeFactors.mpr h) id
    rw [he]
    exact ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩
  · rintro p ⟨hp, hd⟩
    exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hd, hz⟩)

lemma nontrivial {n : ℕ} (hn : 2 ≤ n) : 1 < landau n :=
  lt_of_lt_of_le hn (n_le (by omega))

/-- The normalized estimate (5.1) and the stated largest prime at 215. -/
def Published : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (((maxOrder (Fin n)).primeFactors.sup id : ℕ) : ℝ) /
      Real.sqrt ((n : ℝ) * Real.log n) ≤
    (43 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)

theorem from_paper (h : Published) :
    ∀ n : ℕ, 4 < n → (a n : ℝ) ≤
      ((43 : ℝ) / Real.sqrt ((215 : ℝ) * Real.log 215)) *
        Real.sqrt ((n : ℝ) * Real.log n) := by
  intro n hn
  have hpos : 0 < Real.sqrt ((n : ℝ) * Real.log n) := by
    have hu : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos hu))
  rw [a, if_neg (nontrivial (n := n) (by omega)).ne', max_order_fin]
  exact (div_le_iff₀ hpos).mp (h n hn.le)

/-- Deléglise and Nicolas, Theorem 5.1, with the value at 215 inserted. -/
def RatioBound : Prop := ∀ n : ℕ, 4 ≤ n → ∀ g p : ℕ,
    IsGreatest {m : ℕ | ∃ σ : Equiv.Perm (Fin n), orderOf σ = m} g →
    IsGreatest {q : ℕ | q.Prime ∧ q ∣ g} p →
    (p : ℝ) / Real.sqrt ((n : ℝ) * Real.log n) ≤
      43 / Real.sqrt (215 * Real.log 215)

theorem transfer (h : RatioBound) : type_of% @OMA.S_oeis_a129759_c2.main := by
  intro n hn
  have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have pos : 0 < Real.sqrt ((n : ℝ) * Real.log n) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (Real.log_pos h1))
  exact (div_le_iff₀ pos).mp
    (h n (by omega) _ _ (permutation_max n) (prime_max (by omega)))


/-- The window test in landau.cpp. B is a nondecreasing restricted maximum. -/
structure Window (B : ℕ → ℕ) (k N : ℕ) : Prop where
  positive : ∀ i, i ≤ N → 0 < B i
  mono : ∀ i j, i ≤ j → j ≤ N → B i ≤ B j
  growth : ∀ i, i + k ≤ N → 2 * k * B i ≤ B (i + k)

namespace Window

variable {B : ℕ → ℕ} {k N : ℕ}

theorem one_factor (h : Window B k N) (hk : 0 < k)
    (q : ℕ) (hq : k ≤ q) (i : ℕ) (hi : i + q ≤ N) :
    q * B i < B (i + q) := by
  by_cases small : q < 2 * k
  · have step := h.growth i (by omega)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (h.positive i (by omega)))
      (step.trans (h.mono _ _ (by omega) hi))
  · have ih := one_factor h hk (q - k) (by omega) i (by omega)
    have hq' : q ≤ 2 * k * (q - k) := by
      have := Nat.mul_le_mul_right (q - k) (show 2 ≤ 2 * k by omega)
      omega
    calc
      q * B i ≤ (2 * k * (q - k)) * B i := Nat.mul_le_mul_right _ hq'
      _ = 2 * k * ((q - k) * B i) := Nat.mul_assoc _ _ _
      _ < 2 * k * B (i + (q - k)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ ≤ B (i + q) := by
        have e : i + (q - k) + k = i + q := by omega
        simpa only [e] using h.growth (i + (q - k)) (by omega)
termination_by q

/-- Adding any nonempty list of omitted prime powers is strictly suboptimal.
    The input m may include unused capacity. -/
theorem omitted (h : Window B k N) (hk : 0 < k) (l : List ℕ)
    (large : ∀ q ∈ l, k ≤ q) (ne : l ≠ []) (m r : ℕ)
    (cap : m + l.sum ≤ N) (bound : r ≤ B m) :
    r * l.prod < B (m + l.sum) := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons q t ih =>
    have hq := large q List.mem_cons_self
    rw [List.sum_cons] at cap
    have low : r * t.prod ≤ B (m + t.sum) := by
      by_cases ht : t = []
      · simpa [ht] using bound
      · exact (ih (fun u hu => large u (List.mem_cons_of_mem _ hu)) ht (by omega)).le
    rw [List.sum_cons, List.prod_cons, show m + (q + t.sum) = m + t.sum + q by omega,
      mul_left_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left q low) (h.one_factor hk q hq _ (by omega))

end Window

#print axioms Window.one_factor
#print axioms Window.omitted
#print axioms remove_ones
#print axioms identification
#print axioms max_order_fin
#print axioms permutation_max
#print axioms n_le
#print axioms prime_max
#print axioms nontrivial
#print axioms from_paper
#print axioms transfer

end OMA.S_oeis_a129759_c2
