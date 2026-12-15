import Mathlib

/-! Interval bounds for Sun's shifted sum, in any finite dimension.
The geometric estimate follows our three-prime proof for MO 315770. -/
namespace ShiftedBoxes
open Finset
def R (p a : ℕ) : ℚ := ∑ i ∈ range (a+1), 1 / (p:ℚ)^i

def U (p a : ℕ) (fixed : Bool) : ℚ :=
  if fixed then R p a else (p:ℚ)/(p-1:ℚ)

lemma cap {p i a : ℕ} (hp : 1 < p) (e : Bool) (he : e = false ∨ i = a) :
    R p a ≤ U p i e := by
  cases e
  · have h : (1:ℚ) < p := by exact_mod_cast hp
    have h0 : (0:ℚ) < p := by linarith
    have hh : (p:ℚ)⁻¹ < 1 := (inv_lt_one₀ h0).mpr h
    simp only [U, Bool.false_eq_true, if_false, R, one_div, ← inv_pow]
    rw [geom_sum_eq hh.ne]
    apply (div_le_iff_of_neg (sub_neg.mpr hh)).mpr
    have hp1 : (0:ℚ) < p-1 := by linarith
    rw [show (p:ℚ) / (p-1:ℚ) * ((p:ℚ)⁻¹-1) = -1 by field_simp; ring]
    linarith [pow_pos (inv_pos.mpr h0) (a+1)]
  · simp [U, he.resolve_left (by decide)]

variable {n : ℕ}

def grid (a : Fin n → ℕ) := Fintype.piFinset (fun j => range (a j + 1))

def term (p x : Fin n → ℕ) : ℚ := ∏ j, (p j : ℚ) ^ x j

def shifted (p a : Fin n → ℕ) : ℚ := ∑ x ∈ grid a, 1 / (term p x + 1)

lemma subset {a b : Fin n → ℕ} (h : a ≤ b) : grid a ⊆ grid b := by
  intro x hx
  simp only [grid, Fintype.mem_piFinset, mem_range] at hx ⊢
  exact fun j => (hx j).trans_le (Nat.add_le_add_right (h j) _)

lemma lower {p q a b : Fin n → ℕ} (h : a ≤ b)
    (pq : ∀ j, p j ≤ q j ∨ a j = 0) : shifted q a ≤ shifted p b := by
  unfold shifted
  apply le_trans (b := ∑ x ∈ grid a, 1 / (term p x + 1))
  · apply sum_le_sum
    intro x hx
    apply one_div_le_one_div_of_le
    · unfold term
      positivity
    apply add_le_add_left
    apply prod_le_prod (by intros; positivity)
    intro j _
    rcases pq j with hj|hj
    · gcongr
    · have h0 := mem_range.mp ((Fintype.mem_piFinset.mp hx) j)
      rw [show x j = 0 by omega]
      simp
  · exact sum_le_sum_of_subset_of_nonneg (subset h) (by intros; unfold term; positivity)

lemma unshifted (p a : Fin n → ℕ) :
    (∏ j, R (p j) (a j)) = ∑ x ∈ grid a, 1 / term p x := by
  unfold R grid term
  rw [prod_univ_sum (κ := fun _ : Fin n => ℕ) (fun j => range (a j+1))
    (fun j k => 1 / (p j : ℚ)^k)]
  simp

lemma upper {p a b : Fin n → ℕ} (hp : ∀ j, 1 < p j) (h : a ≤ b)
    (fixed : Fin n → Bool) (hf : ∀ j, fixed j = false ∨ a j = b j) :
    shifted p b ≤ shifted p a + (∏ j, U (p j) (a j) (fixed j)) -
      ∏ j, R (p j) (a j) := by
  have grow : (∏ j, R (p j) (a j)) - shifted p a ≤
      (∏ j, R (p j) (b j)) - shifted p b := by
    unfold shifted
    rw [unshifted, unshifted, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum_of_subset_of_nonneg (subset h)
    intro x _ _
    have pos : 0 < term p x := by
      apply prod_pos
      intro j _
      have h0 : 0 < p j := Nat.zero_lt_of_lt (hp j)
      positivity
    exact sub_nonneg.mpr (one_div_le_one_div_of_le pos (by linarith))
  have bound : (∏ j, R (p j) (b j)) ≤ ∏ j, U (p j) (a j) (fixed j) := by
    apply prod_le_prod
    · intro j _
      exact sum_nonneg (by intros; positivity)
    · exact fun j _ => cap (hp j) _ (hf j)
  linarith only [grow, bound]

/-- At the lower corner drop every axis with no finite prime upper bound.
At the upper corner allow the exponents on unfixed axes to tend to infinity. -/
theorem exclude {p lo hi a m l : Fin n → ℕ} {fixed : Fin n → Bool}
    (hp : ∀ j, 1 < lo j) (hlo : lo ≤ p) (hhi : ∀ j, p j ≤ hi j ∨ l j = 0)
    (hl : l ≤ m) (hm : m ≤ a) (hf : ∀ j, fixed j = false ∨ m j = a j)
    (w : ℤ) (left : (w : ℚ) < shifted hi l)
    (right : shifted lo m + (∏ j, U (lo j) (m j) (fixed j)) -
      (∏ j, R (lo j) (m j)) < (w : ℚ) + 1) :
    ∀ z : ℤ, shifted p a ≠ z := by
  intro z hz
  have low := left.trans_le (lower (hl.trans hm) hhi)
  have high := (lower (le_refl a) (fun j => Or.inl (hlo j))).trans_lt
    ((upper hp hm fixed hf).trans_lt right)
  rw [hz] at low high
  have : w < z := by exact_mod_cast low
  have : z < w + 1 := by exact_mod_cast high
  omega

#print axioms exclude

def value (p a : Fin n → ℕ) := ∏ j, p j ^ a j

variable {p : Fin n → ℕ} (hp : ∀ j, (p j).Prime) (inj : Function.Injective p)
include hp

lemma nz (a : Fin n → ℕ) : value p a ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hp j).ne_zero

lemma outside (a : Fin n → ℕ) (q : ℕ) (h : q ∉ Set.range p) :
    (value p a).factorization q = 0 := by
  unfold value
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  apply sum_eq_zero
  intro j _
  have ne : p j ≠ q := fun e => h ⟨j,e⟩
  simp [Nat.factorization_pow, (hp j).factorization, Ne.symm ne]

include inj

lemma coord (a : Fin n → ℕ) (i : Fin n) : (value p a).factorization (p i) = a i := by
  unfold value
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero),
    sum_eq_single_of_mem i (mem_univ i), Nat.factorization_pow_self (hp i)]
  intro j _ hj
  have ne : p j ≠ p i := fun e => hj (inj e)
  simp [Nat.factorization_pow, (hp j).factorization, Ne.symm ne]

theorem divisors (a : Fin n → ℕ) :
    shifted p a = ∑ d ∈ (value p a).divisors, 1 / ((d : ℚ) + 1) := by
  apply sum_bij (fun x _ => value p x)
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_dvd _ _ ?_, nz hp a⟩
    intro j _
    exact pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hx j)))
  · intro x _ y _ e
    funext j
    rw [← coord hp inj x j, ← coord hp inj y j, e]
  · intro d hd
    have nd : d ≠ 0 := by
      intro e
      have hdvd := (Nat.mem_divisors.mp hd).1
      rw [e, zero_dvd_iff] at hdvd
      exact nz hp a hdvd
    have le := (Nat.factorization_le_iff_dvd nd (nz hp a)).mpr (Nat.mem_divisors.mp hd).1
    let x := fun j => d.factorization (p j)
    refine ⟨x, Fintype.mem_piFinset.mpr ?_, Nat.eq_of_factorization_eq (nz hp x) nd ?_⟩
    · intro j
      exact mem_range.mpr (Nat.lt_succ_of_le ((le (p j)).trans_eq (coord hp inj a j)))
    · intro q
      by_cases h : q ∈ Set.range p
      · obtain ⟨j,rfl⟩ := h
        exact coord hp inj x j
      · rw [outside hp x q h]
        exact (Nat.eq_zero_of_le_zero ((le q).trans_eq (outside hp a q h))).symm
  · intro x _
    simp [value, term]

#print axioms divisors
end ShiftedBoxes
