import OMAReductions.R_oeis_a271865_R1

/-!
Prefix discrepancy for A271865. The support idea is due to @DoyeonKim3604
in the Dec 12 desk notes. We use @thehalvo's R1 injectivity theorem.
-/

namespace A271865
open OMA.S_oeis_a271865 Finset

private theorem fixed (n j : ℕ) (h : j ≤ n) : state n j = state (j-1) j := by
  induction n with
  | zero => simp [show j = 0 by omega]
  | succ n ih =>
    simp only [state]
    rw [if_neg (by omega)]
    by_cases hj : j ≤ n
    · exact ih hj
    · rw [show j - 1 = n by omega]

private theorem half (n : ℕ) (hn : 5 ≤ n) : 2 * address n ≤ n + 2 := by
  have : (4*n).sqrt < n := Nat.sqrt_lt.mpr (by nlinarith)
  dsimp only [address]
  omega

private theorem support (n j : ℕ) : state n j ≤ max j (2*n+3) := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    cases n with
    | zero => simp [state]
    | succ n =>
      have hw : state n (address (n+1)) ≤ n + 4 := by
        by_cases hn : n < 4
        · interval_cases n <;> norm_num [state, address, Nat.dist]
        have ha := half (n+1) (by omega)
        rw [fixed n _ (by omega)]
        have hh := ih (address (n+1)-1) (by omega) (address (n+1))
        omega
      simp only [state]
      split
      · have := ih n (by omega) (2 * (n+2) + state n (address (n+1)) - 1 - j)
        omega
      · have := ih n (by omega) j
        omega

private theorem addr (t N : ℕ) (ht : t ≤ N) : address t ≤ N.sqrt + 2 := by
  have hs : (4*t).sqrt < 2*(N.sqrt+1) := by
    apply Nat.sqrt_lt.mpr
    have := Nat.lt_succ_sqrt N
    nlinarith
  dsimp only [address]
  omega

private theorem improve (N E : ℕ)
    (h : ∀ i ≤ N.sqrt+2, ∀ j, state i j ≤ max j (i+E)) :
    ∀ i ≤ N, ∀ j, state i j ≤ max j (i + (N.sqrt+2+E)) := by
  intro i hi
  induction i with
  | zero => intro j; simp [state]
  | succ i ih =>
    intro j
    have ha := addr (i+1) N hi
    have hw : state i (address (i+1)) ≤ N.sqrt+2+E := by
      by_cases hj : address (i+1) ≤ i
      · rw [fixed i _ hj]
        have := h (address (i+1)-1) (by omega) (address (i+1))
        omega
      · have := h i (by omega) (address (i+1))
        omega
    simp only [state]
    split
    · have := ih (by omega) (2 * (i+2) + state i (address (i+1)) - 1 - j)
      omega
    · have := ih (by omega) j
      omega

def budget (N : ℕ) := N.sqrt + 2 * (N.sqrt+2).sqrt + 9

theorem prefix_bound (N i : ℕ) (hi : i < N) : term i ≤ N + budget N := by
  have h := improve N (2 * (N.sqrt+2).sqrt + 7) (by
    intro j hj k
    have h := improve (N.sqrt+2) ((N.sqrt+2).sqrt+5) (by
      intro t ht l
      have := support t l
      omega) j hj k
    omega) i (by omega) (i+1)
  unfold term budget
  omega

private theorem positive (i j : ℕ) (hj : 0 < j) : 0 < state i j := by
  induction i generalizing j with
  | zero => exact hj
  | succ i ih =>
    simp only [state]
    split <;> apply ih <;> omega

/-- At most √N + O(N^(1/4)) labels up to N are missing after N outputs. -/
theorem discrepancy (N : ℕ) :
    ((Icc 1 N) \ (range N).image term).card ≤ budget N := by
  let A := (range N).image term
  have ha : A.card = N := by
    unfold A
    rw [card_image_of_injective _ OMA.R_oeis_a271865_R1.term_injective,
      card_range]
  have sub : Icc 1 N \ A ⊆ Icc 1 (N + budget N) \ A := by
    intro x hx
    simp only [mem_sdiff, mem_Icc] at *
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have inside : A ⊆ Icc 1 (N + budget N) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨positive i (i+1) (by omega), prefix_bound N i (mem_range.mp hi)⟩
  apply (card_le_card sub).trans
  rw [card_sdiff_of_subset inside, ha, Nat.card_Icc]
  omega

open Classical in
/-- A set of permanently omitted positive integers inherits the prefix bound. -/
theorem omitted (N : ℕ) :
    {x ∈ Icc 1 N | x ∉ Set.range term}.card ≤ budget N := by
  apply le_trans _ (discrepancy N)
  apply card_le_card
  intro x hx
  obtain ⟨hb, hmiss⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨hb, ?_⟩
  intro him
  obtain ⟨i, _, he⟩ := mem_image.mp him
  exact hmiss ⟨i, he⟩

#print axioms discrepancy
#print axioms omitted
end A271865
