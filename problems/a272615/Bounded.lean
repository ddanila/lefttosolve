import OMAStatements.S_oeis_a272615

namespace A272615Bounded
open OMA.S_oeis_a272615

private def lowCheck (base : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, previous, n =>
    if n = 0 then true
    else decide (previous ≤ n % base) && lowCheck base fuel (n % base) (n / base)

private theorem lowCheck_sound {base : ℕ} (hbase : 1 < base) (fuel previous n : ℕ)
    (sorted : (Nat.digits base n).Pairwise (· ≤ ·))
    (bounds : ∀ digit ∈ Nat.digits base n, previous ≤ digit) :
    lowCheck base fuel previous n = true := by
  induction fuel generalizing previous n with
  | zero => rfl
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [lowCheck, hn]
    rw [Nat.digits_eq_cons_digits_div hbase hn] at sorted bounds
    obtain ⟨tailBounds, tailSorted⟩ := List.pairwise_cons.mp sorted
    simp only [lowCheck, if_neg hn, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨bounds _ (List.mem_cons_self ..), ih _ _ tailSorted tailBounds⟩

private def allowed : List ℕ := [1, 2, 3, 4, 8, 12, 63, 240]

private def checkPair (a b : ℕ) : Bool :=
  let n := 2 ^ a - 2 ^ b
  !(lowCheck 3 17 0 n && lowCheck 4 17 0 n) || allowed.contains n

private def block (start : ℕ) : Bool :=
  (List.range 25).all fun offset =>
    let a := start + offset
    (List.range a).all fun b => checkPair a b

private theorem checkPair_sound {a b : ℕ} (h : checkPair a b = true)
    (h3 : DigitsDescending 3 (2 ^ a - 2 ^ b))
    (h4 : DigitsDescending 4 (2 ^ a - 2 ^ b)) :
    2 ^ a - 2 ^ b ∈ allowed := by
  have p3 := lowCheck_sound (base := 3) (by decide) 17 0 (2 ^ a - 2 ^ b)
    (List.pairwise_reverse.mp h3) (fun _ _ => Nat.zero_le _)
  have p4 := lowCheck_sound (base := 4) (by decide) 17 0 (2 ^ a - 2 ^ b)
    (List.pairwise_reverse.mp h4) (fun _ _ => Nat.zero_le _)
  simpa [checkPair, p3, p4] using h

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem block_0 : block 0 = true := by decide +kernel
private theorem block_1 : block 25 = true := by decide +kernel
private theorem block_2 : block 50 = true := by decide +kernel
private theorem block_3 : block 75 = true := by decide +kernel
private theorem block_4 : block 100 = true := by decide +kernel
private theorem block_5 : block 125 = true := by decide +kernel
private theorem block_6 : block 150 = true := by decide +kernel
private theorem block_7 : block 175 = true := by decide +kernel
private theorem block_8 : block 200 = true := by decide +kernel
private theorem block_9 : block 225 = true := by decide +kernel
private theorem block_10 : block 250 = true := by decide +kernel
private theorem block_11 : block 275 = true := by decide +kernel
private theorem block_12 : block 300 = true := by decide +kernel
private theorem block_13 : block 325 = true := by decide +kernel
private theorem block_14 : block 350 = true := by decide +kernel
private theorem block_15 : block 375 = true := by decide +kernel
private theorem block_16 : block 400 = true := by decide +kernel
private theorem block_17 : block 425 = true := by decide +kernel
private theorem block_18 : block 450 = true := by decide +kernel
private theorem block_19 : block 475 = true := by decide +kernel
private theorem block_20 : block 500 = true := by decide +kernel
private theorem block_21 : block 525 = true := by decide +kernel
private theorem block_22 : block 550 = true := by decide +kernel
private theorem block_23 : block 575 = true := by decide +kernel
private theorem block_24 : block 600 = true := by decide +kernel
private theorem block_25 : block 625 = true := by decide +kernel
private theorem block_26 : block 650 = true := by decide +kernel
private theorem block_27 : block 675 = true := by decide +kernel

private theorem allBlocks (index : Fin 28) : block (25 * index.val) = true := by
  fin_cases index
  · exact block_0
  · exact block_1
  · exact block_2
  · exact block_3
  · exact block_4
  · exact block_5
  · exact block_6
  · exact block_7
  · exact block_8
  · exact block_9
  · exact block_10
  · exact block_11
  · exact block_12
  · exact block_13
  · exact block_14
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27

theorem bounded_pair {a b : ℕ} (ha : a < 700) (hb : b < a)
    (h3 : DigitsDescending 3 (2 ^ a - 2 ^ b))
    (h4 : DigitsDescending 4 (2 ^ a - 2 ^ b)) :
    2 ^ a - 2 ^ b ∈ allowed := by
  let index : Fin 28 := ⟨a / 25, by omega⟩
  have hoffset : a % 25 < 25 := Nat.mod_lt _ (by decide)
  have heq : 25 * index.val + a % 25 = a := by
    dsimp [index]
    omega
  have hblock := allBlocks index
  unfold block at hblock
  have hs := List.all_eq_true.mp hblock (a % 25) (List.mem_range.mpr hoffset)
  dsimp only at hs
  rw [heq] at hs
  exact checkPair_sound (List.all_eq_true.mp hs b (List.mem_range.mpr hb)) h3 h4


private theorem binaryBlocks (ds : List ℕ) (bounded : ∀ d ∈ ds, d < 2)
    (sorted : ds.Pairwise (· ≤ ·)) :
    ∃ b k : ℕ, ds = List.replicate b 0 ++ List.replicate k 1 := by
  induction ds with
  | nil => exact ⟨0, 0, rfl⟩
  | cons digit rest ih =>
    obtain ⟨headSorted, tailSorted⟩ := List.pairwise_cons.mp sorted
    have digitBound := bounded digit (List.mem_cons_self ..)
    have tailBound (d : ℕ) (hd : d ∈ rest) := bounded d (List.mem_cons_of_mem _ hd)
    have cases : digit = 0 ∨ digit = 1 := by omega
    rcases cases with rfl | rfl
    · obtain ⟨b, k, hk⟩ := ih tailBound tailSorted
      exact ⟨b+1, k, by simp only [List.replicate_succ, List.cons_append, hk]⟩
    · have htail : rest = List.replicate rest.length 1 :=
        List.eq_replicate_length.mpr (fun d hd => by have := tailBound d hd; have := headSorted d hd; omega)
      refine ⟨0, rest.length + 1, ?_⟩
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ]
      exact congrArg (List.cons 1) htail

private theorem onesValue (k : ℕ) :
    Nat.ofDigits 2 (List.replicate k 1) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have positive : 0 < 2 ^ k := by positivity
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    omega

theorem binary_representation {n : ℕ} (hn : 0 < n) (sorted : DigitsDescending 2 n) :
    ∃ a b : ℕ, b < a ∧ n = 2 ^ a - 2 ^ b := by
  obtain ⟨b, k, digits⟩ := binaryBlocks (Nat.digits 2 n)
    (fun d hd => Nat.digits_lt_base (by decide) hd) (List.pairwise_reverse.mp sorted)
  have value : n = 2 ^ b * (2 ^ k - 1) := by
    have h := congrArg (Nat.ofDigits 2) digits
    simpa only [Nat.ofDigits_digits, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate, zero_add, onesValue] using h
  have hk : 0 < k := by
    by_contra h
    obtain rfl : k = 0 := by omega
    simp at value
    omega
  exact ⟨b+k, b, by omega, by rw [value, pow_add, Nat.mul_sub_left_distrib, Nat.mul_one]⟩

/-- The exact catalogue claim follows once the external exponent bound is formalized. -/
theorem root_of_exponent_bound
    (exponentBound : ∀ a b : ℕ, b < a →
      DigitsDescending 3 (2 ^ a - 2 ^ b) → DigitsDescending 4 (2 ^ a - 2 ^ b) →
      a < 700) : type_of% @OMA.S_oeis_a272615.main := by
  ext n
  constructor
  · intro hn
    obtain ⟨h2, h3, h4⟩ := hn
    by_cases zero : n = 0
    · simp [zero]
    obtain ⟨a, b, hb, rfl⟩ := binary_representation (Nat.pos_of_ne_zero zero) h2
    have mem := bounded_pair (exponentBound a b hb h3 h4) hb h3 h4
    simp [allowed] at mem ⊢
    tauto
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_ofPred_eq, DigitsDescending] <;> decide +kernel

#print axioms root_of_exponent_bound

end A272615Bounded
