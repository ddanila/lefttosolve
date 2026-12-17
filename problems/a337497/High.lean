import Mathlib

namespace HighDigits
open Finset

lemma locate (b : ℕ) (hb : 1 < b) (k J : ℕ)
    (h : b-1 ∈ (Nat.digits b k).drop J) :
    ∃ j ≥ J, (k / b^j) % b = b-1 := by
  induction k using Nat.strong_induction_on generalizing J with
  | h k ih =>
    have hk : k ≠ 0 := by intro e; simp [e] at h
    rw [Nat.digits_eq_cons_digits_div hb hk] at h
    have step (i : ℕ) (hi : b-1 ∈ (Nat.digits b (k/b)).drop i) :
        ∃ j ≥ i+1, (k / b^j) % b = b-1 := by
      obtain ⟨j,hj,e⟩ := ih (k/b) (Nat.div_lt_self (by omega) hb) i hi
      exact ⟨j+1,by omega,by rwa [pow_succ', ← Nat.div_div_eq_div_mul]⟩
    cases J with
    | succ i => exact step i (by simpa using h)
    | zero =>
      simp only [List.drop_zero,List.mem_cons] at h
      rcases h with e|h
      · exact ⟨0,le_rfl,by simpa using e.symm⟩
      obtain ⟨j,_,e⟩ := step 0 (by simpa using h)
      exact ⟨j,Nat.zero_le _,e⟩

def Hit (k b j t : ℕ) := k < t * b^(j+1) ∧ t * b^(j+1) ≤ k + b^j

lemma hit {k b j : ℕ} (hb : 1 < b) (e : (k / b^j) % b = b-1) :
    Hit k b j (k / b^(j+1) + 1) := by
  have hp : 0 < b^j := by positivity
  have a := Nat.mod_add_div (k/b^j) b
  rw [e,Nat.div_div_eq_div_mul,← pow_succ] at a
  have z : (k / b^(j+1) + 1) * b = k / b^j + 1 := by
    rw [Nat.add_mul,one_mul,mul_comm]; omega
  unfold Hit
  have ident : (k / b^(j+1) + 1) * b^(j+1) = b^j * (k / b^j) + b^j := by
    calc
      _ = ((k / b^(j+1) + 1) * b) * b^j := by ring
      _ = _ := by rw [z]; ring
  rw [ident]
  have decomp := Nat.mod_add_div k (b^j)
  constructor
  · rw [Nat.add_comm (b^j * _)]
    exact lt_of_eq_of_lt decomp.symm (Nat.add_lt_add_right (Nat.mod_lt k hp) _)
  · exact Nat.add_le_add_right (Nat.mul_div_le k (b^j)) _

lemma ordered {k b c j t : ℕ} (h : Hit k b j t) (bc : b < c) :
    ¬ Hit k c j t := by
  intro hc
  have ht : 1 ≤ t := by
    by_contra! h0
    have : t = 0 := by omega
    simp [Hit,this] at h
  have p := Nat.pow_le_pow_left bc.le j
  have l : t * b^(j+1) + c^j ≤ t * c^(j+1) := by
    rw [pow_succ,pow_succ]
    calc
      _ ≤ t * (c^j*b) + t*c^j :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)) (Nat.le_mul_of_pos_left _ ht)
      _ = t * (c^j*(b+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bc)
  unfold Hit at *
  omega

/-- Count bases at least B with a maximal digit in position J or higher. -/
theorem high_count (k B J : ℕ) (hB : 2 ≤ B) :
    ((Icc B (k+1)).filter fun b => b-1 ∈ (Nat.digits b k).drop J).card ≤
      (Nat.log B k + 1 - J) * (k / B^(J+1) + 1) := by
  let S := (Icc B (k+1)).filter fun b => b-1 ∈ (Nat.digits b k).drop J
  have info (b : ℕ) (hb : b ∈ S) : B ≤ b ∧ ∃ j ≥ J, (k / b^j) % b = b-1 := by
    obtain ⟨le,mem⟩ := mem_filter.mp hb
    have := (mem_Icc.mp le).1
    exact ⟨this,locate b (by omega) k J mem⟩
  have pick (b : ℕ) : ∃ j, b ∈ S → J ≤ j ∧ (k / b^j) % b = b-1 := by
    by_cases h : b ∈ S
    · obtain ⟨j,hj,e⟩ := (info b h).2
      exact ⟨j,fun _ => ⟨hj,e⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using pick
  let g (b : ℕ) := (f b,k / b^(f b+1))
  have hs (b : ℕ) (hb : b ∈ S) : Hit k b (g b).1 ((g b).2+1) :=
    hit (by have := (info b hb).1; omega) (hf b hb).2
  let T := Icc J (Nat.log B k) ×ˢ range (k / B^(J+1) + 1)
  have bound : S.card ≤ T.card := by
    apply card_le_card_of_injOn g
    · intro b hb
      have bb := (info b hb).1
      obtain ⟨lo,e⟩ := hf b hb
      have le : B^(f b) ≤ b^(f b) := Nat.pow_le_pow_left bb _
      have d : 1 ≤ k / b^(f b) := by have := Nat.mod_le (k / b^(f b)) b; omega
      have high : b^(f b) ≤ k := by
        simpa using (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < b) (f b))).mp d
      apply mem_product.mpr
      refine ⟨mem_Icc.mpr ⟨lo,Nat.le_log_of_pow_le hB (le.trans high)⟩,mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_left
        ((Nat.pow_le_pow_right (by omega : 0 < B) (Nat.succ_le_succ lo)).trans
          (Nat.pow_le_pow_left bb _)) (pow_pos (by omega : 0 < B) _))
    · intro b hb c hc eq
      have x := hs b hb
      have y := hs c hc
      rw [eq] at x
      exact le_antisymm (le_of_not_gt fun h => ordered y h x)
        (le_of_not_gt fun h => ordered x h y)
  simpa [T,Nat.card_Icc] using bound

/-- Above the (J+2)-nd root of k only two positions can contribute. -/
theorem two_positions (k B J : ℕ) (hB : 2 ≤ B) (hk : k < B^(J+2)) :
    ((Icc B (k+1)).filter fun b => b-1 ∈ (Nat.digits b k).drop J).card ≤
      2 * (k / B^(J+1) + 1) := by
  apply (high_count k B J hB).trans
  apply Nat.mul_le_mul_right
  have : Nat.log B k < J+2 := by
    by_cases zero : k = 0
    · simp [zero]
    exact (Nat.log_lt_iff_lt_pow hB zero).mpr hk
  omega

#print axioms high_count
#print axioms two_positions
end HighDigits
