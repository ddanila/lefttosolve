import Mathlib

namespace A289194

def IsolatedOne (x i : ℕ) : Prop :=
  x.testBit (i + 1) = true ∧ x.testBit i = false ∧ x.testBit (i + 2) = false

private theorem preserve_bit {a b k i : ℕ} (hi : i < k) :
    (a + 2^k * b).testBit i = a.testBit i := by
  have hm : (a + 2^k * b) % 2^k = a % 2^k := by
    simp [Nat.add_mod]
  have h := congrArg (fun n : ℕ => n.testBit i) hm
  change ((a + 2^k * b) % 2^k).testBit i = (a % 2^k).testBit i at h
  simpa only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] using h

private theorem isolated_square_block {a m K : ℕ} (hm : 0 < m) (ha : m * a < 2^K) :
    ∃ i, IsolatedOne (m * (a + 2^(K+1) * m)) i := by
  obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  let j := K + 1 + 2 * k
  have hk : K ≤ j - 1 := by dsimp [j]; omega
  have hsmall : m * a < 2^(j-1) :=
    ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
  have heq : m * (a + 2^(K+1) * m) = 2^j * (u*u) + m*a := by
    rw [Nat.mul_add, add_comm]
    congr 1
    dsimp [j]
    rw [show 2*k = k+k by omega, pow_add, pow_add, he]
    ring
  have hu2 : (u*u) % 4 = 1 := by
    have huodd := Nat.odd_iff.mp hu
    have hr : u % 4 < 4 := Nat.mod_lt _ (by decide)
    have hmod : u % 4 % 2 = u % 2 := Nat.mod_mod_of_dvd _ (by decide)
    have cases : u % 4 = 1 ∨ u % 4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases cases with h | h <;> simp [h]
  have bone0 : (1 : ℕ).testBit 0 = true := by decide
  have bone1 : (1 : ℕ).testBit 1 = false := by decide
  have b0 : (u*u).testBit 0 = true := by
    have h := congrArg (fun n : ℕ => n.testBit 0) hu2
    change ((u*u) % 2^2).testBit 0 = (1 : ℕ).testBit 0 at h
    simpa only [Nat.testBit_mod_two_pow, show 0 < (2 : ℕ) by decide, decide_true, Bool.true_and, bone0] using h
  have b1 : (u*u).testBit 1 = false := by
    have h := congrArg (fun n : ℕ => n.testBit 1) hu2
    change ((u*u) % 2^2).testBit 1 = (1 : ℕ).testBit 1 at h
    simpa only [Nat.testBit_mod_two_pow, show 1 < (2 : ℕ) by decide, decide_true, Bool.true_and, bone1] using h
  have hj : 0 < j := by dsimp [j]; omega
  have hsmall' : m*a < 2^j :=
    hsmall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨j-1, ?_⟩
  unfold IsolatedOne
  rw [heq, Nat.sub_add_cancel hj]
  simp only [Nat.testBit_two_pow_mul_add _ hsmall']
  have he1 : j - 1 + 2 - j = 1 := by omega
  have hlt : j - 1 < j := by omega
  have hnlt : ¬ j - 1 + 2 < j := by omega
  simp [hlt, hnlt, he1, b0, b1, Nat.testBit_lt_two_pow hsmall]

/-- No finite list of positive multipliers covers all positive inputs. -/
theorem finite_multipliers_miss (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) :
    ∃ a K : ℕ, 0 < a ∧ ∀ m ∈ ms, ∃ i, i+2 < K ∧ IsolatedOne (m*a) i := by
  induction ms with
  | nil => exact ⟨1, 0, by decide, by simp⟩
  | cons m ms ih =>
    obtain ⟨a, K, ha, hprev⟩ := ih (fun n hn => hpos n (List.mem_cons_of_mem _ hn))
    let L := K + m*a
    have hKL : K ≤ L := Nat.le_add_right _ _
    have hsize : m*a < 2^L :=
      (m*a).lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    let b := a + 2^(L+1)*m
    obtain ⟨i, hi⟩ := isolated_square_block (hpos m (by simp)) hsize
    refine ⟨b, max K (i+3), by dsimp [b]; omega, ?_⟩
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨i, (show i+2 < i+3 by omega).trans_le (le_max_right _ _), hi⟩
    · obtain ⟨j, hj, hjbits⟩ := hprev n hn
      refine ⟨j, hj.trans_le (le_max_left _ _), ?_⟩
      have he : n*b = n*a + 2^(L+1)*(n*m) := by dsimp [b]; ring
      unfold IsolatedOne at *
      rw [he, preserve_bit (by omega : j+1 < L+1), preserve_bit (by omega : j < L+1),
        preserve_bit (by omega : j+2 < L+1)]
      exact hjbits

#print axioms finite_multipliers_miss

end A289194
