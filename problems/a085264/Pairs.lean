import OMAStatements.S_oeis_a085264

namespace SquarePairs
open OMA.S_oeis_a085264

def pairs (m : ℕ) : Finset ℕ :=
  (Finset.Ico 1 m).filter fun r =>
    Odd r ∧ r.Coprime m ∧ Squarefree r ∧ Squarefree (2*m-r)

/-- Translate a square input to two coprime odd squarefree summands. -/
theorem square_count (m : ℕ) : representations (m^2) = (pairs m).card := by
  have eq (k : ℕ) (hk : k < m) :
      Squarefree (m^2-k^2) ↔ Odd (m-k) ∧ (m-k).Coprime m ∧
        Squarefree (m-k) ∧ Squarefree (2*m-(m-k)) := by
    have h : m^2-k^2 = (m-k)*(2*m-(m-k)) := by
      rw [show 2*m-(m-k) = m+k by omega, Nat.sub_mul]
      have h' : m*(m+k) + k^2 = m^2 + k*(m+k) := by ring
      omega
    rw [h, Nat.squarefree_mul_iff, Nat.coprime_sub_self_right (by omega),
      Nat.coprime_mul_iff_right, Nat.coprime_two_right]
    tauto
  unfold representations pairs
  rw [show (m^2).sqrt = m by rw [pow_two, Nat.sqrt_eq]]
  apply Finset.card_bij (fun k _ => m-k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have lt : k < m := by nlinarith [hk.2.2.1]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,
      (eq k lt).mp hk.2.2.2⟩
  · intro k hk j hj he
    simp only [Finset.mem_filter, Finset.mem_range] at hk hj
    omega
  · intro r hr
    obtain ⟨hr,hs⟩ := Finset.mem_filter.mp hr
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hr
    refine ⟨m-r,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,
      Nat.pow_lt_pow_left (by omega) (by decide), (eq _ (by omega)).mpr ?_⟩,by omega⟩
    rwa [Nat.sub_sub_self hi.le]

theorem prime_count {p : ℕ} (hp : p.Prime) :
    representations (p^2) = ((Finset.Ico 1 p).filter fun r =>
      Odd r ∧ Squarefree r ∧ Squarefree (2*p-r)).card := by
  rw [square_count, pairs]
  congr 1
  apply Finset.filter_congr
  intro r hr
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hr
  have h : r.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun hd => hi.not_ge (Nat.le_of_dvd lo hd))).symm
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,h,a.2⟩⟩

end SquarePairs
#print axioms SquarePairs.prime_count
