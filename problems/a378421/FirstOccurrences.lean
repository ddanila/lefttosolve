import OddOutputs
import Witnesses

namespace A378421Proof

open OMA.S_oeis_a378421

private theorem first_at_iff (f : ℕ → ℤ) (rows : List (ℕ × ℤ))
    (hunique : (rows.map Prod.snd).Nodup)
    (hwitness : ∀ p ∈ rows, 2 ≤ p.1 ∧ 0 < p.2 ∧ f p.1 = p.2)
    (hcover : ∀ n, 2 ≤ n → 0 < f n → ∃ p ∈ rows, p.2 = f n ∧ p.1 ≤ n)
    (n : ℕ) (x : ℤ) : FirstAt f n x ↔ (n, x) ∈ rows := by
  constructor
  · rintro ⟨hn, hx, hval, hmin⟩
    obtain ⟨p, hp, hpval, hpbase⟩ := hcover n hn (hval ▸ hx)
    obtain ⟨hp2, _, hpf⟩ := hwitness p hp
    have heq : p.1 = n := by
      by_contra h
      exact hmin p.1 hp2 (by omega) (hpf.trans (hpval.trans hval))
    have hx' : p.2 = x := hpval.trans hval
    rwa [← heq, ← hx', Prod.eta]
  · intro hp
    obtain ⟨hn, hx, hval⟩ := hwitness (n, x) hp
    refine ⟨hn, hx, hval, ?_⟩
    intro k hk hkn hval'
    obtain ⟨p, hp', hpval, hpbase⟩ := hcover k hk (hval' ▸ hx)
    have hpair : p = (n, x) := List.inj_on_of_nodup_map hunique hp' hp (hpval.trans hval')
    rw [hpair] at hpbase
    exact (Nat.not_lt_of_ge hpbase) hkn

private theorem earlier_even :
    ∀ x ∈ evenOutputs, ∃ p ∈ primaryFirst.toFinset, p.2 = x ∧ p.1 ≤ 52 := by
  decide +kernel

private theorem earlier_primary (n : ℕ) (hn : 2 ≤ n) (hx : 0 < a376446 n) :
    ∃ p ∈ primaryFirst, p.2 = a376446 n ∧ p.1 ≤ n := by
  by_cases hn52 : n ≤ 52
  · obtain ⟨p, hp, hval, hindex⟩ := small_outputs n hn hn52 hx
    exact ⟨p, List.mem_toFinset.mp hp, hval, hindex⟩
  have h10 : n % 10 ≠ 0 := by
    intro h
    rw [a376446, if_pos h] at hx
    omega
  obtain h | h | h := classify n hn h10
  · obtain ⟨p, hp, hval, hindex⟩ := earlier_even _ h
    exact ⟨p, List.mem_toFinset.mp hp, hval, by omega⟩
  · exact ⟨(5, 5), by decide, h.symm, by omega⟩
  · obtain ⟨p, hp, hval, hindex⟩ := equalValuation_lower h
    have hsub : oddFirst ⊆ primaryFirst.toFinset := by decide +kernel
    exact ⟨p, List.mem_toFinset.mp (hsub hp), hval, hindex⟩

private theorem primary_to_combined :
    ∀ p ∈ primaryFirst.toFinset, ∃ q ∈ combinedFirst.toFinset,
      q.2 = p.2 ∧ q.1 ≤ p.1 := by
  decide +kernel

private theorem earlier_combined (n : ℕ) (hn : 2 ≤ n) (hx : 0 < combined n) :
    ∃ p ∈ combinedFirst, p.2 = combined n ∧ p.1 ≤ n := by
  by_cases h10 : n % 10 = 0
  · rw [combined, if_pos h10]
    by_cases he : n = 10
    · subst n
      exact ⟨(10, 1), by decide, by decide +kernel, by decide⟩
    · have hh : 20 ≤ n := by omega
      unfold a377124
      dsimp only
      split
      · exact ⟨(5, 5), by decide, rfl, by omega⟩
      · split
        · exact ⟨(20, 6), by decide, rfl, hh⟩
        · exact ⟨(10, 1), by decide, rfl, by omega⟩
  · rw [combined, if_neg h10] at hx ⊢
    obtain ⟨p, hp, hval, hbase⟩ := earlier_primary n hn hx
    obtain ⟨q, hq, hqval, hqbase⟩ := primary_to_combined p (List.mem_toFinset.mpr hp)
    exact ⟨q, List.mem_toFinset.mp hq, hqval.trans hval, hqbase.trans hbase⟩

private theorem primary_witness :
    ∀ p ∈ primaryFirst, 2 ≤ p.1 ∧ 0 < p.2 ∧ a376446 p.1 = p.2 := by
  intro p hp
  simp only [primaryFirst, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p

  · exact ⟨by decide, by decide, phase_2⟩

  · exact ⟨by decide, by decide, phase_3⟩

  · exact ⟨by decide, by decide, phase_4⟩

  · exact ⟨by decide, by decide, phase_5⟩

  · exact ⟨by decide, by decide, phase_6⟩

  · exact ⟨by decide, by decide, phase_7⟩

  · exact ⟨by decide, by decide, phase_9⟩

  · exact ⟨by decide, by decide, phase_11⟩

  · exact ⟨by decide, by decide, phase_13⟩

  · exact ⟨by decide, by decide, phase_16⟩

  · exact ⟨by decide, by decide, phase_18⟩

  · exact ⟨by decide, by decide, phase_19⟩

  · exact ⟨by decide, by decide, phase_27⟩

  · exact ⟨by decide, by decide, phase_28⟩

  · exact ⟨by decide, by decide, phase_32⟩

  · exact ⟨by decide, by decide, phase_33⟩

  · exact ⟨by decide, by decide, phase_52⟩

  · exact ⟨by decide, by decide, phase_101⟩

  · exact ⟨by decide, by decide, phase_301⟩

  · exact ⟨by decide, by decide, phase_701⟩

  · exact ⟨by decide, by decide, phase_901⟩

  · exact ⟨by decide, by decide, phase_3001⟩

  · exact ⟨by decide, by decide, phase_7001⟩

  · exact ⟨by decide, by decide, phase_9001⟩

  · exact ⟨by decide, by decide, phase_30001⟩

  · exact ⟨by decide, by decide, phase_70001⟩

  · exact ⟨by decide, by decide, phase_300001⟩

  · exact ⟨by decide, by decide, phase_700001⟩

private theorem combined_witness :
    ∀ p ∈ combinedFirst, 2 ≤ p.1 ∧ 0 < p.2 ∧ combined p.1 = p.2 := by
  intro p hp
  simp only [combinedFirst, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst p

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_2⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_3⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_4⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_5⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_6⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_7⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_9⟩

  · exact ⟨by decide, by decide, by decide +kernel⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_11⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_13⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_16⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_18⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_19⟩

  · exact ⟨by decide, by decide, by decide +kernel⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_27⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_28⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_32⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_33⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_101⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_301⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_701⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_901⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_3001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_7001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_9001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_30001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_70001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_300001⟩

  · exact ⟨by decide, by decide, by rw [combined, if_neg (by decide)]; exact phase_700001⟩

theorem solution :
    (∀ n x, FirstAt a376446 n x ↔ (n, x) ∈ primaryFirst) ∧
    (∀ n x, FirstAt combined n x ↔ (n, x) ∈ combinedFirst) := by
  exact ⟨first_at_iff _ _ (by decide) primary_witness earlier_primary,
    first_at_iff _ _ (by decide) combined_witness earlier_combined⟩

end A378421Proof
