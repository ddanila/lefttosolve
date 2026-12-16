import OMAReductions.R_oeis_a055183_R2

open OMA.S_oeis_a055183 OMA.R_oeis_a055183_R2 Finset
namespace A055183

def reports (v T : ℕ) : ℕ :=
  ∑ j ∈ range T, ((stage j).toFinset.filter fun z => (stage j).count z = v).card

/-- At lag i, each simultaneous report after the first-ever report skips
one positive count. The rank r is zero-based among all reports of v. -/
def skipped (v t D m : ℕ) : Prop :=
  ∃ i ≤ D, ∃ r, reports v (t+i) ≤ r ∧ r < reports v (t+i+1) ∧ m = i+r

structure Birth (v t : ℕ) : Prop where
  fresh : v ∉ stage t
  born : v ∈ stage (t+1)

theorem skip_iff {v t D m : ℕ} (b : Birth v t) (hm : 0 < m) (bound : m ≤ D+1) :
    skipped v t D m ↔ ∀ k ≤ t+D+1, (stage k).count v ≠ m := by
  have formula (i : ℕ) : (stage (t+i+1)).count v = i + reports v (t+i+1) := by
    simpa [reports, Nat.add_assoc] using record_count b.fresh b.born (i+1) (by omega)
  have old (i : ℕ) (pos : 0 < i) :
      (stage (t+i)).count v = i-1 + reports v (t+i) :=
    record_count b.fresh b.born i pos
  constructor
  · rintro ⟨i, _, r, lo, hi, rfl⟩ k _ eq
    by_cases h : k ≤ t+i
    · have hle := count_mono h v
      by_cases iz : i = 0
      · subst i
        simp [List.count_eq_zero.mpr b.fresh] at hle
        omega
      · have := old i (by omega)
        omega
    · have := count_mono (show t+i+1 ≤ k by omega) v
      have := formula i
      omega
  · intro miss
    have grow := count_growth b.born (by omega : t+1 ≤ t+D+1)
    have init := List.count_pos_iff.mpr b.born
    have ex : ∃ i, m < (stage (t+i+1)).count v := by
      have := miss (t+D+1) le_rfl
      exact ⟨D, by omega⟩
    let i := Nat.find ex
    have hi : m < (stage (t+i+1)).count v := Nat.find_spec ex
    have le : i ≤ D := Nat.find_min' ex (by
      have := miss (t+D+1) le_rfl
      omega)
    have low : i + reports v (t+i) ≤ m := by
      by_cases iz : i = 0
      · subst i
        have zero : reports v t = 0 := by
          apply sum_eq_zero
          intro j hj
          apply card_eq_zero.mpr
          apply eq_empty_of_forall_notMem
          intro z hz
          obtain ⟨hz,he⟩ := mem_filter.mp hz
          have hv : 0 < v := he ▸ List.count_pos_iff.mpr (List.mem_toFinset.mp hz)
          exact b.fresh (List.mem_toFinset.mp (support_mono (mem_range.mp hj)
            (List.mem_toFinset.mpr (count_occurs j z v hv he))))
        simp [iz, zero]
      · have h := Nat.find_min ex (show i-1 < Nat.find ex by change i-1 < i; omega)
        rw [show t+(i-1)+1 = t+i by omega] at h
        have := miss (t+i) (by omega)
        have := old i (by omega)
        omega
    have := formula i
    exact ⟨i,le,m-i,by omega,by omega,by omega⟩

theorem pair_cover {v w t u D : ℕ} (b : Birth v t) (c : Birth w u)
    (apart : ∀ m, 0 < m → m ≤ D+1 → skipped v t D m → ¬ skipped w u D m) :
    ∀ m, 0 < m → m ≤ D+1 → m ∈ stage (max t u + D + 2) := by
  intro m hm le
  by_contra miss
  have force {x s : ℕ} (birth : Birth x s) (hs : s ≤ max t u) : skipped x s D m := by
    apply (skip_iff birth hm le).mpr
    intro k hk he
    exact miss (List.mem_toFinset.mp (support_mono (by omega : k+1 ≤ max t u+D+2)
      (List.mem_toFinset.mpr (count_occurs k x m hm he))))
  exact apart m hm le (force b (le_max_left _ _)) (force c (le_max_right _ _))

/-- A different pair of labels may be used for each requested horizon. -/
theorem cofinal_pairs
    (pairs : ∀ B : ℕ, ∃ D v w t u : ℕ, B ≤ D ∧ Birth v t ∧ Birth w u ∧
      ∀ m, 0 < m → m ≤ D+1 → skipped v t D m → ¬ skipped w u D m) :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ∈ stage n := by
  intro m hm
  obtain ⟨D,v,w,t,u,le,b,c,apart⟩ := pairs m
  exact ⟨_, pair_cover b c apart m hm (by omega)⟩

#print axioms skip_iff
#print axioms pair_cover
#print axioms cofinal_pairs
end A055183
