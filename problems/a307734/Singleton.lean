import Law

/-! A lower bound complementary to the two-round upper bound in Law. -/
namespace ExponentProfiles
open OMA.S_oeis_a307734

def singles (s : Multiset ℕ) := (μ s).count 1

lemma mass (s : Multiset ℕ) (x : ℕ) : s.count x * x ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : x = a
    · subst a
      simp only [Multiset.count_cons_self, Multiset.sum_cons, Nat.add_mul, one_mul]
      omega
    · simp [Multiset.count_cons_of_ne h]
      omega

/-- Two consecutive large multiplicities force a nonconstant third profile. -/
theorem survive (s : Multiset ℕ) (x y : ℕ)
    (h : (μ s).card < (μ s).count x * (μ (μ s)).count y) :
    1 < (μ^[4] s).card := by
  let t := μ (μ s)
  let a := (μ s).count x
  have hp := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt h)
  have ha := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt h)
  have hin : a ∈ t := Multiset.mem_map.mpr
    ⟨x, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ha), rfl⟩
  have hy : y ∈ t := Multiset.count_pos.mp hp
  by_contra! hsmall
  change (μ (μ t)).card ≤ 1 at hsmall
  have hs : (μ t).toFinset.card ≤ 1 := by
    unfold μ at hsmall
    rw [Multiset.card_map] at hsmall
    exact hsmall
  have mem (z : ℕ) (hz : z ∈ t) : t.count z ∈ (μ t).toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩)
  have he := Finset.card_le_one.mp hs _ (mem y hy) _ (mem a hin)
  have ht : t.sum = (μ s).card := Multiset.toFinset_sum_count_eq (μ s)
  change (μ s).card < a * t.count y at h
  rw [he, Nat.mul_comm, ← ht] at h
  exact h.not_ge (mass t a)

theorem depth (m j : ℕ) (hm : 1 < m)
    (h : let s := μ^[j] (E m)
         (μ s).card < singles s * singles (μ s)) :
    ∃ n, hasDepth m n ∧ j + 7 ≤ n := by
  obtain ⟨n, hn, hw⟩ := (OMA.solution m hm).2
  refine ⟨n, hn, ?_⟩
  have ht := survive (μ^[j] (E m)) 1 1 h
  rw [← Function.iterate_add_apply, Nat.add_comm 4 j] at ht
  have := (hw (j+4)).mp ht
  omega

end ExponentProfiles
#print axioms ExponentProfiles.depth

namespace ExponentProfiles

def largePair (s : Multiset ℕ) : Prop :=
  ∃ x y : ℕ, (μ s).card < (μ s).count x * (μ (μ s)).count y

/-- It suffices to find large pairs at unbounded rounds, even with
different factorials and different values at each round. -/
theorem escape (h : ∀ i : ℕ, ∃ k j : ℕ, 2 ≤ k ∧ i ≤ j ∧
    largePair (μ^[j] (E k.factorial))) : OMA.R_oeis_a307734_R1.H2 := by
  intro i
  obtain ⟨k,j,hk,hij,x,y,hxy⟩ := h i
  refine ⟨k,hk,?_⟩
  have ht := survive (μ^[j] (E k.factorial)) x y hxy
  rw [← Function.iterate_add_apply] at ht
  obtain ⟨n,_,hw⟩ := (OMA.solution k.factorial (Nat.one_lt_factorial.mpr hk)).2
  have hn := (hw (4+j)).mp ht
  exact (hw i).mpr (by omega)

end ExponentProfiles
#print axioms ExponentProfiles.escape
