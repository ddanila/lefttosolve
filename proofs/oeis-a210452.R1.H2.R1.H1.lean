import OMAReductions.R_oeis_a210452_R1_H2_R1
import Mathlib

/-!
It suffices to cover all targets up to the largest divisor. For a new
multiplier m, use scaled divisors for the quotient and divisors below m
for the remainder. These two sets cannot overlap, even when m and the
original practical number have common factors.
-/

namespace PracticalIntervals
open Finset OMA.S_oeis_a210452

private theorem complete (s : Finset ℕ)
    (cover : ∀ a ∈ s, ∀ n ≤ a, ∃ t ⊆ s, ∑ i ∈ t, i = n) :
    ∀ n ≤ ∑ i ∈ s, i, ∃ t ⊆ s, ∑ i ∈ t, i = n := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro n hn
    by_cases ne : s.Nonempty
    · let m := s.max' ne
      have hm : m ∈ s := max'_mem s ne
      have below (j : ℕ) (hj : j < m) : ∃ t ⊆ s.erase m, ∑ i ∈ t, i = j := by
        obtain ⟨t,sub,sum⟩ := cover m hm j hj.le
        refine ⟨t,fun i hi => mem_erase.mpr ⟨?_,sub hi⟩,sum⟩
        have le : i ≤ ∑ k ∈ t, k := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
        omega
      have recov := ih (s.erase m) (erase_ssubset hm) (by
        intro a ha j hj
        have ha' := mem_erase.mp ha
        have hle : a ≤ m := le_max' s a ha'.2
        exact below j (hj.trans_lt (lt_of_le_of_ne hle ha'.1)))
      by_cases small : n < m
      · obtain ⟨t,sub,sum⟩ := below n small
        exact ⟨t,sub.trans (erase_subset _ _),sum⟩
      have rem := sum_erase_add s (fun i => i) hm
      obtain ⟨t,sub,sum⟩ := recov (n-m) (by omega)
      have nt : m ∉ t := fun h => (mem_erase.mp (sub h)).1 rfl
      refine ⟨insert m t,insert_subset hm (sub.trans (erase_subset _ _)),?_⟩
      rw [sum_insert nt,sum]
      omega
    · rw [not_nonempty_iff_eq_empty.mp ne] at hn
      simp at hn
      exact ⟨∅,empty_subset _,by simp [hn]⟩

theorem extend {k m : ℕ} (hk : Practical k) (hm : 0 < m)
    (bound : m ≤ (∑ d ∈ k.divisors, d) + 1) : Practical (k*m) := by
  have pos := Nat.mul_pos hk.1 hm
  refine ⟨pos,complete _ ?_⟩
  intro a ha n hn
  have le : n ≤ k*m := hn.trans (Nat.le_of_dvd pos (Nat.mem_divisors.mp ha).1)
  have ks : k ≤ ∑ d ∈ k.divisors, d :=
    single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl k,hk.1.ne'⟩)
  have qle : n/m ≤ k := (Nat.div_le_div_right le).trans_eq (Nat.mul_div_cancel _ hm)
  have rem := Nat.mod_lt n hm
  obtain ⟨s,ss,hs⟩ := hk.2 (n/m) (qle.trans ks)
  obtain ⟨t,st,ht⟩ := hk.2 (n%m) (by omega)
  let u := s.image (fun i => m*i)
  have su : u ⊆ (k*m).divisors := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mul_comm m]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ss hj)).1 m,pos.ne'⟩
  have sep : Disjoint u t := by
    apply disjoint_left.mpr
    intro i hi hit
    have low : i ≤ ∑ j ∈ t, j := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hit
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have high := Nat.mul_le_mul_left m (show 1 ≤ j from Nat.pos_of_mem_divisors (ss hj))
    omega
  refine ⟨u ∪ t,union_subset su (st.trans
    (Nat.divisors_subset_of_dvd pos.ne' (dvd_mul_right _ _))),?_⟩
  rw [sum_union sep,ht]
  unfold u
  rw [sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hm h),
    ← Finset.mul_sum,hs,add_comm]
  exact Nat.mod_add_div n m

end PracticalIntervals

open OMA.S_oeis_a210452 in
theorem OMA.solution : OMA.R_oeis_a210452_R1_H2_R1.H1 := by
  intro k n hk
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn allp
    by_cases one : n = 1
    · simpa [one] using hk
    let p := n.minFac
    have pp : p.Prime := Nat.minFac_prime one
    have dv : p ∣ n := Nat.minFac_dvd n
    have eq : n/p*p = n := Nat.div_mul_cancel dv
    have pos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn dv) pp.pos
    have hsmall := ih (n/p) (Nat.div_lt_self hn pp.one_lt) pos
      (fun q hq qd => allp q hq (qd.trans (Nat.div_dvd_of_dvd dv)))
    have sub := Nat.divisors_subset_of_dvd hsmall.1.ne' (dvd_mul_right k (n/p))
    have le : (∑ i ∈ k.divisors, i) ≤ ∑ i ∈ (k*(n/p)).divisors, i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    have ans := PracticalIntervals.extend hsmall pp.pos
      ((allp p pp dv).trans (Nat.add_le_add_right le 1))
    rwa [mul_assoc,eq] at ans
