import Mathlib

open Finset

namespace OppositeParity

/-- A family with small pairwise intersections has at most three
incidences per point on average. No division or nonemptiness is needed. -/
theorem incidence_bound (P O : Finset ℕ) (s : ℕ → Finset ℕ)
    (sub : ∀ p ∈ P, s p ⊆ O)
    (cross : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      3 * O.card * (s p ∩ s q).card ≤ 2 * (s p).card * (s q).card) :
    ∑ p ∈ P, (s p).card ≤ 3 * O.card := by
  classical
  let f (p x : ℕ) : ℕ := if x ∈ s p then 1 else 0
  let d (x : ℕ) := ∑ p ∈ P, f p x
  let A := ∑ p ∈ P, (s p).card
  have mass : ∑ x ∈ O, d x = A := by
    unfold d A
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    simp [f, inter_eq_right.mpr (sub p hp)]
  have dot (p q : ℕ) (hp : p ∈ P) :
      ∑ x ∈ O, f p x * f q x = (s p ∩ s q).card := by
    have he : O.filter (fun x => x ∈ s p ∧ x ∈ s q) = s p ∩ s q := by
      ext x
      simp only [mem_filter, mem_inter, and_iff_right_iff_imp]
      exact fun h => sub p hp h.1
    simpa [f, ← ite_and, and_comm] using congrArg Finset.card he
  have energy : ∑ x ∈ O, d x ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (s p ∩ s q).card := by
    simp only [d, sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => by simpa only [mul_comm] using dot p q hp
  have cs : A^2 ≤ O.card * ∑ x ∈ O, d x ^ 2 := by
    simpa [mass] using (sum_mul_sq_le_sq_mul_sq O (fun _ => (1 : ℕ)) d)
  rw [energy] at cs
  have row (p : ℕ) (hp : p ∈ P) :
      3 * O.card * (∑ q ∈ P, (s p ∩ s q).card) ≤
      3 * O.card * (s p).card + 2 * (s p).card * A := by
    unfold A
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ q ∈ P, ((if p = q then 3 * O.card * (s p).card else 0) +
            2 * (s p).card * (s q).card) := by
        refine sum_le_sum fun q hq => ?_
        by_cases h : p = q
        · subst q
          simp
        · simpa [h] using cross p hp q hq h
      _ = _ := by simp [sum_add_distrib, hp]
  have total := sum_le_sum row
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum] at total
  change 3 * O.card * _ ≤ 3 * O.card * A + 2 * A * A at total
  change A ≤ _
  by_contra! h
  have h' := Nat.mul_lt_mul_of_pos_right h (show 0 < A by omega)
  nlinarith

/-- For each controlling prime p, the first k p odd multiples are used.
If 2*p*k p exceeds six times the number of used odds, the total number
of even multiples up to those cutoffs is at most three times that number. -/
theorem prime_bound (P O : Finset ℕ) (k : ℕ → ℕ)
    (prime : ∀ p ∈ P, p.Prime)
    (large : ∀ p ∈ P, 3 * O.card ≤ p * k p)
    (used : ∀ p ∈ P, ∀ i < k p, p * (2*i+1) ∈ O) :
    ∑ p ∈ P, k p ≤ 3 * O.card := by
  let s (p : ℕ) := (range (k p)).image fun i => p * (2*i+1)
  have size (p) (hp : p ∈ P) : (s p).card = k p := by
    unfold s
    rw [card_image_of_injective, card_range]
    intro i j h
    have := Nat.eq_of_mul_eq_mul_left (prime p hp).pos h
    omega
  rw [← sum_congr (s₁ := P) rfl size]
  apply incidence_bound
  · intro p hp x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact used p hp i (mem_range.mp hi)
  intro p hp q hq hne
  rw [size p hp, size q hq]
  have pos := (prime p hp).pos
  have pos' := (prime q hq).pos
  have bound : (s p ∩ s q).card ≤ 2*k p / q := by
    have sub : s p ∩ s q ⊆ (Icc 1 (2*k p / q)).image (fun i => p * (q*i)) := by
      intro x hx
      obtain ⟨u,v⟩ := mem_inter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp u
      obtain ⟨j,_,hj⟩ := mem_image.mp v
      have cop := (Nat.coprime_primes (prime q hq) (prime p hp)).mpr hne.symm
      obtain ⟨t,ht⟩ := cop.dvd_of_dvd_mul_left (show q ∣ p * (2*i+1) from ⟨_,hj.symm⟩)
      refine mem_image.mpr ⟨t, mem_Icc.mpr ⟨?_, ?_⟩, by rw [ht]⟩
      · by_contra! h
        simp [show t = 0 by omega] at ht
      · rw [Nat.le_div_iff_mul_le pos', mul_comm, ← ht]
        have := mem_range.mp hi
        omega
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  have b := (Nat.le_div_iff_mul_le pos').mp bound
  calc
    _ ≤ q * k q * (s p ∩ s q).card := Nat.mul_le_mul_right _ (large q hq)
    _ = (s p ∩ s q).card * q * k q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ b

/-- Count large even outputs directly from the controlling prime of each.
O is the set of old odds and E the set of even outputs above 6 * #O. -/
theorem large_even_bound (E O : Finset ℕ)
    (control : ∀ x ∈ E, ∃ p k : ℕ, p.Prime ∧ x = 2 * p * k ∧
      6 * O.card < x ∧ ∀ i < k, p * (2*i+1) ∈ O) :
    E.card ≤ 3 * O.card := by
  classical
  choose! p k hp hx hl hu using control
  let P := E.image p
  let K (q : ℕ) := (E.filter fun x => p x = q).sup k
  have att (q) (hq : q ∈ P) : ∃ x ∈ E, p x = q ∧ K q = k x := by
    obtain ⟨x, h, hq⟩ := mem_image.mp hq
    have ne : (E.filter fun z => p z = q).Nonempty :=
      ⟨x, mem_filter.mpr ⟨h,hq⟩⟩
    obtain ⟨z,hz,he⟩ := exists_mem_eq_sup _ ne k
    exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2,he⟩
  have bound : ∑ q ∈ P, K q ≤ 3 * O.card := by
    apply prime_bound
    · intro q hq
      obtain ⟨x,h,rfl,_⟩ := att q hq
      exact hp x h
    · intro q hq
      obtain ⟨x,h,rfl,he⟩ := att q hq
      rw [he]
      have := hl x h
      rw [hx x h, mul_assoc] at this
      omega
    · intro q hq
      obtain ⟨x,h,rfl,he⟩ := att q hq
      rw [he]
      exact hu x h
  let blocks (q : ℕ) := (Icc 1 (K q)).image (fun i => 2*q*i)
  have cover : E ⊆ P.biUnion blocks := by
    intro x h
    refine mem_biUnion.mpr ⟨p x, mem_image_of_mem p h, ?_⟩
    refine mem_image.mpr ⟨k x, mem_Icc.mpr ⟨?_, ?_⟩, (hx x h).symm⟩
    · have := hl x h
      by_contra! hzero
      rw [hx x h, show k x = 0 by omega, mul_zero] at this
      omega
    · exact le_sup (f := k) (mem_filter.mpr ⟨h,rfl⟩)
  refine (card_le_card cover).trans (card_biUnion_le.trans (le_trans ?_ bound))
  exact sum_le_sum fun q _ => card_image_le.trans (by simp)

end OppositeParity
#print axioms OppositeParity.large_even_bound
