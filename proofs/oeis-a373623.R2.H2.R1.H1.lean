import OMAReductions.R_oeis_a373623_R2_H2_R1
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

/- Uses the upstream A373623 R2 lemmas on greedy selection and history. -/
namespace OppositeParity
open Finset OMA.S_oeis_a373623 OMA.R_oeis_a373623_R2

private noncomputable def v (j : ℕ) := (terms j).headD 0

private theorem mono_terms {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  rw [mem_terms] at *
  rcases hx with h1|h2|⟨t,ht,he⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨t,ht.trans h,he⟩)

private theorem follows {j m : ℕ} (hm : Even m) (pos : 0 < m)
    (miss : m ∉ terms (j+1)) (ho : Odd (v j)) : 4 ≤ v (j+1) ∧ v (j+1) < m := by
  have ht := (invariant j).2.2
  change v j % 2 ≠ _ at ht
  have h2 : 2 ∣ target (terms j) := by
    have := Nat.odd_iff.mp ho
    omega
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos)
    (Nat.dvd_gcd (even_iff_two_dvd.mp hm) h2)
  have hs : v (j+1) ≤ m := (selected j).2 ⟨pos, fun h => miss (mono_terms (by omega) h), hg⟩
  have ne : v (j+1) ≠ m := fun e => miss (e ▸ (show v (j+1) ∈ terms (j+1) from past le_rfl))
  have gt : 2 < v (j+1) := head_gt_two _
  have diff : v (j+1) ≠ v 0 := fun e => Nat.succ_ne_zero j (v_inj e)
  rw [show v 0 = 3 by rfl] at diff
  omega

private theorem odds {k m : ℕ} (hm : Even m) (big : 4 ≤ m) (miss : m ∉ terms k) :
    ((terms k).toFinset.filter Odd).card ≤ m - 2 := by
  let J := (range k).filter (fun j => Odd (v j))
  have bound : J.card ≤ m - 4 := by
    have sub : J.image (fun i => v (i+1)) ⊆ Ico 4 m := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hlt,ho⟩ := mem_filter.mp hi
      exact mem_Ico.mpr (follows hm (by omega) (fun h => miss (mono_terms (mem_range.mp hlt) h)) ho)
    have h := card_le_card sub
    rw [card_image_of_injective, Nat.card_Ico] at h
    · exact h
    · exact fun _ _ e => Nat.succ.inj (v_inj e)
  have sub : (terms k).toFinset.filter Odd ⊆ insert 1 (insert (v k) (J.image v)) := by
    intro x hx
    obtain ⟨h,ho⟩ := mem_filter.mp hx
    rcases mem_terms.mp (List.mem_toFinset.mp h) with rfl|rfl|⟨j,hj,hv⟩
    · simp
    · exact absurd ho (by decide)
    change v j = x at hv
    subst x
    rcases hj.eq_or_lt with rfl|lt
    · simp
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem v (mem_filter.mpr ⟨mem_range.mpr lt,ho⟩)))
  have h := card_le_card sub
  have := card_insert_le 1 (insert (v k) (J.image v))
  have h' := card_insert_le (v k) (J.image v)
  have h'' : (J.image v).card ≤ J.card := card_image_le
  omega

private theorem high {k m : ℕ} (hm : Even m) (big : 4 ≤ m) (miss : m ∉ terms k) :
    ((terms k).toFinset.filter (fun x => Even x ∧ 6*(m-2) < x)).card ≤ 3*(m-2) := by
  have hb := odds hm big miss
  refine le_trans (large_even_bound _ _ ?_) (Nat.mul_le_mul_left 3 hb)
  intro x hx
  obtain ⟨hx,he,hxgt⟩ := mem_filter.mp hx
  rcases mem_terms.mp (List.mem_toFinset.mp hx) with h|h|⟨j,hj,hv⟩
  · omega
  · omega
  cases j with
  | zero => change 3 = x at hv; omega
  | succ j =>
    change v (j+1) = x at hv
    have ht := (invariant j).2.2
    change v j % 2 ≠ _ at ht
    have ho : Odd (target (terms j)) := by
      by_cases hjodd : Odd (v j)
      · have := (follows hm (by omega) (fun h => miss (mono_terms hj h)) hjodd).2
        omega
      rw [Nat.odd_iff] at hjodd ⊢
      omega
    have hg : 1 < x.gcd (target (terms j)) := hv ▸ (selected j).1.2.2
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show x.gcd (target (terms j)) ≠ 1 by omega)
    have hpt := hd.trans (Nat.gcd_dvd_right _ _)
    have hpo := ho.of_dvd_nat hpt
    have hpx := hd.trans (Nat.gcd_dvd_left _ _)
    have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      have := Nat.odd_iff.mp hpo
      omega)
    obtain ⟨r,hr⟩ := hc.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) hpx
    refine ⟨p,r,hp,hr,by omega,?_⟩
    intro i hi
    have hlt : p*(2*i+1) < x := by
      rw [hr, mul_comm 2 p, mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (mono_terms (show j ≤ k by omega) ?_),
      hpo.mul (show Odd (2*i+1) from ⟨i,rfl⟩)⟩
    by_contra no
    have pos := Nat.mul_pos hp.pos (show 0 < 2*i+1 by omega)
    have hgd := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos)
      (Nat.dvd_gcd (dvd_mul_right p (2*i+1)) hpt)
    have hle : v (j+1) ≤ p*(2*i+1) := (selected j).2 ⟨pos,no,hp.one_lt.trans_le hgd⟩
    omega

private theorem prefix_card (k : ℕ) : (terms k).toFinset.card = k+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hn : OMA.S_oeis_a373623.next (terms k) ∉ (terms k).toFinset :=
      fun h => (selected k).1.2.1 (List.mem_toFinset.mp h)
    rw [terms, List.toFinset_cons, card_insert_of_notMem hn, ih]

theorem waiting {m : ℕ} (hm : Even m) (big : 4 ≤ m) :
    ∃ n, 1 ≤ n ∧ n ≤ 7*(m-2)+1 ∧ a n = m := by
  let k := 7*(m-2)-2
  have hk : k+3 = 7*(m-2)+1 := by unfold k; omega
  by_cases h : m ∈ terms k
  · rcases mem_terms.mp h with h|h|⟨j,hj,hv⟩
    · omega
    · omega
    exact ⟨j+3,by omega,by omega,(a_tail j).trans hv⟩
  let S := (terms k).toFinset
  let O := S.filter Odd
  let E := S.filter (fun x => Even x ∧ 6*(m-2) < x)
  let L := (Icc 1 (3*(m-2))).image (fun i => 2*i)
  have sub : S ⊆ O ∪ E ∪ L := by
    intro x hx
    by_cases ho : Odd x
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,ho⟩))
    have ev := Nat.not_odd_iff_even.mp ho
    by_cases gt : 6*(m-2) < x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,ev,gt⟩))
    have pos : 1 ≤ x := by
      obtain ⟨n,hn,rfl⟩ := historical (List.mem_toFinset.mp hx)
      exact a_positive hn
    obtain ⟨i,hi⟩ := even_iff_two_dvd.mp ev
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_Icc.mpr ⟨by omega, by omega⟩,hi.symm⟩)
  have hL : L.card ≤ 3*(m-2) := card_image_le.trans (by simp)
  have hO : O.card ≤ m-2 := odds hm big h
  have hE : E.card ≤ 3*(m-2) := high hm big h
  have hs : S.card = k+3 := prefix_card k
  have := (card_le_card sub).trans (card_union_le _ _)
  have hu := card_union_le O E
  omega

end OppositeParity

theorem OMA.solution : OMA.R_oeis_a373623_R2_H2_R1.H1 := by
  intro m hm big
  exact OppositeParity.waiting hm big
