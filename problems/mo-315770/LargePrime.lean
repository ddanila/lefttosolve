import OMAReductions.R_mo_315770_R3
import Mathlib

/-! A necessary factorization for the last denominator, independent of support size.
The clearing argument uses clear_one from the upstream R3 reduction. -/
namespace ShiftedLargePrime
open OMA.R_mo_315770_R3

private lemma parameters {n d q t : ℕ} (big : 3*(n+1) < q^3) (hq : 3 ≤ q)
    (ht : n+1 = q*t) (hd : d ∈ n.divisors.erase n) (h : q ∣ d+1) :
    ∃ k l : ℕ, d+1 = q*k ∧ n = d*(q*l+1) ∧ t+l = k*(q*l+1) ∧
      0 < k ∧ 2*k < q ∧ 0 < l ∧ 2*l < q := by
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
  obtain ⟨e,he⟩ := Nat.dvd_of_mem_divisors mem
  have ep : 1 < e := by
    have := (Nat.mem_divisors.mp mem).2
    by_contra! hle
    interval_cases e <;> simp_all
  have sub : q ∣ e-1 := by
    have := Nat.dvd_sub (dvd_mul_of_dvd_left h e) (show q ∣ n+1 from ⟨t,ht⟩)
    rwa [show (d+1)*e-(n+1) = e-1 by rw [he,add_mul,one_mul]; omega] at this
  obtain ⟨l,hl⟩ := sub
  have el : e = q*l+1 := by omega
  obtain ⟨k,hk⟩ := h
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  have lp : 0 < l := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hl; omega
  have eq : t+l = k*(q*l+1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    rw [mul_add,← ht,← mul_assoc,← hk,← el,he,add_mul,one_mul]
    omega
  have ed : q ≤ e := by nlinarith
  have dk : 2*(q*k) ≤ 3*d := by nlinarith
  have dl : 2*q ≤ 3*d := by nlinarith
  refine ⟨k,l,hk,by rw [← el,he],eq,kp,?_,lp,?_⟩
  · by_contra! hle
    nlinarith only [big,he,Nat.mul_le_mul_right (q^2) hle,
      Nat.mul_le_mul_right q dk,Nat.mul_le_mul_left d ed]
  · by_contra! hle
    have ql : q*l ≤ e := by omega
    nlinarith only [big,he,Nat.mul_le_mul_right (q^2) hle,
      Nat.mul_le_mul_right (q*l) dl,Nat.mul_le_mul_left d ql]

private lemma clear_pair {n d q t k : ℕ} (hn : 0 < n) (hq : q.Prime)
    (ht : n+1 = q*t) (hk : d+1 = q*k) (hd : d ∈ n.divisors.erase n)
    (unique : ∀ i ∈ n.divisors.erase n, q ∣ i+1 → i = d)
    (z : ℤ) (hz : ∑ i ∈ n.divisors, (1 : ℚ) / ((i : ℚ)+1) = z) :
    q ∣ t+k := by
  let S := (n.divisors.erase n).erase d
  let B := ∏ i ∈ S, (i+1)
  have cop : ¬ q ∣ B := by
    intro h
    obtain ⟨i,hi,div⟩ := (hq.prime.dvd_finsetProd_iff (fun i : ℕ => i+1)).mp h
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact ne (unique i mem div)
  let A := ∑ i ∈ S, B/(i+1)
  have sum : (B : ℚ) * ∑ i ∈ S, (1 : ℚ) / ((i : ℚ)+1) = A := by
    unfold A
    rw [Finset.mul_sum,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have div : i+1 ∣ B := Finset.dvd_prod_of_mem (fun j => j+1) hi
    rw [Nat.cast_div div (by positivity)]
    push_cast
    ring
  have h : (z : ℚ)*B = B/((n:ℚ)+1) + B/((d:ℚ)+1) + A := by
    rw [← hz,← Finset.add_sum_erase _ _ (Nat.mem_divisors_self _ hn.ne'),
      ← Finset.add_sum_erase _ _ hd,← sum]
    unfold S
    ring
  have tp : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  have qp := hq.pos
  have e : (((t+k)*B : ℕ) : ℚ) = (q:ℚ) * ((t:ℚ)*k*(z*B-A)) := by
    rw [show (n:ℚ)+1 = q*(t:ℚ) by exact_mod_cast ht,
        show (d:ℚ)+1 = q*(k:ℚ) by exact_mod_cast hk] at h
    rw [h]
    push_cast
    field_simp
    ring
  have div : q ∣ (t+k)*B := Int.natCast_dvd_natCast.mp
    ⟨(t:ℤ)*k*(z*B-A),by exact_mod_cast e⟩
  exact (hq.dvd_mul.mp div).resolve_right cop

theorem obstruction {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (odd : 3 ≤ q)
    (div : q ∣ n+1) (big : 3*(n+1) < q^3)
    (z : ℤ) (hz : ∑ i ∈ n.divisors, (1 : ℚ) / ((i : ℚ)+1) = z) :
    ∃ X : ℕ, q ∣ X ∧ n+1 + X = 2*X^2 := by
  let B := ∏ i ∈ n.divisors.erase n, (i+1)
  have divides : n+1 ∣ B := clear_one n n B (Nat.mem_divisors_self _ hn.ne')
    (fun i hi => Finset.dvd_prod_of_mem (fun j => j+1) hi) z hz
  obtain ⟨d,hd,dq⟩ := (hq.prime.dvd_finsetProd_iff (fun i : ℕ => i+1)).mp (div.trans divides)
  obtain ⟨t,ht⟩ := div
  obtain ⟨k,l,hk,hl,eq,kp,kb,lp,lb⟩ := parameters big odd ht hd dq
  have unique : ∀ i ∈ n.divisors.erase n, q ∣ i+1 → i = d := by
    intro i hi iq
    obtain ⟨a,b,ha,hb,ab,ap,au,bp,bu⟩ := parameters big odd ht hi iq
    have reduce (x y : ℕ) : x*(q*y+1) ≡ x [MOD q] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q y)).add_right 1).mul_left x
    have mod1 : t+l ≡ k [MOD q] := by rw [eq]; exact reduce k l
    have mod2 : t+b ≡ a [MOD q] := by rw [ab]; exact reduce a b
    have same : k+b = a+l := by
      have h := mod1.symm.add_right b
      rw [add_right_comm t l b] at h
      exact (h.trans (mod2.add_right l)).eq_of_lt_of_lt (by omega) (by omega)
    rcases lt_trichotomy a k with less|equal|greater
    · have h1 : i < d := by have := Nat.mul_lt_mul_of_pos_left less hq.pos; omega
      have h2 := Nat.mul_le_mul_left q (show b ≤ l by omega)
      exact False.elim ((show i*(q*b+1) < d*(q*l+1) by gcongr; omega).ne (hb.symm.trans hl))
    · rw [equal] at ha; omega
    · have h1 : d < i := by have := Nat.mul_lt_mul_of_pos_left greater hq.pos; omega
      have h2 := Nat.mul_le_mul_left q (show l ≤ b by omega)
      exact False.elim ((show d*(q*l+1) < i*(q*b+1) by gcongr; omega).ne (hl.symm.trans hb))
  have cancel := clear_pair hn hq ht hk hd unique z hz
  have ml : l ≡ 2*k [MOD q] := by
    have md := (Nat.modEq_zero_iff_dvd.mpr cancel).add_right l
    rw [add_right_comm t k l,eq,zero_add] at md
    have reduced : k*(q*l+1) ≡ k [MOD q] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q l)).add_right 1).mul_left k
    rw [two_mul]
    exact md.symm.trans (reduced.add_right k)
  have twice := ml.eq_of_lt_of_lt (by omega) kb
  refine ⟨q*k,dvd_mul_right _ _,?_⟩
  rw [twice] at eq
  nlinarith only [ht,congrArg (fun r : ℕ => q*r) eq]

#print axioms obstruction
end ShiftedLargePrime
