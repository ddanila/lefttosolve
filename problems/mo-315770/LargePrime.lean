import OMAReductions.R_mo_315770_R3
import Mathlib

/-! A necessary factorization for the last denominator, independent of support size.
The clearing argument uses clear_one from the upstream R3 reduction. -/
namespace ShiftedLargePrime
open OMA.R_mo_315770_R3

private lemma parameters {n m c d q t p : ℕ} (big : 3*c*n < p*q^2) (hq : 3 ≤ q)
    (hc : 0 < c) (small : c < q) (nm : n = m*c)
    (ht : m+1 = q*t) (hd : d ∈ n.divisors.erase m) (h : q ∣ d+1) :
    ∃ k l : ℕ, d+1 = q*k ∧ n = d*(q*l+c) ∧ t*c+l = k*(q*l+c) ∧
      0 < k ∧ 2*(k*c) < p ∧ 0 < l ∧ 2*l < p := by
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
  obtain ⟨e,he⟩ := Nat.dvd_of_mem_divisors mem
  have total : n+c = q*(t*c) := by rw [← mul_assoc,← ht,add_mul,one_mul,nm]
  have ep : c < e := by
    by_contra! hle
    have r : e ≡ c [MOD q] := by
      have u : n+e ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr
        (by rw [he,← Nat.succ_mul]; exact dvd_mul_of_dvd_left h e)
      have v : n+c ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr ⟨_,total⟩
      exact Nat.ModEq.add_left_cancel' n (u.trans v.symm)
    have h' := r.eq_of_lt_of_lt (by omega) small
    rw [h'] at he
    exact ne (Nat.eq_of_mul_eq_mul_right hc (he.symm.trans nm))
  have sub : q ∣ e-c := by
    have := Nat.dvd_sub (dvd_mul_of_dvd_left h e) (show q ∣ n+c from ⟨_,total⟩)
    rwa [show (d+1)*e-(n+c) = e-c by rw [he,add_mul,one_mul]; omega] at this
  obtain ⟨l,hl⟩ := sub
  have el : e = q*l+c := by omega
  obtain ⟨k,hk⟩ := h
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  have lp : 0 < l := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hl; omega
  have eq : t*c+l = k*(q*l+c) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
    rw [mul_add,← total,← mul_assoc,← hk,← el,he,add_mul,one_mul]
    omega
  have ed : q ≤ e := by nlinarith
  have dk : 2*(q*k) ≤ 3*d := by nlinarith
  have dl : 2*q ≤ 3*d := by nlinarith
  refine ⟨k,l,hk,by rw [← el,he],eq,kp,?_,lp,?_⟩
  · by_contra! hle
    nlinarith only [big,Nat.mul_le_mul_right (q^2) hle,
      Nat.mul_le_mul_right (q*c) dk,Nat.mul_le_mul_left (d*c) ed,
      congrArg (fun x => x*c) he]
  · by_contra! hle
    have ql : q*l ≤ e := by omega
    have bn : 3*n < p*q^2 := by nlinarith [Nat.mul_le_mul_right n hc]
    nlinarith only [bn,he,Nat.mul_le_mul_right (q^2) hle,
      Nat.mul_le_mul_right (q*l) dl,Nat.mul_le_mul_left d ql]

-- Prime-power extraction as in our R3.H1 proof.
private lemma pow_lcm {q : ℕ} (hq : q.Prime) (a x y : ℕ) :
    q^a ∣ Nat.lcm x y ↔ q^a ∣ x ∨ q^a ∣ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hx hy), Nat.factorization_lcm hx hy,
    Finsupp.sup_apply, le_sup_iff, hq.pow_dvd_iff_le_factorization hx,
    hq.pow_dvd_iff_le_factorization hy]

private lemma extract {p q a : ℕ} (hp : p.Prime) (power : q = p^a) (odd : 3 ≤ q)
    (S : Finset ℕ) (div : q ∣ S.lcm (fun i => i+1)) : ∃ i ∈ S, q ∣ i+1 := by
  subst q
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at div
    have := Nat.le_of_dvd (by decide : 0 < 1) div
    omega
  | @insert x S hx ih =>
    rw [Finset.lcm_insert] at div
    rcases (pow_lcm hp a _ _).mp div with h|h
    · exact ⟨x,Finset.mem_insert_self _ _,h⟩
    obtain ⟨i,hi,hd⟩ := ih h
    exact ⟨i,Finset.mem_insert_of_mem hi,hd⟩

private lemma clear_pair {n m d q t k p a : ℕ} (hm : m ∈ n.divisors)
    (hp : p.Prime) (power : q = p^a) (odd : 3 ≤ q)
    (ht : m+1 = q*t) (hk : d+1 = q*k) (hd : d ∈ n.divisors.erase m)
    (unique : ∀ i ∈ n.divisors.erase m, q ∣ i+1 → i = d)
    (z : ℤ) (hz : ∑ i ∈ n.divisors, (1 : ℚ) / ((i : ℚ)+1) = z) :
    p ∣ t+k := by
  let S := (n.divisors.erase m).erase d
  let B := S.lcm (fun i => i+1)
  have cop : ¬ q ∣ B := by
    intro h
    obtain ⟨i,hi,div⟩ := extract hp power odd S h
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact ne (unique i mem div)
  let A := ∑ i ∈ S, B/(i+1)
  have sum : (B : ℚ) * ∑ i ∈ S, (1 : ℚ) / ((i : ℚ)+1) = A := by
    unfold A
    rw [Finset.mul_sum,Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have div : i+1 ∣ B := Finset.dvd_lcm (f := fun j => j+1) hi
    rw [Nat.cast_div div (by positivity)]
    push_cast
    ring
  have h : (z : ℚ)*B = B/((m:ℚ)+1) + B/((d:ℚ)+1) + A := by
    rw [← hz,← Finset.add_sum_erase _ _ hm,
      ← Finset.add_sum_erase _ _ hd,← sum]
    unfold S
    ring
  have tp : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht
  have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  have qp : 0 < q := by omega
  have e : (((t+k)*B : ℕ) : ℚ) = (q:ℚ) * ((t:ℚ)*k*(z*B-A)) := by
    rw [show (m:ℚ)+1 = q*(t:ℚ) by exact_mod_cast ht,
        show (d:ℚ)+1 = q*(k:ℚ) by exact_mod_cast hk] at h
    rw [h]
    push_cast
    field_simp
    ring
  have div : q ∣ (t+k)*B := Int.natCast_dvd_natCast.mp
    ⟨(t:ℤ)*k*(z*B-A),by exact_mod_cast e⟩
  by_contra bad
  have co : q.Coprime (t+k) := by
    rw [power]
    exact (hp.coprime_iff_not_dvd.mpr bad).pow_left _
  exact cop (co.dvd_of_dvd_mul_left div)

/-- Clearing by the lcm retains one digit of cancellation even for a
composite prime power. The size test uses its underlying prime p. -/
theorem power_obstruction {n m c q p a : ℕ} (hn : 0 < n) (nm : n = m*c)
    (hp : p.Prime) (power : q = p^a) (odd : 3 ≤ q) (small : c < q)
    (div : q ∣ m+1) (big : 3*c*n < p*q^2)
    (z : ℤ) (hz : ∑ i ∈ n.divisors, (1 : ℚ) / ((i : ℚ)+1) = z) :
    ∃ X : ℕ, q ∣ X ∧ m+1 + X = 2*X^2 := by
  have dp : p ∣ q := by
    rw [power]
    exact dvd_pow_self p (by intro h; simp [h] at power; omega)
  have pq := Nat.le_of_dvd (show 0 < q by omega) dp
  have qp : 0 < q := by omega
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at nm; omega)
  have hm := Nat.mem_divisors.mpr (show m ∣ n ∧ n ≠ 0 from ⟨⟨c,nm⟩,hn.ne'⟩)
  let B := (n.divisors.erase m).lcm (fun i => i+1)
  have divides : m+1 ∣ B := clear_one n m B hm
    (fun i hi => Finset.dvd_lcm (f := fun j => j+1) hi) z hz
  obtain ⟨d,hd,dq⟩ := extract hp power odd _ (div.trans divides)
  obtain ⟨t,ht⟩ := div
  obtain ⟨k,l,hk,hl,eq,kp,kb,lp,lb⟩ := parameters big odd hc small nm ht hd dq
  have unique : ∀ i ∈ n.divisors.erase m, q ∣ i+1 → i = d := by
    intro i hi iq
    obtain ⟨a,b,ha,hb,ab,ap,au,bp,bu⟩ := parameters big odd hc small nm ht hi iq
    have reduce (x y : ℕ) : x*(q*y+c) ≡ x*c [MOD q] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q y)).add_right c).mul_left x
    have mod1 : t*c+l ≡ k*c [MOD q] := by rw [eq]; exact reduce k l
    have mod2 : t*c+b ≡ a*c [MOD q] := by rw [ab]; exact reduce a b
    have same : k*c+b = a*c+l := by
      have h := mod1.symm.add_right b
      rw [add_right_comm (t*c) l b] at h
      exact (h.trans (mod2.add_right l)).eq_of_lt_of_lt (by omega) (by omega)
    rcases lt_trichotomy a k with less|equal|greater
    · have h1 : i < d := by have := Nat.mul_lt_mul_of_pos_left less qp; omega
      have cmp := Nat.mul_lt_mul_of_pos_right less hc
      have h2 := Nat.mul_le_mul_left q (show b ≤ l by omega)
      exact False.elim ((show i*(q*b+c) < d*(q*l+c) by gcongr; omega).ne (hb.symm.trans hl))
    · rw [equal] at ha; omega
    · have h1 : d < i := by have := Nat.mul_lt_mul_of_pos_left greater qp; omega
      have cmp := Nat.mul_lt_mul_of_pos_right greater hc
      have h2 := Nat.mul_le_mul_left q (show l ≤ b by omega)
      exact False.elim ((show d*(q*l+c) < i*(q*b+c) by gcongr; omega).ne (hl.symm.trans hb))
  have cancel := clear_pair hm hp power odd ht hk hd unique z hz
  have ml : l ≡ 2*(k*c) [MOD p] := by
    have md := ((Nat.modEq_zero_iff_dvd.mpr cancel).mul_right c).add_right l
    rw [add_mul,add_right_comm (t*c) (k*c) l,eq,zero_mul,zero_add] at md
    have reduced : k*(q*l+c) ≡ k*c [MOD p] := by
      simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dp l)).add_right c).mul_left k
    rw [two_mul]
    exact md.symm.trans (reduced.add_right (k*c))
  have twice := ml.eq_of_lt_of_lt (by omega) kb
  refine ⟨q*k,dvd_mul_right _ _,?_⟩
  rw [twice] at eq
  apply Nat.eq_of_mul_eq_mul_right hc
  nlinarith only [congrArg (fun r : ℕ => r*c) ht,congrArg (fun r : ℕ => q*r) eq]

/-- Test any divisor m of n, even if n+1 has no large prime divisor. -/
theorem divisor_obstruction {n m c q : ℕ} (hn : 0 < n) (nm : n = m*c)
    (hq : q.Prime) (odd : 3 ≤ q) (small : c < q)
    (div : q ∣ m+1) (big : 3*c*n < q^3)
    (z : ℤ) (hz : ∑ i ∈ n.divisors, (1 : ℚ) / ((i : ℚ)+1) = z) :
    ∃ X : ℕ, q ∣ X ∧ m+1 + X = 2*X^2 := by
  exact power_obstruction hn nm hq (by rw [pow_one] : q = q^1) odd small div
    (by nlinarith only [big]) z hz

#print axioms power_obstruction

theorem obstruction {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (odd : 3 ≤ q)
    (div : q ∣ n+1) (big : 3*(n+1) < q^3)
    (z : ℤ) (hz : ∑ i ∈ n.divisors, (1 : ℚ) / ((i : ℚ)+1) = z) :
    ∃ X : ℕ, q ∣ X ∧ n+1 + X = 2*X^2 := by
  exact divisor_obstruction (c := 1) hn (by simp) hq odd (by omega) div (by omega) z hz

#print axioms divisor_obstruction
#print axioms obstruction
end ShiftedLargePrime
