import OMAReductions.R_mo_315770_R3_H2_R1

/-! The three largest divisors suffice for a prime fourth power cofactor. -/
namespace FourthExtension

private theorem residue (p q t : ℤ)
    (he : (q-1)*(q^6-1)*(q^8-1) =
      (p*q^4+1)*(p*q^3+1)*(p*q^2+1)*t) :
    q^4 ∣ t-(q-1+p*q^2) := by
  let b := p+p^2*(q+q^2+q^3)+p^3*q^5
  let c := (q-1)*(q^10-q^2-q^4)
  have hc : (q-1)*(q^6-1)*(q^8-1) = q-1+q^4*c := by unfold c; ring
  have hb : (p*q^4+1)*(p*q^3+1)*(p*q^2+1) =
      1+p*q^2*(1+q)+q^4*b := by unfold b; ring
  rw [hc,hb] at he
  refine ⟨(1-p*q^2*(1+q))*(c-b*t)+p^2*(1+q)^2*t-p,?_⟩
  linear_combination -(1-p*q^2*(1+q))*he

theorem incompatible (p q : ℤ) (hq : 2 ≤ q) (hp : q ≤ p)
    (ha : p*q^4+1 ∣ (q^8-1)*(q^4+q^2+1))
    (hb : p*q^3+1 ∣ (q^8-1)*(q^4+q^2+1))
    (hc : p*q^2+1 ∣ (q^8-1)*(q^4+q^2+1)) : False := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  obtain ⟨w,hw⟩ := hc
  let t := q^3*u-(q^2+q)*v+w
  have he : (q-1)*(q^6-1)*(q^8-1) =
      (p*q^4+1)*(p*q^3+1)*(p*q^2+1)*t := by
    unfold t
    linear_combination q^3*(p*q^3+1)*(p*q^2+1)*hu -
      (q^2+q)*(p*q^4+1)*(p*q^2+1)*hv + (p*q^4+1)*(p*q^3+1)*hw
  have hq1 : 1 < q := by omega
  have pos : 0 < q := by omega
  have posp : 0 < p := by omega
  have h6 := one_lt_pow₀ hq1 (by decide : (6:ℕ) ≠ 0)
  have h8 := one_lt_pow₀ hq1 (by decide : (8:ℕ) ≠ 0)
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (p*q^4+1)*(p*q^3+1)*(p*q^2+1))
    rw [← he]
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hlt : p^3*q^9*t < q^15 := by
    calc
      _ = p*q^4*(p*q^3)*(p*q^2)*t := by ring
      _ ≤ (p*q^4+1)*(p*q^3+1)*(p*q^2+1)*t := by gcongr <;> omega
      _ = (q-1)*(q^6-1)*(q^8-1) := he.symm
      _ < q*q^6*q^8 := by
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by omega : q-1 < q)
          (by omega : 0 < q^6-1) |>.trans (mul_lt_mul_of_pos_left (by omega) pos))
          (by omega : 0 < q^8-1) |>.trans (mul_lt_mul_of_pos_left (by omega) (by positivity))
      _ = q^15 := by ring
  have psmall : p < q^2 := by
    by_contra! h
    apply hlt.not_ge
    calc
      q^15 = (q^2)^3*q^9*1 := by ring
      _ ≤ _ := by gcongr ; omega
  have tsmall : t < q^3 := by
    by_contra! h
    apply hlt.not_ge
    calc
      q^15 = q^3*q^9*q^3 := by ring
      _ ≤ _ := by gcongr
  have low : 0 < q-1+p*q^2-t := by
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg q)]
  have high : q-1+p*q^2-t < q^4 := by
    nlinarith [mul_le_mul_of_nonneg_right (show p+1 ≤ q^2 by omega) (sq_nonneg q)]
  have hd : q^4 ∣ q-1+p*q^2-t := by
    rw [← neg_sub]
    exact dvd_neg.mpr (residue p q t he)
  exact high.not_ge (Int.le_of_dvd low hd)

private def bound (q : ℕ) := (q^8-1)*(q^4+q^2+1)

private theorem pair (q : ℕ) (hq : q.Prime) (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 4) :
    (q^i-1)*(q^i+1) ∣ bound q := by
  apply Int.natCast_dvd_natCast.mp
  unfold bound
  rw [Nat.cast_mul, Nat.cast_mul, Int.natCast_sub (pow_pos hq.pos i),
      Int.natCast_sub (pow_pos hq.pos 8)]
  push_cast
  interval_cases i
  · exact ⟨((q:ℤ)^6+q^4+q^2+1)*(q^4+q^2+1), by ring⟩
  · exact ⟨((q:ℤ)^4+1)*(q^4+q^2+1), by ring⟩
  · exact ⟨(q:ℤ)^6+q^4+q^2+1, by ring⟩
  · exact ⟨(q:ℤ)^4+q^2+1, by ring⟩

theorem fourth_test (q p : ℕ) (hq : q.Prime) (hp : q ≤ p)
    (first : p*q^4+1 ∣ Nat.lcm ((q^4).divisors.lcm fun d => d+1)
      (((q^4).divisors.erase 1).lcm fun d => d-1)) :
    ∃ i < 4, ¬ p*q^i+1 ∣ Nat.lcm ((q^4).divisors.lcm fun s => s+1)
      (((q^4).divisors.erase (q^i)).lcm fun s => Nat.dist (q^i) s / Nat.gcd (q^i) (Nat.dist (q^i) s)) := by
  by_contra! passes
  have minus (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 4) : q^i-1 ∣ bound q :=
    (dvd_mul_right _ _).trans (pair q hq i hi hj)
  have plus : ((q^4).divisors.lcm fun s => s+1) ∣ q^4 * bound q := by
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hq 4).mp hs
    by_cases h : i = 0
    · simp only [h, pow_zero]
      rcases Nat.even_or_odd q with he|ho
      · exact dvd_mul_of_dvd_left ((even_iff_two_dvd.mp he).trans (dvd_pow_self q (by decide))) _
      · have hq2 := hq.two_le
        have hd := minus 1 le_rfl (by decide)
        rw [pow_one] at hd
        exact dvd_mul_of_dvd_right ((even_iff_two_dvd.mp
          (by simpa [Nat.even_sub (by omega : 1 ≤ q)] using ho : Even (q-1))).trans hd) _
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans (pair q hq i (by omega) hi)) _
  have gap (i j : ℕ) (h : i < j) (hj : j ≤ 4) :
      Nat.dist (q^i) (q^j) ∣ q^4 * bound q := by
    rw [Nat.dist_eq_sub_of_le (Nat.pow_le_pow_right hq.pos h.le),
        show q^j-q^i = q^i*(q^(j-i)-1) by rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le h.le]]
    exact Nat.mul_dvd_mul (pow_dvd_pow q (by omega)) (minus _ (by omega) (by omega))
  have strip (i : ℕ) (hi : i ≠ 0) (hd : p*q^i+1 ∣ q^4 * bound q) :
      (p:ℤ)*q^i+1 ∣ ((q:ℤ)^8-1)*(q^4+q^2+1) := by
    have hc : Nat.Coprime (p*q^i+1) (p*q^i) := by
      rw [add_comm, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
    have h := ((hc.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q hi) p)).pow_right 4).dvd_of_dvd_mul_left hd
    have h' := Int.natCast_dvd_natCast.mpr h
    unfold bound at h'
    rw [Nat.cast_mul (q^8-1), Int.natCast_sub (pow_pos hq.pos 8)] at h'
    push_cast at h'
    exact h'
  have test (i : ℕ) (hi : i ≠ 0) (hj : i < 4) :
      (p:ℤ)*q^i+1 ∣ ((q:ℤ)^8-1)*(q^4+q^2+1) := by
    apply strip i hi
    apply (passes i hj).trans
    apply Nat.lcm_dvd plus
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨j, h, rfl⟩ := (Nat.mem_divisors_prime_pow hq 4).mp hs
    apply (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)).trans
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact gap i j hl h
    · contradiction
    rw [Nat.dist_comm]
    exact gap j i hl hj.le
  apply incompatible p q (by exact_mod_cast hq.two_le) (by exact_mod_cast hp) _
    (test 3 (by decide) (by decide)) (test 2 (by decide) (by decide))
  apply strip 4 (by decide)
  apply first.trans
  apply Nat.lcm_dvd plus
  apply Finset.lcm_dvd
  intro s hs
  obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
  obtain ⟨j, h, rfl⟩ := (Nat.mem_divisors_prime_pow hq 4).mp hs
  exact dvd_mul_of_dvd_right (minus j (by by_contra! hz; simp [show j = 0 by omega] at hne) h) _

#print axioms fourth_test
end FourthExtension
