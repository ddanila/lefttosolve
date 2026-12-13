import CubeIdentity

/-!
Two tests suffice for the cube cofactor in mo-315770.R3.H2.
The obstruction at the largest divisor alone was described by @lb7932
in desk note #1238562. Here the next divisor supplies a second congruence.
-/

namespace CubeExtension

theorem incompatible (p q : ℤ) (hq : 2 ≤ q) (hp : q ≤ p)
    (ha : p*q^3+1 ∣ (q^6-1)*(q^2+1))
    (hb : p*q^2+1 ∣ (q^6-1)*(q^2+1)) : False := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  let t := q*u-v
  have he : (q-1)*((q^6-1)*(q^2+1)) = (p*q^3+1)*(p*q^2+1)*t := by
    unfold t
    linear_combination q*(p*q^2+1)*hu - (p*q^3+1)*hv
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have h6 : 1 < q^6 := one_lt_pow₀ (by omega : 1 < q) (by decide)
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (p*q^3+1)*(p*q^2+1))
    rw [← he]
    have : 0 < q-1 := by omega
    positivity
  have hdiv : q^2 ∣ t+q-1 := by
    refine ⟨(q-1)*(q^6+q^4-1) - (p^2*q^3+p*q+p)*t, ?_⟩
    linear_combination -he
  have hlow : q^2-q+1 ≤ t := by
    have := Int.le_of_dvd (by omega) hdiv
    omega
  have hA : q^4-1 < p*q^3+1 := by nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q^3 by positivity)]
  have hB : q^3-1 < p*q^2+1 := by nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q^2 by positivity)]
  have h3 : 1 < q^3 := one_lt_pow₀ (by omega : 1 < q) (by decide)
  have h4 : 1 < q^4 := one_lt_pow₀ (by omega : 1 < q) (by decide)
  have hpos : 0 < q^2-q+1 := by nlinarith
  have hlt : (q^4-1)*(q^3-1)*(q^2-q+1) < (p*q^3+1)*(p*q^2+1)*t := by
    apply lt_of_lt_of_le (b := (p*q^3+1)*(p*q^2+1)*(q^2-q+1))
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hA (by omega : 0 < q^3-1) |>.trans (mul_lt_mul_of_pos_left hB (by positivity))) hpos
    · exact mul_le_mul_of_nonneg_left hlow (by positivity)
  rw [← he] at hlt
  exact (ne_of_lt hlt) (by ring)

def bound (q : ℕ) := (q^6-1)*(q^2+1)

lemma cover (q : ℕ) (hq : q.Prime) (r : ℕ) (hr : r = q^2 ∨ r = q^3) :
    Nat.lcm ((q^3).divisors.lcm fun s => s+1)
      (((q^3).divisors.erase r).lcm fun s => Nat.dist r s) ∣ q^3 * bound q := by
  have h1 := hq.one_lt
  have h2 : q < q^2 := by nlinarith
  have h3 : q^2 < q^3 := by nlinarith
  have h6 : 1 ≤ q^6 := pow_pos hq.pos _
  have hminus : q-1 ∣ q^6-1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub (by omega), Int.natCast_sub h6]
    push_cast
    exact ⟨(q:ℤ)^5+q^4+q^3+q^2+q+1, by ring⟩
  have hd2 : q^2-1 ∣ q^6-1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub (by omega), Int.natCast_sub h6]
    push_cast
    exact ⟨(q:ℤ)^4+q^2+1, by ring⟩
  have hd3 : q^3-1 ∣ q^6-1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub (by omega), Int.natCast_sub h6]
    push_cast
    exact ⟨(q:ℤ)^3+1, by ring⟩
  have liftD {a b : ℕ} (ha : a ∣ q^3) (hb : b ∣ q^6-1) :
      a*b ∣ q^3 * bound q := Nat.mul_dvd_mul ha (dvd_mul_of_dvd_left hb _)
  have liftB {b : ℕ} (hb : b ∣ q^6-1) : b ∣ q^3 * bound q :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hb _) _
  have f1 : q ∣ q^3 := dvd_pow_self q (by decide)
  have f2 : q^2 ∣ q^3 := pow_dvd_pow q (by decide)
  apply Nat.lcm_dvd <;> apply Finset.lcm_dvd
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hq 3).mp hs
    interval_cases i
    · simp only [pow_zero]
      rcases Nat.even_or_odd q with he|ho
      · exact dvd_mul_of_dvd_left ((even_iff_two_dvd.mp he).trans f1) _
      · apply liftB
        exact (even_iff_two_dvd.mp (by simpa [Nat.even_sub (by omega : 1 ≤ q)] using ho : Even (q-1))).trans hminus
    · rw [pow_one]
      apply liftB
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub h6]
      push_cast
      exact ⟨(q:ℤ)^5-q^4+q^3-q^2+q-1, by ring⟩
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · apply liftB
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub h6]
      push_cast
      exact ⟨(q:ℤ)^3-1, by ring⟩
  · intro s hs
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hq 3).mp hs
    rcases hr with rfl|rfl <;> interval_cases i <;> try simp only [pow_zero, pow_one] at *
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
      exact liftB hd2
    · rw [Nat.dist_eq_sub_of_le_right h2.le, show q^2-q = q*(q-1) by rw [Nat.mul_sub, mul_one]; congr 1; ring]
      exact liftD f1 hminus
    · contradiction
    · rw [Nat.dist_eq_sub_of_le h3.le, show q^3-q^2 = q^2*(q-1) by rw [Nat.mul_sub, mul_one]; congr 1]
      exact liftD f2 hminus
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
      exact liftB hd3
    · rw [Nat.dist_eq_sub_of_le_right (by omega), show q^3-q = q*(q^2-1) by rw [Nat.mul_sub, mul_one]; congr 1; ring]
      exact liftD f1 hd2
    · rw [Nat.dist_eq_sub_of_le_right h3.le, show q^3-q^2 = q^2*(q-1) by rw [Nat.mul_sub, mul_one]; congr 1]
      exact liftD f2 hminus
    · contradiction

open OMA.R_mo_315770_R3

theorem cube_test (p q : ℕ) (hq : q.Prime) (hp : q ≤ p)
    (first : p*q^3+1 ∣ Nat.lcm ((q^3).divisors.lcm fun s => s+1)
      (((q^3).divisors.erase (q^3)).lcm fun s => Nat.dist (q^3) s)) :
    ¬ p*q^2+1 ∣ Nat.lcm ((q^3).divisors.lcm fun s => s+1)
      (((q^3).divisors.erase (q^2)).lcm fun s => Nat.dist (q^2) s) := by
  intro second
  have strip (r : ℕ) (hr : r = q^2 ∨ r = q^3)
      (hd : p*r+1 ∣ q^3 * bound q) :
      (p:ℤ)*r+1 ∣ ((q:ℤ)^6-1)*(q^2+1) := by
    have hqr : q ∣ r := by
      rcases hr with rfl|rfl <;> exact dvd_pow_self q (by decide)
    have hc : Nat.Coprime (p*r+1) (p*r) := by
      rw [add_comm, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
    have h := ((hc.of_dvd_right (dvd_mul_of_dvd_right hqr p)).pow_right 3).dvd_of_dvd_mul_left hd
    have h' := Int.natCast_dvd_natCast.mpr h
    unfold bound at h'
    rw [Nat.cast_mul (q^6-1), Int.natCast_sub (pow_pos hq.pos 6)] at h'
    push_cast at h'
    exact h'
  apply incompatible p q (by exact_mod_cast hq.two_le) (by exact_mod_cast hp)
  · simpa using strip _ (.inr rfl) (first.trans (cover q hq _ (.inr rfl)))
  · simpa using strip _ (.inl rfl) (second.trans (cover q hq _ (.inl rfl)))

theorem not_integral (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (z : ℤ) :
    ∑ d ∈ (p*q^3).divisors, (1 : ℚ) / ((d : ℚ) + 1) ≠ z := by
  intro hz
  have ht := necessary OMA.solution (q^3) p (pow_pos hq.pos _) hp z hz
  exact cube_test p q hq hle
    (ht _ ((Nat.mem_divisors_prime_pow hq 3).mpr ⟨3, le_rfl, rfl⟩))
    (ht _ ((Nat.mem_divisors_prime_pow hq 3).mpr ⟨2, by decide, rfl⟩))

end CubeExtension

#print axioms CubeExtension.not_integral
