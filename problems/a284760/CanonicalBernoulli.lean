import QuarticPairing

namespace OMA.A284760

open Finset

/-- The Kummer transfer proved in the upstream A284760 R2.H1. Keeping
this interface explicit allows the exact landed proof to be replayed
without vendoring the upstream proof source. -/
def BernoulliTotientTransfer : Prop :=
  ∀ {p v e t : ℕ}, p.Prime → 7 ≤ p → 0 < v → 2 < e → 2 < t →
    v < e → v < t → Even e → Even t → ¬ p ∣ e → ¬ p ∣ e + 1 → ¬ p ∣ t + 1 →
    ¬ p - 1 ∣ t → e ≡ t [MOD (p ^ v).totient] →
    p ^ v ∣ (bernoulli e).num.natAbs → p ^ v ∣ (bernoulli t).num.natAbs

private theorem index_units_of_prime_dvd_add_three {p e : ℕ} (hp : 7 ≤ p) (h : p ∣ e + 3) :
    (¬ p ∣ e) ∧ (¬ p ∣ e + 1) := by
  constructor
  · intro hn
    have hh := Nat.dvd_sub h hn
    rw [show e + 3 - e = 3 by omega] at hh
    exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) hh)
  · intro hn
    have hh := Nat.dvd_sub h hn
    rw [show e + 3 - (e + 1) = 2 by omega] at hh
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hh)

private theorem prime_power_has_index_room (p a : ℕ) (hp : 7 ≤ p) (ha : 0 < a) :
    2 * a + 4 ≤ p ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => simpa using (show 6 ≤ p by omega)
    | succ a =>
      have h := ih (by omega)
      rw [pow_succ]
      have hmul := Nat.mul_le_mul h hp
      omega

private theorem canonical_totient_factorization (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    (p ^ (2 * a)).totient = p ^ a * (p ^ (a - 1) * (p - 1)) := by
  conv_lhs => rw [show 2 * a = 2 * a - 1 + 1 by omega, Nat.totient_prime_pow_succ hp]
  rw [← mul_assoc, ← pow_add, show a + (a - 1) = 2 * a - 1 by omega]

/-- At p^a*t, the canonical exponent comes from the positive
representative of the cofactor t modulo p^(a−1)(p−1). -/
theorem canonical_exponent_eq_of_prime_power_mul (p a t : ℕ)
    (hp : p.Prime) (hp7 : 7 ≤ p) (ha : 0 < a) (ht : 0 < t) :
    (p ^ a * t - 3) % (p ^ (2 * a)).totient =
      p ^ a * (((t - 1) % (p ^ (a - 1) * (p - 1))) + 1) - 3 := by
  let l := p ^ (a - 1) * (p - 1)
  let r := ((t - 1) % l) + 1
  have hl : 0 < l := Nat.mul_pos (pow_pos hp.pos _) (by omega)
  have hr : r ≤ l := by
    have := Nat.mod_lt (t - 1) hl
    dsimp [r]
    omega
  have hpr : p ^ a ≤ p ^ a * r := Nat.le_mul_of_pos_right _ (by dsimp [r]; omega)
  have hpt : p ^ a ≤ p ^ a * t := Nat.le_mul_of_pos_right _ ht
  have hroom := prime_power_has_index_room p a hp7 ha
  have hmod : r ≡ t [MOD l] := by
    simpa only [r, Nat.sub_add_cancel (by omega : 1 ≤ t)] using (Nat.mod_modEq (t - 1) l).add_right 1
  have hmul := hmod.mul_left' (p ^ a)
  have hsub := hmul.sub (by omega : 3 ≤ p ^ a * r) (by omega : 3 ≤ p ^ a * t) (Nat.ModEq.refl 3)
  have hbound : p ^ a * r - 3 < p ^ a * l := by
    have := Nat.mul_le_mul_left (p ^ a) hr
    omega
  change (p ^ a * r - 3) % (p ^ a * l) = (p ^ a * t - 3) % (p ^ a * l) at hsub
  rw [canonical_totient_factorization p a hp ha]
  exact (by simpa only [Nat.mod_eq_of_lt hbound] using hsub.symm)

private theorem canonical_exponent_conditions (n p a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (ha : 0 < a) (hdiv : p ^ a ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hclass : ¬ p - 1 ∣ n - 3) :
    let k := (n - 3) % (p ^ (2 * a)).totient
    2 * a < k ∧ Even k ∧ ((¬ p ∣ k) ∧ (¬ p ∣ k + 1)) ∧ (¬ p - 1 ∣ k) := by
  let m := (p ^ (2 * a)).totient
  let k := (n - 3) % m
  have hpa : p ^ a ∣ m := by
    dsimp [m]
    rw [canonical_totient_factorization p a hp ha]
    exact dvd_mul_right _ _
  have hper : p - 1 ∣ m := by
    dsimp [m]
    rw [canonical_totient_factorization p a hp ha]
    exact (dvd_mul_left (p - 1) _).trans (dvd_mul_left _ _)
  have hmod : k ≡ n - 3 [MOD m] := Nat.mod_modEq _ _
  have hsum : k + 3 ≡ n [MOD m] := by
    simpa only [Nat.sub_add_cancel (by omega : 3 ≤ n)] using hmod.add_right 3
  have hkdiv : p ^ a ∣ k + 3 :=
    Nat.modEq_zero_iff_dvd.mp ((hsum.of_dvd hpa).trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  have hkroom : 2 * a < k := by
    have h := (prime_power_has_index_room p a hp7 ha).trans (Nat.le_of_dvd (by omega) hkdiv)
    omega
  have hpodd := hp.odd_of_ne_two (by omega)
  have heven : Even (p - 1) := by
    obtain ⟨j, hj⟩ := hpodd
    exact ⟨j, by omega⟩
  have hne : Even (n - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hke : Even k := by
    have hmod2 := hmod.of_dvd ((even_iff_two_dvd.mp heven).trans hper)
    rw [Nat.even_iff] at hne ⊢
    change k % 2 = (n - 3) % 2 at hmod2
    exact hmod2.trans hne
  have hkclass : ¬ p - 1 ∣ k := by
    intro h
    exact hclass (Nat.modEq_zero_iff_dvd.mp
      ((hmod.of_dvd hper).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  have hpda : p ∣ p ^ a := dvd_pow_self p ha.ne'
  exact ⟨hkroom, hke, index_units_of_prime_dvd_add_three hp7 (hpda.trans hkdiv), hkclass⟩

/-- At every prime power p^a dividing an odd n, the original
Bernoulli numerator test is equivalent to the test at the least
representative of n−3 modulo φ(p^(2a)). -/
theorem bernoulli_num_dvd_iff_at_canonical_exponent
    (transfer : BernoulliTotientTransfer) (n p a : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (ha : 0 < a) (hdiv : p ^ a ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hclass : ¬ p - 1 ∣ n - 3) :
    let k := (n - 3) % (p ^ (2 * a)).totient
    (p ^ (2 * a) ∣ (bernoulli (n - 3)).num.natAbs) ↔
      p ^ (2 * a) ∣ (bernoulli k).num.natAbs := by
  let m := (p ^ (2 * a)).totient
  let k := (n - 3) % m
  change (p ^ (2 * a) ∣ (bernoulli (n - 3)).num.natAbs) ↔
    p ^ (2 * a) ∣ (bernoulli k).num.natAbs
  have hmod : k ≡ n - 3 [MOD m] := Nat.mod_modEq _ _
  have hnroom : 2 * a < n - 3 := by
    have h := (prime_power_has_index_room p a hp7 ha).trans (Nat.le_of_dvd (by omega) hdiv)
    omega
  have hne : Even (n - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  obtain ⟨hkroom, hke, ⟨hku, hkd⟩, hkclass⟩ :=
    canonical_exponent_conditions n p a hp hp7 ha hdiv hn ho hclass
  change 2 * a < k at hkroom
  have hpda : p ∣ p ^ a := dvd_pow_self p ha.ne'
  have hndiv : p ∣ (n - 3) + 3 := by
    rw [Nat.sub_add_cancel (by omega : 3 ≤ n)]
    exact hpda.trans hdiv
  obtain ⟨hnu, hnd⟩ := index_units_of_prime_dvd_add_three hp7 hndiv
  exact ⟨transfer hp hp7 (by omega) (by omega) (by omega) hnroom hkroom
      hne hke hnu hnd hkd hkclass hmod.symm,
    transfer hp hp7 (by omega) (by omega) (by omega) hkroom hnroom
      hke hne hku hkd hnd hclass hmod⟩

/-- The canonical numerator condition can be evaluated by a modular
moment on the prime-power block. -/
theorem canonical_bernoulli_num_dvd_iff_cube_moment
    (n p a : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (ha : 0 < a) (hdiv : p ^ a ∣ n)
    (hn : 7 ≤ n) (ho : Odd n) (hclass : ¬ p - 1 ∣ n - 3) (hpred : ¬ p - 1 ∣ n - 5) :
    let k := (n - 3) % (p ^ (2 * a)).totient
    p ^ (2 * a) ∣ (bernoulli k).num.natAbs ↔ ((p : ℤ) ^ a) ^ 3 ∣ rangeMoment ℤ (p ^ a) k := by
  let m := (p ^ (2 * a)).totient
  let k := (n - 3) % m
  have hp : p.Prime := Fact.out
  obtain ⟨hkroom, hke, ⟨_, hkd⟩, hkclass⟩ :=
    canonical_exponent_conditions n p a hp hp7 ha hdiv hn ho hclass
  change 2 * a < k at hkroom
  have hk4 : 4 ≤ k := by
    obtain ⟨j, hj⟩ := hke
    change k = j + j at hj
    omega
  have hper : p - 1 ∣ m := by
    dsimp [m]
    rw [canonical_totient_factorization p a hp ha]
    exact (dvd_mul_left (p - 1) _).trans (dvd_mul_left _ _)
  have hmod : k ≡ n - 3 [MOD m] := Nat.mod_modEq _ _
  have hkpred : ¬ p - 1 ∣ k - 2 := by
    intro h
    have hsub := (hmod.of_dvd hper).sub (by omega : 2 ≤ k) (by omega : 2 ≤ n - 3) (Nat.ModEq.refl 2)
    rw [show n - 3 - 2 = n - 5 by omega] at hsub
    exact hpred (Nat.modEq_zero_iff_dvd.mp (hsub.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
  change (p ^ (2 * a) ∣ (bernoulli k).num.natAbs) ↔ _
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact (primePower_cube_dvd_moment_iff_bernoulli_num p a k (by omega) ha hk4
    hke hkd hkclass hkpred).symm

/-- All the local Bernoulli tests for quartic vanishing can use
canonical prime-power representatives. -/
theorem quartic_zero_iff_canonical_bernoulli_tests (transfer : BernoulliTotientTransfer)
    (n : ℕ) (hn : 7 ≤ n) (ho : Odd n) :
    n ^ 4 ∣ (∑ i ∈ Ico 1 n, i ^ (n - 2)) ↔
      (¬ 3 ∣ n) ∧
        ∀ p a t : ℕ, p.Prime → n = p ^ (a + 1) * t → 0 < t → t.Coprime p →
          7 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5) ∧
          p ^ (2 * (a + 1)) ∣ (bernoulli ((n - 3) % (p ^ (2 * (a + 1))).totient)).num.natAbs := by
  have htest := quartic_zero_iff_primePower_bernoulli_num n hn ho
  constructor
  · intro hd
    obtain ⟨h3, hall⟩ := htest.mp hd
    refine ⟨h3, ?_⟩
    intro p a t hp hfactor ht htp
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨h5, hclass, hpred, hnum⟩ := hall p a t hp hfactor ht htp
    have hdiv : p ^ (a + 1) ∣ n := ⟨t, hfactor⟩
    have hp7 : 7 ≤ p := by
      by_contra! h
      have hp5 : p = 5 := by
        have h6 : ¬ Nat.Prime 6 := by decide
        by_contra! hh
        exact h6 (by rwa [show p = 6 by omega] at hp)
      subst p
      have hc := (quartic_zero_bernoulli_combo_index n 5 hn ho h5
        ((dvd_pow_self _ (by omega : a + 1 ≠ 0)).trans hdiv) hd).1
      have hlt : (n - 3) % (5 - 1) < 4 := Nat.mod_lt _ (by decide)
      omega
    refine ⟨hp7, hclass, hpred, ?_⟩
    apply (bernoulli_num_dvd_iff_at_canonical_exponent transfer n p (a + 1) hp hp7
      (by omega) hdiv hn ho hclass).mp
    rw [← Int.natCast_pow] at hnum
    exact Int.natCast_dvd.mp hnum
  · rintro ⟨h3, hall⟩
    apply htest.mpr ⟨h3, ?_⟩
    intro p a t hp hfactor ht htp
    obtain ⟨hp7, hclass, hpred, hnum⟩ := hall p a t hp hfactor ht htp
    refine ⟨by omega, hclass, hpred, ?_⟩
    rw [← Int.natCast_pow]
    apply Int.natCast_dvd.mpr
    exact (bernoulli_num_dvd_iff_at_canonical_exponent transfer n p (a + 1) hp hp7
      (by omega) ⟨t, hfactor⟩ hn ho hclass).mpr hnum

end OMA.A284760
