import RepeatedPrimeMoments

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

private theorem canonical_cube_moment_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (n p a : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (ha : 0 < a) (hpn : p ^ a ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let e := (n - 3) % (p ^ (2 * a)).totient
    rangeMoment (ZMod (p ^ (3 * a))) (p ^ a) e = 0 := by
  let R := ZMod (p ^ (3 * a))
  let e := (n - 3) % (p ^ (2 * a)).totient
  have hp : p.Prime := Fact.out
  have hpn' : p ∣ n := (dvd_pow_self p ha.ne').trans hpn
  obtain ⟨htests, hnum⟩ := (quartic_zero_iff_bernoulli_num n hn ho).mp hd
  obtain ⟨_, hclass, hpred⟩ := htests p hp hpn'
  have hcast : (p : ℤ) ^ a ∣ (n : ℤ) := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr hpn
  have horig : p ^ (2 * a) ∣ (bernoulli (n - 3)).num.natAbs := by
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow, Nat.mul_comm 2 a, pow_mul]
    exact (pow_dvd_pow_of_dvd hcast 2).trans hnum
  have heNum : p ^ (2 * a) ∣ (bernoulli e).num.natAbs :=
    (bernoulli_num_dvd_iff_at_canonical_exponent transfer n p a hp hp7 ha hpn hn ho hclass).mp horig
  have cube : (p : ℤ) ^ (3 * a) ∣ rangeMoment ℤ (p ^ a) e := by
    simpa only [← pow_mul, Nat.mul_comm a 3] using
      (canonical_bernoulli_num_dvd_iff_cube_moment n p a hp7 ha hpn hn ho hclass hpred).mp heNum
  rw [← Nat.cast_pow] at cube
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr cube
  change Int.castRingHom R _ = 0 at h
  simpa only [rangeMoment, map_sum, map_pow, map_natCast] using h

/-- The precision-`v` Bernoulli test stabilizes along a fixed cofactor
residue class once the prime exponent reaches `v - 1`. -/
theorem stabilized_canonical_moment_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (p d v a t r : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hv : 2 ≤ v) (hvd : v ≤ 2 * d)
    (hda : d ≤ a) (ha : v - 1 ≤ a) (ht : Odd t)
    (hr₀ : 0 < r) (_hr₁ : r ≤ p - 1) (htr : t ≡ r [MOD p - 1])
    (hz : (p ^ a * t) ^ 4 ∣ ∑ i ∈ Ico 1 (p ^ a * t), i ^ (p ^ a * t - 2)) :
    let k := p ^ (v - 1) * r - 3
    rangeMoment (ZMod (p ^ (d + v))) (p ^ d) k = 0 := by
  let b := v - 1
  let n := p ^ a * t
  let n₀ := p ^ b * r
  let m := (p ^ v).totient
  have hp : p.Prime := Fact.out
  have hb : 0 < b := by dsimp [b]; omega
  have hparoom : 2 * a + 4 ≤ n := (prime_power_has_index_room p a hp7 (by omega)).trans
    (Nat.le_mul_of_pos_right (p ^ a) ht.pos)
  have hn : 7 ≤ n := hp7.trans
    ((Nat.le_of_dvd (pow_pos hp.pos a) (dvd_pow_self p (by omega))).trans
      (Nat.le_mul_of_pos_right _ ht.pos))
  have hn₀large : 2 * b + 4 ≤ n₀ := (prime_power_has_index_room p b hp7 hb).trans
    (Nat.le_mul_of_pos_right (p ^ b) hr₀)
  have hn₀ : 7 ≤ n₀ := hp7.trans ((Nat.le_of_dvd (by exact pow_pos hp.pos _)
    (dvd_pow_self p hb.ne')).trans (Nat.le_mul_of_pos_right _ hr₀))
  have ho : Odd n := ((hp.odd_of_ne_two (by omega)).pow).mul ht
  have hm : m = p ^ b * (p - 1) := by
    change (p ^ v).totient = _
    conv_lhs => rw [show v = b + 1 by dsimp [b]; omega, Nat.totient_prime_pow_succ hp]
  have hpmod : p ≡ 1 [MOD p - 1] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr (dvd_refl _)).symm
  have hpow : p ^ (a - b) ≡ 1 [MOD p - 1] := by simpa using hpmod.pow (a - b)
  have hmod : n ≡ n₀ [MOD m] := by
    rw [hm]
    have h := (hpow.mul_left' (p ^ b)).mul_right t
    rw [mul_one, ← pow_add, show b + (a - b) = a by omega] at h
    exact h.trans (htr.mul_left' (p ^ b))
  have hindex : n - 3 ≡ n₀ - 3 [MOD m] :=
    hmod.sub (by omega) (by omega) (Nat.ModEq.refl 3)
  have hper : p - 1 ∣ m := by
    rw [hm]
    exact dvd_mul_left _ _
  have hn' : p ∣ n := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t
  obtain ⟨hclasses, hnum⟩ := (quartic_zero_iff_bernoulli_num n hn ho).mp hz
  obtain ⟨_, hclass, hpred⟩ := hclasses p hp hn'
  let k := n₀ - 3
  have heven : Even (n - 3) := by
    obtain ⟨j, hj⟩ := ho
    exact ⟨j - 1, by omega⟩
  have hperiod_even : 2 ∣ p - 1 := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨j, by omega⟩
  have hke : Even k := by
    rw [Nat.even_iff] at heven ⊢
    have hh := hindex.of_dvd (hperiod_even.trans hper)
    change (n - 3) % 2 = k % 2 at hh
    exact hh.symm.trans heven
  have hkclass : ¬ p - 1 ∣ k := by
    intro hh
    exact hclass (Nat.modEq_zero_iff_dvd.mp
      ((hindex.of_dvd hper).trans (Nat.modEq_zero_iff_dvd.mpr hh)))
  have hkpred : ¬ p - 1 ∣ k - 2 := by
    intro hh
    have hsub := (hindex.of_dvd hper).sub (by omega : 2 ≤ n - 3)
      (by change 2 ≤ n₀ - 3; omega : 2 ≤ k) (Nat.ModEq.refl 2)
    rw [show n - 3 - 2 = n - 5 by omega] at hsub
    exact hpred (Nat.modEq_zero_iff_dvd.mp (hsub.trans (Nat.modEq_zero_iff_dvd.mpr hh)))
  have hkdiv : p ∣ k + 3 := by
    rw [show k + 3 = n₀ by change n₀ - 3 + 3 = n₀; omega]
    exact dvd_mul_of_dvd_left (dvd_pow_self p hb.ne') r
  have hndiv : p ∣ n - 3 + 3 := by rwa [Nat.sub_add_cancel (by omega : 3 ≤ n)]
  have ⟨hnu, hnd⟩ := index_units_of_prime_dvd_add_three hp7 hndiv
  have hkd := (index_units_of_prime_dvd_add_three hp7 hkdiv).2
  have hkroom : v < k := by
    change v < n₀ - 3
    omega
  have hcast : (p : ℤ) ^ a ∣ (n : ℤ) := by
    rw [← Nat.cast_pow]
    exact Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  have hpv : p ^ v ∣ (bernoulli (n - 3)).num.natAbs := by
    apply Int.natCast_dvd.mp
    rw [Nat.cast_pow]
    have hh := (pow_dvd_pow_of_dvd hcast 2).trans hnum
    rw [← pow_mul] at hh
    exact (pow_dvd_pow (p : ℤ) (by omega : v ≤ a * 2)).trans hh
  have hnumk : p ^ v ∣ (bernoulli k).num.natAbs :=
    transfer hp hp7 (by omega) (by omega) (by change 2 < n₀ - 3; omega) (by omega) hkroom
      heven hke hnu hnd hkd hkclass hindex hpv
  have hnumk' := Int.natCast_dvd.mpr hnumk
  rw [Nat.cast_pow] at hnumk'
  have hmom := (primePower_dvd_moment_iff_bernoulli_num p d v k (by omega)
    (by omega) hvd (by change 4 ≤ n₀ - 3; omega) hke hkd hkclass hkpred).mpr hnumk'
  rw [← Nat.cast_pow] at hmom
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hmom
  change Int.castRingHom (ZMod (p ^ (d + v))) _ = 0 at h
  simpa only [rangeMoment, map_sum, map_pow, map_natCast] using h

/-- The stabilized test can be written directly in terms of the
input and any certified prime-power divisor. -/
theorem stabilized_input_moment_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (n p d v a : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hv : 2 ≤ v) (hvd : v ≤ 2 * d)
    (hda : d ≤ a) (ha : v - 1 ≤ a) (hpn : p ^ a ∣ n) (ho : Odd n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let r := ((n - 1) % (p - 1)) + 1
    let k := p ^ (v - 1) * r - 3
    rangeMoment (ZMod (p ^ (d + v))) (p ^ d) k = 0 := by
  let r := ((n - 1) % (p - 1)) + 1
  obtain ⟨t, ht⟩ := hpn
  have htodd : Odd t := by
    have hh : Odd (p ^ a * t) := ht ▸ ho
    exact (Nat.odd_mul.mp hh).2
  have hnr : r ≡ n [MOD p - 1] := by
    simpa only [r, Nat.sub_add_cancel ho.pos] using (Nat.mod_modEq (n - 1) (p - 1)).add_right 1
  have hpone : p ≡ 1 [MOD p - 1] := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p - 1))).add_right 1)
  have hnt : n ≡ t [MOD p - 1] := by
    rw [ht]
    simpa only [one_pow, one_mul] using (hpone.pow a).mul_right t
  exact stabilized_canonical_moment_eq_zero_of_quartic_zero transfer p d v a t r hp7 hv hvd
    hda ha htodd (by dsimp [r]; omega)
    (by have := Nat.mod_lt (n - 1) (by omega : 0 < p - 1); dsimp [r]; omega)
    (hnt.symm.trans hnr.symm) (ht ▸ hz)

/-- At precision twice the block exponent, the test uses the cube modulus. -/
theorem stabilized_canonical_cube_moment_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (p d a t r : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hd : 0 < d) (ha : 2 * d - 1 ≤ a) (ht : Odd t)
    (hr₀ : 0 < r) (hr₁ : r ≤ p - 1) (htr : t ≡ r [MOD p - 1])
    (hz : (p ^ a * t) ^ 4 ∣ ∑ i ∈ Ico 1 (p ^ a * t), i ^ (p ^ a * t - 2)) :
    let k := p ^ (2 * d - 1) * r - 3
    rangeMoment (ZMod (p ^ (3 * d))) (p ^ d) k = 0 := by
  let k := p ^ (2 * d - 1) * r - 3
  have hh := stabilized_canonical_moment_eq_zero_of_quartic_zero transfer p d (2 * d) a t r
    hp7 (by omega) le_rfl (by omega) ha ht hr₀ hr₁ htr hz
  exact (congrArg (fun m => rangeMoment (ZMod (p ^ m)) (p ^ d) k = 0)
    (show d + 2 * d = 3 * d by omega)).mp hh

private theorem canonical_short_moment_conditions
    (n p a : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) (ha : 2 ≤ a)
    (hpn : p ^ a ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let e := (n - 3) % (p ^ (2 * a)).totient
    6 ≤ e ∧ Even e ∧ 4 ≤ e % (p - 1) ∧ ¬ p - 1 ∣ e - 4 := by
  let m := (p ^ (2 * a)).totient
  let e := (n - 3) % m
  have hp : p.Prime := Fact.out
  have hpn' : p ∣ n := (dvd_pow_self p (by omega : a ≠ 0)).trans hpn
  have htests := ((quartic_zero_iff_bernoulli_num n hn ho).mp hd).1
  obtain ⟨h5, hclass, _⟩ := htests p hp hpn'
  obtain ⟨heRoom, he, _, _⟩ := canonical_exponent_conditions n p a hp hp7 (by omega) hpn hn ho hclass
  change 2 * a < e at heRoom
  have hemin : 6 ≤ e := by
    obtain ⟨j, hj⟩ := he
    change e = j + j at hj
    omega
  have hper : p - 1 ∣ m := by
    dsimp [m]
    rw [canonical_totient_factorization p a hp (by omega)]
    exact (dvd_mul_left (p - 1) _).trans (dvd_mul_left _ _)
  have heq : e ≡ n - 3 [MOD m] := Nat.mod_modEq _ _
  have hsmall := heq.of_dvd hper
  obtain ⟨hl, _, _, hlowNum, _⟩ := quartic_zero_bernoulli_combo_index n p hn ho h5 hpn' hd
  change e % (p - 1) = (n - 3) % (p - 1) at hsmall
  have hk : 4 ≤ e % (p - 1) := hsmall.symm ▸ hl
  refine ⟨hemin, he, hk, ?_⟩
  intro h
  have hh := (Nat.modEq_zero_iff_dvd.mpr h).add_right 4
  rw [Nat.sub_add_cancel (by omega : 4 ≤ e), zero_add] at hh
  change e % (p - 1) = 4 % (p - 1) at hh
  rw [Nat.mod_eq_of_lt (by omega : 4 < p - 1)] at hh
  have hi : (n - 3) % (p - 1) = 4 := hsmall.symm.trans hh
  change (p : ℤ) ∣ (bernoulli ((n - 3) % (p - 1))).num at hlowNum
  rw [hi, show (bernoulli 4).num = -1 by decide +kernel] at hlowNum
  exact hp.not_dvd_one (Int.natCast_dvd.mp hlowNum)

/-- At every squared prime divisor, quartic vanishing forces the
short sixth-power residue at the canonical exponent to vanish. -/
theorem short_canonical_sixth_residue_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (n p : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hpn : p ^ 2 ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let R := ZMod (p ^ 6)
    let e := (n - 3) % (p ^ 4).totient
    let k := e % (p - 1)
    let c := e / (p - 1)
    (6 : R) * shortPrimeMoment R p 1 5 k c +
      (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) *
        shortPrimeMoment R p 3 3 (k - 2) c = 0 := by
  let R := ZMod (p ^ 6)
  let m := (p ^ 4).totient
  let e := (n - 3) % m
  have hp : p.Prime := Fact.out
  have hzero : rangeMoment R (p ^ 2) e = 0 :=
    canonical_cube_moment_eq_zero_of_quartic_zero transfer n p 2 hp7 (by decide) hpn hn ho hd
  obtain ⟨hemin, he, hk, hep⟩ :=
    canonical_short_moment_conditions n p 2 hp7 (by decide) hpn hn ho hd
  have hphi : m = p ^ 2 * (p ^ (2 - 1) * (p - 1)) :=
    canonical_totient_factorization p 2 hp (by decide)
  have hmod : e ≡ n - 3 [MOD m] := Nat.mod_modEq _ _
  have heDiv : p ^ 2 ∣ e + 3 := by
    have h := hmod.add_right 3
    rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at h
    apply Nat.modEq_zero_iff_dvd.mp
    exact (h.of_dvd (by rw [hphi]; exact dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hpn)
  have hc : 4 ≤ e / (p - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).mpr
    have hle := Nat.le_of_dvd (by omega : 0 < e + 3) heDiv
    have hsq : 7 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hp7
    omega
  have hshort := square_prime_sixth_moment_short p e hp7 hemin he hep hk hc
  change _ = 0
  rw [← hshort, hzero, mul_zero]

/-- Once a squared-prime test has a cubed divisor, its canonical
exponent depends only on the input class modulo p−1. -/
theorem square_canonical_exponent_of_cube_dvd (n p : ℕ) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hpn : p ^ 3 ∣ n) (hn : 7 ≤ n) :
    (n - 3) % (p ^ 4).totient = p ^ 3 * (((n - 1) % (p - 1)) + 1) - 3 := by
  let r := ((n - 1) % (p - 1)) + 1
  let N := p ^ 3 * r
  have hr₀ : 0 < r := by dsimp [r]; omega
  have hr₁ : r ≤ p - 1 := by
    have := Nat.mod_lt (n - 1) (by omega : 0 < p - 1)
    dsimp [r]
    omega
  have hnr : r ≡ n [MOD p - 1] := by
    simpa only [r, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (Nat.mod_modEq (n - 1) (p - 1)).add_right 1
  have hpone : p ≡ 1 [MOD p - 1] := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.zero_add] using
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p - 1))).add_right 1)
  have hNn : N ≡ n [MOD p - 1] := by
    have h := (hpone.pow 3).mul hnr
    simpa only [N, one_pow, one_mul] using h
  have hzero : N ≡ n [MOD p ^ 3] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hpn).symm
  have hcop := ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)).pow_left 3
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hzero, hNn⟩
  have hlarge := (prime_power_has_index_room p 3 hp7 (by decide)).trans
    (Nat.le_mul_of_pos_right (p ^ 3) hr₀)
  have hsub := hmod.sub (by omega : 3 ≤ N) (by omega : 3 ≤ n) (Nat.ModEq.refl 3)
  have hbound : N - 3 < p ^ 3 * (p - 1) := by
    have := Nat.mul_le_mul_left (p ^ 3) hr₁
    dsimp [N]
    omega
  change (N - 3) % (p ^ 3 * (p - 1)) = (n - 3) % (p ^ 3 * (p - 1)) at hsub
  change (n - 3) % (p ^ 4).totient = N - 3
  rw [show (p ^ 4).totient = p ^ 3 * (p - 1) from Nat.totient_prime_pow_succ hp 3]
  exact (by simpa only [Nat.mod_eq_of_lt hbound] using hsub.symm)

/-- At multiplicity at least three, the sixth-power residue uses
two short sums at an exponent fixed by the input class. -/
theorem stabilized_short_sixth_residue_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (n p : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hpn : p ^ 3 ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let R := ZMod (p ^ 6)
    let e := p ^ 3 * (((n - 1) % (p - 1)) + 1) - 3
    let k := e % (p - 1)
    let c := e / (p - 1)
    (6 : R) * shortPrimeMoment R p 1 5 k c +
      (e : R) * (↑(e - 1 : ℕ) : R) * ((p : R) ^ 2 - 1) *
        shortPrimeMoment R p 3 3 (k - 2) c = 0 := by
  have hsq := (pow_dvd_pow p (by decide : 2 ≤ 3)).trans hpn
  simpa only [square_canonical_exponent_of_cube_dvd n p Fact.out hp7 hpn hn] using
    short_canonical_sixth_residue_eq_zero_of_quartic_zero transfer n p hp7 hsq hn ho hd

/-- At every cubed prime divisor, the canonical ninth-power test is
a combination of one squared-block moment and one prime-block moment. -/
theorem canonical_ninth_residue_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (n p : ℕ) [Fact p.Prime]
    (hp7 : 7 ≤ p) (hpn : p ^ 3 ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let R := ZMod (p ^ 9)
    let e := (n - 3) % (p ^ 6).totient
    (6 : R) * (p : R) * rangeMoment R (p ^ 2) e +
      (e : R) * (↑(e - 1 : ℕ) : R) * (p : R) ^ 6 * ((p : R) ^ 2 - 1) *
        rangeMoment R p (e - 2) = 0 := by
  let R := ZMod (p ^ 9)
  let e := (n - 3) % (p ^ 6).totient
  have hzero : rangeMoment R (p ^ 3) e = 0 :=
    canonical_cube_moment_eq_zero_of_quartic_zero transfer n p 3 hp7 (by decide) hpn hn ho hd
  obtain ⟨hemin, he, _, hep⟩ :=
    canonical_short_moment_conditions n p 3 hp7 (by decide) hpn hn ho hd
  have h := cube_prime_moment_mod_ninth p e hp7 hemin he hep
  change _ = 0
  rw [← h, hzero, mul_zero]

/-- At every cubed prime divisor, the canonical ninth-power residue
can be computed using only three short prime-block sums. -/
theorem short_canonical_ninth_residue_eq_zero_of_quartic_zero
    (transfer : BernoulliTotientTransfer) (n p : ℕ) [Fact p.Prime]
    (hpn : p ^ 3 ∣ n) (hn : 7 ≤ n) (ho : Odd n)
    (hd : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let R := ZMod (p ^ 9)
    let e := (n - 3) % (p ^ 6).totient
    let k := e % (p - 1)
    let c := e / (p - 1)
    60 * shortPrimeMoment R p 2 7 k c +
      10 * (e : R) * (↑(e - 1) : R) * ((p : R) ^ 4 - 1) *
        shortPrimeMoment R p 4 5 (k - 2) c +
      4 * (e.choose 4 : R) * ((p : R) ^ 2 - 1) * (3 * (p : R) ^ 2 - 7) *
        shortPrimeMoment R p 6 3 (k - 4) c = 0 := by
  let R := ZMod (p ^ 9)
  let m := (p ^ 6).totient
  let e := (n - 3) % m
  let j := (n - 3) % (p - 1)
  have hp : p.Prime := Fact.out
  have hpn' : p ∣ n := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hpn
  have h5 := ((prime_obstructions_of_quartic_zero n (by omega) ho hd).2 p hp hpn').1
  obtain ⟨hl, hu, hEven, hnum, _⟩ := quartic_zero_bernoulli_combo_index n p hn ho h5 hpn' hd
  change 4 ≤ j at hl
  change j ≤ p - 3 at hu
  change Even j at hEven
  change (p : ℤ) ∣ (bernoulli j).num at hnum
  have hj : 8 ≤ j := by
    by_contra! h
    obtain ⟨u, hu⟩ := hEven
    have hc : j = 4 ∨ j = 6 := by omega
    rcases hc with h4 | h6
    · rw [h4, show (bernoulli 4).num = -1 by decide +kernel] at hnum
      exact hp.not_dvd_one (Int.natCast_dvd.mp hnum)
    · rw [h6, show (bernoulli 6).num = 1 by decide +kernel] at hnum
      exact hp.not_dvd_one (Int.natCast_dvd.mp hnum)
  have hp11 : 11 ≤ p := by omega
  have hzero : rangeMoment R (p ^ 3) e = 0 :=
    canonical_cube_moment_eq_zero_of_quartic_zero transfer n p 3 (by omega) (by decide) hpn hn ho hd
  obtain ⟨_, he, _, hep₄⟩ :=
    canonical_short_moment_conditions n p 3 (by omega) (by decide) hpn hn ho hd
  have hphi : m = p ^ 3 * (p ^ (3 - 1) * (p - 1)) :=
    canonical_totient_factorization p 3 hp (by decide)
  have hper : p - 1 ∣ m := by rw [hphi]; exact (dvd_mul_left (p - 1) _).trans (dvd_mul_left _ _)
  have hmod : e ≡ n - 3 [MOD m] := Nat.mod_modEq _ _
  have hsmall := hmod.of_dvd hper
  change e % (p - 1) = j at hsmall
  have hk : 8 ≤ e % (p - 1) := hsmall.symm ▸ hj
  have hemin : 8 ≤ e := hk.trans (Nat.mod_le _ _)
  have hep₆ : ¬ p - 1 ∣ e - 6 := by
    intro h
    have hh := (Nat.modEq_zero_iff_dvd.mpr h).add_right 6
    rw [Nat.sub_add_cancel (by omega : 6 ≤ e), zero_add] at hh
    change e % (p - 1) = 6 % (p - 1) at hh
    rw [Nat.mod_eq_of_lt (by omega : 6 < p - 1)] at hh
    omega
  have heDiv : p ^ 3 ∣ e + 3 := by
    have h := hmod.add_right 3
    rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at h
    apply Nat.modEq_zero_iff_dvd.mp
    exact (h.of_dvd (by rw [hphi]; exact dvd_mul_right _ _)).trans (Nat.modEq_zero_iff_dvd.mpr hpn)
  have hc : 6 ≤ e / (p - 1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < p - 1)).mpr
    have hle := Nat.le_of_dvd (by omega : 0 < e + 3) heDiv
    have hsq : 11 * p ≤ p ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hp11
    have hcub := Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)
    omega
  have hshort := cube_prime_ninth_moment_short p e hp11 hemin he hep₄ hep₆ hk hc
  change _ = 0
  rw [← hshort, hzero, mul_zero]

end OMA.A284760
