import Factor6263TwoMillion
import Squared6263

namespace OMA.A284760

open Finset

/-- The short Bernoulli index retains all common divisors of the
input and the predecessor of the tested prime. -/
theorem shortBernoulliIndex_gcd (n p : ℕ) (hn : 3 ≤ n) :
    (((n - 3) % (p - 1)) + 3).gcd (p - 1) = n.gcd (p - 1) := by
  have h := (Nat.mod_modEq (n - 3) (p - 1)).add_right 3
  rw [Nat.sub_add_cancel hn] at h
  exact h.gcd_eq

theorem shortBernoulliIndex_coprime_of_minFac (n : ℕ) (hn : 3 ≤ n) :
    (((n - 3) % (n.minFac - 1)) + 3).Coprime (n.minFac - 1) := by
  change _ = 1
  rw [shortBernoulliIndex_gcd n _ hn]
  apply Nat.coprime_of_dvd
  intro q hq hqn hqp
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hp2 := hp.two_le
  have hlo := Nat.minFac_le_of_dvd hq.two_le hqn
  have hhi := Nat.le_of_dvd (by omega : 0 < n.minFac - 1) hqp
  omega

/-- If p−1 is twice a multiple of a divisor q of an odd quartic
zero, the short index at p is one of b odd multiples of q minus three. -/
theorem quartic_zero_bernoulli_index_and_class_of_even_step_pred (n p q b : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : 7 ≤ q) (hb : 0 < b)
    (hstep : p - 1 = q * (2 * b)) (hqn : q ∣ n) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ j : Fin b, n ≡ q * (2 * j.val + 1) [MOD p - 1] ∧
      (p : ℤ) ∣ (bernoulli (q * (2 * j.val + 1) - 3)).num := by
  obtain ⟨t, ht⟩ := hqn
  have htodd : Odd t := (Nat.odd_mul.mp (ht ▸ ho)).2
  let r := t % (2 * b)
  have hrlt : r < 2 * b := Nat.mod_lt _ (by omega)
  have hrodd : r % 2 = 1 := by
    change (t % (2 * b)) % 2 = 1
    rw [Nat.mod_mod_of_dvd t (dvd_mul_right 2 b)]
    exact Nat.odd_iff.mp htodd
  let j : Fin b := ⟨r / 2, by omega⟩
  have hj : 2 * j.val + 1 = r := by dsimp [j]; omega
  have hrpos : 1 ≤ r := by omega
  have hqr : 3 ≤ q * r := (show 3 ≤ q by omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))
  have hrl : q * r < p - 1 := by
    rw [hstep]
    exact Nat.mul_lt_mul_of_pos_left hrlt (by omega)
  have hnmod : n ≡ q * r [MOD p - 1] := by
    rw [ht, hstep]
    exact (Nat.mod_modEq t (2 * b)).symm.mul_left' q
  have hidx := hnmod.sub (by omega : 3 ≤ n) hqr (Nat.ModEq.refl 3)
  change (n - 3) % (p - 1) = (q * r - 3) % (p - 1) at hidx
  rw [Nat.mod_eq_of_lt (by omega : q * r - 3 < p - 1)] at hidx
  have hp5 : 5 ≤ p := by
    have h := Nat.le_mul_of_pos_right q (by omega : 0 < 2 * b)
    omega
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨j, hj.symm ▸ hnmod, ?_⟩
  rw [hj, ← hidx]
  exact (quartic_zero_bernoulli_index n p hn ho hp5 hpn hz).2.2.2

theorem quartic_zero_bernoulli_index_of_even_step_pred (n p q b : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hq : 7 ≤ q) (hb : 0 < b)
    (hstep : p - 1 = q * (2 * b)) (hqn : q ∣ n) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ j : Fin b, (p : ℤ) ∣ (bernoulli (q * (2 * j.val + 1) - 3)).num := by
  obtain ⟨j, _, hj⟩ :=
    quartic_zero_bernoulli_index_and_class_of_even_step_pred n p q b
      hn ho hp hq hb hstep hqn hpn hz
  exact ⟨j, hj⟩

/-- The link to 6263 restricts the allowed Bernoulli indices to one
progression modulo gcd(b, 3131). -/
theorem quartic_zero_bernoulli_index_of_6263_link (n p b : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hb : 0 < b)
    (hstep : p - 1 = 6263 * (2 * b)) (h6263 : 6263 ∣ n) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ j : Fin b, j.val ≡ 1644 [MOD b.gcd 3131] ∧
      (p : ℤ) ∣ (bernoulli (6263 * (2 * j.val + 1) - 3)).num := by
  obtain ⟨j, hj, hnum⟩ :=
    quartic_zero_bernoulli_index_and_class_of_even_step_pred n p 6263 b
      hn ho hp (by decide) hb hstep h6263 hpn hz
  let d := b.gcd 3131
  have hd6262 : 2 * d ∣ 6262 :=
    Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right b 3131)
  have hdpred : 2 * d ∣ p - 1 := by
    rw [hstep]
    exact (Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left b 3131)).trans (dvd_mul_left _ _)
  have hq : 6263 ≡ 1 [MOD 2 * d] := (by decide : 6263 ≡ 1 [MOD 6262]).of_dvd hd6262
  have hclass := (quartic_zero_6263_class n hn ho h6263 hz).of_dvd hd6262
  have hr : 2 * j.val + 1 ≡ 3289 [MOD 2 * d] := by
    have hh := hq.mul_right (2 * j.val + 1)
    rw [one_mul] at hh
    exact hh.symm.trans ((hj.of_dvd hdpred).symm.trans hclass)
  have hr' : 2 * j.val + 1 ≡ 2 * 1644 + 1 [MOD 2 * d] := hr
  exact ⟨j, Nat.ModEq.mul_left_cancel' (by decide)
    (Nat.ModEq.add_right_cancel' 1 hr'), hnum⟩

/-- The shared residue reduces the linked-prime certificate to
b / gcd(b, 3131) Bernoulli indices. -/
theorem quartic_zero_bernoulli_index_of_6263_link_progression (n p b : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hb : 0 < b)
    (hstep : p - 1 = 6263 * (2 * b)) (h6263 : 6263 ∣ n) (hpn : p ∣ n)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let d := b.gcd 3131
    ∃ i : Fin (b / d),
      (p : ℤ) ∣ (bernoulli (6263 * (2 * (1644 % d + d * i.val) + 1) - 3)).num := by
  obtain ⟨j, hj, hnum⟩ :=
    quartic_zero_bernoulli_index_of_6263_link n p b hn ho hp hb hstep h6263 hpn hz
  let d := b.gcd 3131
  have hdvd : d ∣ b := Nat.gcd_dvd_left _ _
  have hd : 0 < d := Nat.gcd_pos_of_pos_left 3131 hb
  have hi : j.val / d < b / d := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.div_mul_cancel hdvd]
    exact j.isLt
  have hjEq : 1644 % d + d * (j.val / d) = j.val := by
    change j.val % d = 1644 % d at hj
    rw [← hj, Nat.mod_add_div]
  refine ⟨⟨j.val / d, hi⟩, ?_⟩
  change (p : ℤ) ∣ (bernoulli (6263 * (2 * (1644 % d + d * (j.val / d)) + 1) - 3)).num
  rwa [hjEq]

private theorem eq_one_or_prime_of_small_divisor (d B : ℕ) (hd : 0 < d)
    (hbound : d < B ^ 2) (hlarge : ∀ q : ℕ, q.Prime → q ∣ d → B ≤ q) :
    d = 1 ∨ d.Prime := by
  by_cases h : d = 1
  · exact Or.inl h
  · right
    by_contra hp
    have hlo := hlarge d.minFac (Nat.minFac_prime h) (Nat.minFac_dvd d)
    exact (not_le_of_gt hbound)
      ((Nat.pow_le_pow_left hlo 2).trans (Nat.minFac_sq_le_self hd hp))

/-- Up to 2·6263·B, an admissible index can share only 6263 or a single
larger prime with the predecessor of the tested prime. -/
theorem shortBernoulliIndex_gcd_of_small_prime_with_6263 (n p B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hB : 6263 ≤ B) (hbound : p ≤ 2 * (6263 * B))
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 6263 → B ≤ q)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ B ≤ g) := by
  let g := n.gcd (p - 1)
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgpred : g ∣ p - 1 := Nat.gcd_dvd_right _ _
  have hp2 := hp.two_le
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgn (by omega)
  rw [shortBernoulliIndex_gcd n p (by omega)]
  change g = 1 ∨ g = 6263 ∨ (g.Prime ∧ B ≤ g)
  by_cases hpne : p = 2
  · subst p
    exact Or.inl (Nat.gcd_one_right n)
  have heven : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne
    exact ⟨k, by omega⟩
  have hcop := ho.coprime_two_left.coprime_dvd_right hgn
  have htwog := Nat.le_of_dvd (by omega : 0 < p - 1) (hcop.mul_dvd_of_dvd_of_dvd heven hgpred)
  have hgl : g < 6263 * B := by omega
  by_cases h6263 : 6263 ∣ g
  · right
    left
    have h6263n := h6263.trans hgn
    have hclass := quartic_zero_6263_class n hn ho h6263n hz
    have hsingle : ¬ 6263 ^ 2 ∣ n := fun h =>
      not_quartic_zero_of_6263_square_dvd_in_class n hn ho h hclass hz
    obtain ⟨t, ht⟩ := h6263
    have htpos : 0 < t := by
      by_contra! h
      simp [show t = 0 by omega] at ht
      omega
    have htl : t < B := by
      apply Nat.lt_of_mul_lt_mul_left (a := 6263)
      simpa only [← ht] using hgl
    have htone : t = 1 := by
      by_contra h
      have hprime := Nat.minFac_prime h
      have hqt := Nat.minFac_dvd t
      have hqg : t.minFac ∣ g := ht ▸ dvd_mul_of_dvd_right hqt 6263
      have hne : t.minFac ≠ 6263 := by
        intro he
        have hpd : 6263 ∣ t := he ▸ hqt
        exact hsingle ((show 6263 ^ 2 ∣ g by rw [ht, pow_two]; exact Nat.mul_dvd_mul_left _ hpd).trans hgn)
      exact (not_le_of_gt htl) ((hlarge _ hprime (hqg.trans hgn) hne).trans (Nat.le_of_dvd htpos hqt))
    simpa [htone] using ht
  · rcases eq_one_or_prime_of_small_divisor g B hgpos
      (hgl.trans_le (by rw [pow_two]; exact Nat.mul_le_mul_right _ hB))
      (fun q hq hqd => hlarge q hq (hqd.trans hgn) fun he => h6263 (he ▸ hqd)) with he | hprime
    · exact Or.inl he
    · exact Or.inr (Or.inr ⟨hprime, hlarge _ hprime hgn fun he => h6263 (he ▸ dvd_refl g)⟩)

/-- The gcd of the reduced index plus three with the tested predecessor
inherits the exceptional-prime restrictions at every tested prime. -/
theorem shortBernoulliIndex_gcd_factor_restrictions (n p B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 6263 → B ≤ q)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    (¬ 6263 ^ 2 ∣ g) ∧ (∀ q : ℕ, q.Prime → q ∣ g → q ≠ 6263 → B ≤ q) := by
  rw [shortBernoulliIndex_gcd n p (by omega)]
  have hgn : n.gcd (p - 1) ∣ n := Nat.gcd_dvd_left _ _
  refine ⟨?_, fun q hq hqd hne => hlarge q hq (hqd.trans hgn) hne⟩
  intro hd
  have hs := hd.trans hgn
  have h6263 := (dvd_pow_self 6263 (by decide : (2 : ℕ) ≠ 0)).trans hs
  exact not_quartic_zero_of_6263_square_dvd_in_class n hn ho hs
    (quartic_zero_6263_class n hn ho h6263 hz) hz

/-- Below twice the square of the certified floor, the index gcd can
contain at most one nonexceptional prime factor, counted with multiplicity. -/
theorem shortBernoulliIndex_gcd_of_prime_lt_twice_floor_sq (n p B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hp : p.Prime) (hbound : p ≤ 2 * B ^ 2)
    (hlarge : ∀ q : ℕ, q.Prime → q ∣ n → q ≠ 6263 → B ≤ q)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    let g := (((n - 3) % (p - 1)) + 3).gcd (p - 1)
    g = 1 ∨ g = 6263 ∨ (g.Prime ∧ B ≤ g) ∨
      ∃ q, q.Prime ∧ B ≤ q ∧ q ≠ 6263 ∧ g = 6263 * q := by
  have hrest := shortBernoulliIndex_gcd_factor_restrictions n p B hn ho hlarge hz
  rw [shortBernoulliIndex_gcd n p (by omega)] at hrest ⊢
  let g := n.gcd (p - 1)
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgpred : g ∣ p - 1 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgn (by omega)
  rcases hrest with ⟨hsingle, hfloor⟩
  by_cases hp2 : p = 2
  · subst p
    exact Or.inl (Nat.gcd_one_right n)
  have htwo : 2 ∣ p - 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k, by omega⟩
  have hcop := ho.coprime_two_left.coprime_dvd_right hgn
  have hle := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p - 1)
    (hcop.mul_dvd_of_dvd_of_dvd htwo hgpred)
  have hglt : g < B ^ 2 := by omega
  by_cases hex : 6263 ∣ g
  · obtain ⟨q, hq⟩ := hex
    have hqpos : 0 < q := by
      by_contra! h
      simp [hq, show q = 0 by omega] at hgpos
    have hqno : ¬ 6263 ∣ q := by
      intro hd
      apply hsingle
      change 6263 ^ 2 ∣ g
      rw [hq, pow_two]
      exact Nat.mul_dvd_mul_left _ hd
    have hqd : q ∣ g := hq ▸ dvd_mul_left q 6263
    have hqlt : q < B ^ 2 := (Nat.le_of_dvd hgpos hqd).trans_lt hglt
    have hqfloor (s : ℕ) (hs : s.Prime) (hsq : s ∣ q) : B ≤ s :=
      hfloor s hs (hsq.trans hqd) fun he => hqno (he ▸ hsq)
    rcases eq_one_or_prime_of_small_divisor q B hqpos hqlt hqfloor with h | h
    · exact Or.inr (Or.inl (by simpa [h] using hq))
    · exact Or.inr (Or.inr (Or.inr ⟨q, h, hqfloor q h (dvd_refl q),
        fun he => hqno (he ▸ dvd_refl q), hq⟩))
  · rcases eq_one_or_prime_of_small_divisor g B hgpos hglt
      (fun q hq hqd => hfloor q hq hqd fun he => hex (he ▸ hqd)) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h, hfloor g h (dvd_refl g) fun he =>
        hex (he ▸ dvd_refl g)⟩))

private theorem pow_length_le_prod_of_lower_bound (B : ℕ) (xs : List ℕ)
    (h : ∀ p ∈ xs, B ≤ p) : B ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- When all other prime divisors are at least B, the surviving prime
6263 contributes at most one smaller factor to a quartic zero. -/
theorem quartic_zero_factor_count_bound_with_6263 (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 6263 → B ≤ p)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    if 6263 ∣ n then 6263 * B ^ (n.primeFactorsList.length - 1) ≤ n
    else B ^ n.primeFactorsList.length ≤ n := by
  have hn0 : n ≠ 0 := by omega
  by_cases hp : 6263 ∣ n
  · rw [if_pos hp]
    have hclass := quartic_zero_6263_class n hn ho hp hz
    have hsingle : ¬ 6263 ^ 2 ∣ n := fun h =>
      not_quartic_zero_of_6263_square_dvd_in_class n hn ho h hclass hz
    obtain ⟨t, rfl⟩ := hp
    have ht : t ≠ 0 := by
      intro h
      simp [h] at hn
    have hlen : (6263 * t).primeFactorsList.length = t.primeFactorsList.length + 1 := by
      have hh := (Nat.perm_primeFactorsList_mul (by decide : 6263 ≠ 0) ht).length_eq
      rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 6263), List.length_append] at hh
      simp only [List.length_singleton, Nat.add_comm 1] at hh
      exact hh
    have htprod := pow_length_le_prod_of_lower_bound B t.primeFactorsList fun q hq => by
      have hqt := Nat.dvd_of_mem_primeFactorsList hq
      apply hlarge q (Nat.prime_of_mem_primeFactorsList hq) (dvd_mul_of_dvd_right hqt 6263)
      rintro rfl
      exact hsingle (by rw [pow_two]; exact Nat.mul_dvd_mul_left 6263 hqt)
    rw [Nat.prod_primeFactorsList ht] at htprod
    rw [hlen, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left 6263 htprod
  · rw [if_neg hp]
    have hh := pow_length_le_prod_of_lower_bound B n.primeFactorsList fun q hq => by
      have hqn := Nat.dvd_of_mem_primeFactorsList hq
      exact hlarge q (Nat.prime_of_mem_primeFactorsList hq) hqn
        (fun he => hp (he ▸ hqn))
    simpa only [Nat.prod_primeFactorsList hn0] using hh

/-- The factor 6263 can survive its own cube test, but its cofactor
already has all prime factors at least B. Below 6263 * B² that cofactor
must therefore be prime. -/
theorem quartic_zero_6263_has_prime_cofactor_of_exceptional_bound (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hp : 6263 ∣ n)
    (hbound : n < 6263 * B ^ 2)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 6263 → B ≤ p)
    (hz : n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ∃ q, q.Prime ∧ B ≤ q ∧ q < B ^ 2 ∧ n = 6263 * q ∧ q ≡ 3289 [MOD 6262] := by
  have hclass := quartic_zero_6263_class n hn ho hp hz
  have hsingle : ¬ 6263 ^ 2 ∣ n := fun h =>
    not_quartic_zero_of_6263_square_dvd_in_class n hn ho h hclass hz
  obtain ⟨q, rfl⟩ := hp
  have hq : 1 < q := by
    by_contra! h
    obtain (rfl | rfl) : q = 0 ∨ q = 1 := by omega
    · simp at hn
    · exact hcomp (by norm_num)
  have hqlt : q < B ^ 2 := (Nat.mul_lt_mul_left (by decide : 0 < 6263)).mp hbound
  have hqno : ¬ 6263 ∣ q := fun h =>
    hsingle (by rw [pow_two]; exact Nat.mul_dvd_mul_left 6263 h)
  have hqfactors (p : ℕ) (hp : p.Prime) (hd : p ∣ q) : B ≤ p :=
    hlarge p hp (dvd_mul_of_dvd_right hd 6263) (fun he => hqno (he ▸ hd))
  have hqprime : q.Prime := by
    by_contra h
    have hm := Nat.minFac_prime (by omega : q ≠ 1)
    have hmin := hqfactors q.minFac hm (Nat.minFac_dvd q)
    exact (not_le_of_gt hqlt) ((Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega : 0 < q) h))
  have hmul : 6263 * q ≡ q [MOD 6262] := by
    simpa only [one_mul] using (by decide : 6263 ≡ 1 [MOD 6262]).mul_right q
  exact ⟨q, hqprime, hqfactors q hqprime (dvd_refl q), hqlt, rfl, hmul.symm.trans hclass⟩

/-- A screen that leaves 6263 as its only exception still excludes
all composites below B² whenever the separate cofactor check covers that bound. -/
theorem not_quartic_zero_of_composite_lt_sq_with_6263 (n B : ℕ)
    (hn : 7 ≤ n) (ho : Odd n) (hcomp : ¬ n.Prime) (hbound : n < B ^ 2)
    (hcover : B ^ 2 ≤ 6263 * 2508089)
    (hexclude : ∀ p : ℕ, p.Prime → 5 ≤ p → p < B → p ∣ n → p ≠ 6263 →
      ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2)) :
    ¬ n ^ 4 ∣ ∑ i ∈ Ico 1 n, i ^ (n - 2) := by
  by_cases hp : 6263 ∣ n
  · exact not_quartic_zero_of_composite_with_6263_lt_2508089_mul n hn ho hcomp hp (hbound.trans_le hcover)
  · apply not_quartic_zero_of_composite_lt_cutoff_sq n B hn ho hcomp hbound
    intro p hprime h5 hlt hpn
    exact hexclude p hprime h5 hlt hpn (fun he => hp (he ▸ hpn))

end OMA.A284760
