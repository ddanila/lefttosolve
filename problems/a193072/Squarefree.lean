import Mathlib

open ArithmeticFunction Finset
open scoped BigOperators

/-!
# Primitive prime divisors for odd lengths

For a natural base at least three, every odd order greater than one
is attained modulo a prime. This is the odd-length case of the
Bang–Zsigmondy theorem, proved here using cyclotomic evaluation and
lifting the exponent.
-/

namespace PrimitiveDivisors

/-- A nontrivial exact order dividing the length supplies a divisor of
the geometric sum. -/
theorem prime_dvd_geometric_sum_of_exact_order {p d k q : ℕ}
    (hd : 1 < d) (hq : q.Prime) (ho : orderOf (p : ZMod q) = d) (hdk : d ∣ k) :
    q ∣ ∑ i ∈ range k, p^i := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x ≠ 1 := by
    intro h
    have hh := orderOf_eq_one_iff.mpr h
    change orderOf x = d at ho
    omega
  have hpow : x^k = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ hdk)
  have hgeom := geom_sum_mul x k
  rw [hpow, sub_self] at hgeom
  have hz := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hx)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hz

open Polynomial
open scoped Nat

private noncomputable def cycloNat (p n : ℕ) := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs

private theorem order_of_cyclo_dvd {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ cycloNat p n) :
    orderOf (p : ZMod q) = ordCompl[q] n := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let k := n.factorization q
  have hm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  let _ : NeZero (m : ZMod q) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff m q).mp h)⟩
  have hm' : q^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hroot : (cyclotomic n (ZMod q)).IsRoot (p : ZMod q) := by
    have hz : (q : ℤ) ∣ (cyclotomic n ℤ).eval ↑p := Int.natCast_dvd.mpr hd
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
    rw [IsRoot.def]
    simpa using (cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod q))).trans hz'
  rw [← hm'] at hroot
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot).eq_orderOf.symm

private theorem cyclo_dvd_prime_is_largest_or_exact {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ cycloNat p n) :
    orderOf (p : ZMod q) = n ∨ (q ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) := by
  have ho := order_of_cyclo_dvd hn hq hd
  by_cases hqn : q ∣ n
  · right
    refine ⟨hqn, ?_⟩
    let _ : Fact q.Prime := ⟨hq⟩
    have hxp : (p : ZMod q) ≠ 0 := by
      intro hx
      rw [hx, orderOf_zero] at ho
      exact (Nat.not_dvd_ordCompl hq hn) (ho ▸ dvd_zero q)
    have hmod := ZMod.orderOf_dvd_card_sub_one hxp
    rw [ho] at hmod
    intro r hr hrn
    have he := Nat.ordProj_mul_ordCompl_eq_self n q
    rw [← he] at hrn
    rcases hr.dvd_mul.mp hrn with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq |>.mp (hr.dvd_of_dvd_pow h)).le
    · have hq1 := hq.one_lt
      have hh := Nat.le_of_dvd (by omega : 0 < q-1) (h.trans hmod)
      omega
  · left
    exact ho.trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hq).mpr (Or.inr hqn))

private theorem cyclo_factorization_le_one_of_dvd_index {p n q : ℕ} (hp : 1 < p)
    (hn : 1 < n) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hqC : q ∣ cycloNat p n) : (cycloNat p n).factorization q ≤ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let a := n.factorization q
  have ha : 0 < a := hq.factorization_pos_of_dvd hn.ne_zero hqn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let d := q^j*m
  have hnd : n = d*q := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self n q
    change q^a * m = n at hh
    rw [hj, pow_succ] at hh
    dsimp [d]
    nlinarith only [hh]
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hnd, hz] at hn
  have hlt : d < n := by
    rw [hnd]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.pos_of_ne_zero hd0)
  have hdivide : d ∣ n := ⟨q, hnd⟩
  have horder := order_of_cyclo_dvd hn.ne_zero hq hqC
  change orderOf (p : ZMod q) = m at horder
  have hqd : q ∣ p^d-1 := by
    have ho : orderOf (p : ZMod q) ∣ d := by
      rw [horder]
      exact dvd_mul_left _ _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.mp ho
  have hqpd : ¬ q ∣ p^d := by
    intro hh
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hh
    have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_one, hz, zero_sub, neg_eq_zero] at hz'
    exact one_ne_zero hz'
  have hval := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2)
    (one_lt_pow₀ hp hd0) hqd hqpd hq.ne_zero
  rw [one_pow, ← pow_mul, ← hnd, show padicValNat q q = 1 by simpa only [pow_one] using padicValNat.prime_pow (p := q) 1] at hval
  have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hdivide, hlt⟩)
  have heval := map_dvd (evalRingHom (p : ℤ)) hpoly
  change ((X^d-1)*cyclotomic n ℤ).eval (p : ℤ) ∣
    (X^n-1 : ℤ[X]).eval (p : ℤ) at heval
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at heval
  have hnat := Int.natAbs_dvd_natAbs.mpr heval
  have habs (i : ℕ) : ((p : ℤ)^i-1).natAbs = p^i-1 := by
    rw [← Int.natCast_pow, ← Int.natCast_one,
      ← Int.natCast_sub (one_le_pow₀ hp.le), Int.natAbs_natCast]
  rw [Int.natAbs_mul, habs, habs] at hnat
  change (p^d-1)*cycloNat p n ∣ p^n-1 at hnat
  have hA := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hd0)).ne'
  have hB := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hn.ne_zero)).ne'
  have hC : cycloNat p n ≠ 0 := by
    have hc := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne'
    change (p-1)^n.totient < cycloNat p n at hc
    omega
  have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero hA hC) hB).mpr hnat q
  rw [Nat.factorization_mul hA hC, Finsupp.add_apply, Nat.factorization_def _ hq,
    Nat.factorization_def (p^n-1) hq] at hle
  omega

/-- Any odd order greater than one is realized modulo a prime for a base at least three. -/
theorem exists_prime_of_exact_odd_order {p n : ℕ} (hp : 3 ≤ p) (hn : 1 < n) (hodd : Odd n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n := by
  let C := cycloNat p n
  have hp1 : 1 < p := by omega
  have hlow : (p-1)^n.totient < C := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp1.ne'
  have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
  have hc : 1 < C := by
    have hh := Nat.le_self_pow hpos.ne' (p-1)
    omega
  by_contra! hnone
  let q := C.minFac
  have hq : q.Prime := Nat.minFac_prime hc.ne'
  have hqd : q ∣ C := Nat.minFac_dvd _
  obtain ⟨hqn, hmax⟩ :=
    (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hq hqd).resolve_left (hnone q hq)
  have hq2 := hodd.ne_two_of_dvd_nat hqn
  have hval := cyclo_factorization_le_one_of_dvd_index hp1 hn hq hq2 hqn hqd
  change C.factorization q ≤ 1 at hval
  have hf : C.factorization = Finsupp.single q (C.factorization q) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i hne
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        obtain ⟨hrn, hmax'⟩ :=
          (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hr hd).resolve_left (hnone r hr)
        exact hne (le_antisymm (hmax' q hq hqn) (hmax r hr hrn))
      · exact Nat.factorization_eq_zero_of_not_prime _ hr
  have hCeq := Nat.eq_pow_of_factorization_eq_single hc.ne_zero hf
  have hcle : C ≤ q := by
    rw [hCeq]
    simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hval
  have htot := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hqn)
  rw [Nat.totient_prime hq] at htot
  have hlarge : q ≤ (p-1)^n.totient := by
    have htwo : 2 ≤ p-1 := by omega
    calc
      q ≤ 2^(q-1) := by
        have := (q-1).lt_two_pow_self
        omega
      _ ≤ 2^n.totient := Nat.pow_le_pow_right (by decide) htot
      _ ≤ (p-1)^n.totient := Nat.pow_le_pow_left htwo _
  omega

/-- An odd-length geometric sum has distinct prime divisors for all
nontrivial divisors of its length. None can equal the base. -/
theorem card_divisors_erase_one_le_of_prime_support {p k : ℕ} (T : Finset ℕ)
    (hp : 3 ≤ p) (hk : Odd k)
    (hs : ∀ q : ℕ, q.Prime → q ∣ (∑ i ∈ range k, p^i) → q ∈ T) :
    (k.divisors.erase 1).card ≤ (T.erase p).card := by
  let f := fun q : ℕ => orderOf (p : ZMod q)
  calc
    _ ≤ ((T.erase p).image f).card := by
      apply Finset.card_le_card
      intro d hd
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
      obtain ⟨hdk, hk0⟩ := Nat.mem_divisors.mp hm
      have hd0 := Nat.pos_of_dvd_of_pos hdk (Nat.pos_of_ne_zero hk0)
      have hd1 : 1 < d := by omega
      obtain ⟨q, hq, ho⟩ := exists_prime_of_exact_odd_order hp hd1 (hk.of_dvd_nat hdk)
      have hqp : q ≠ p := by
        intro heq
        subst q
        let _ : Fact p.Prime := ⟨hq⟩
        rw [ZMod.natCast_self, orderOf_zero] at ho
        omega
      have hqT := hs q hq (prime_dvd_geometric_sum_of_exact_order hd1 hq ho hdk)
      exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqT⟩, ho⟩
    _ ≤ _ := Finset.card_image_le

#print axioms card_divisors_erase_one_le_of_prime_support
#print axioms exists_prime_of_exact_odd_order

end PrimitiveDivisors

namespace A193072

private def localSum (p : ℕ) : ℕ := p^2+p+1

private theorem prime_dvd_localSum {p q : ℕ} (hq : q.Prime) (hd : q ∣ localSum p) :
    q = 3 ∨ q%3 = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x^2+x+1 = 0 := by
    have hc := (ZMod.natCast_eq_zero_iff (localSum p) q).mpr hd
    simpa [localSum, x] using hc
  by_cases h : x = 1
  · left
    have h3 : (3 : ZMod q) = 0 := by simpa [h, show (1+1+1 : ZMod q) = 3 by ring] using hx
    have hq3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hq3).resolve_left hq.ne_one
  · have hc : x^3 = 1 := by linear_combination (x-1)*hx
    have ho := orderOf_dvd_iff_pow_eq_one.mpr hc
    have he : orderOf x = 3 :=
      (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left (mt orderOf_eq_one_iff.mp h)
    have hx0 : x ≠ 0 := by intro hz; simp [hz] at hc
    have hdiv := ZMod.orderOf_dvd_card_sub_one hx0
    rw [he] at hdiv
    obtain ⟨w, hw⟩ := hdiv
    have := hq.pos
    omega

private theorem three_dvd_localSum {p : ℕ} (h : p%3 = 1) : 3 ∣ localSum p := by
  have hp : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff p 1 3).mpr (by exact h)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [localSum, hp]
  decide

private theorem localSum_dvd_blocks (p k : ℕ) :
    localSum p ∣ ∑ i ∈ range (3*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1) = 3*k+1+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, pow_succ p (3*k+1), pow_succ p (3*k)]
    have he : (∑ i ∈ range (3*k), p^i)+p^(3*k)+p^(3*k)*p+p^(3*k)*p*p =
        (∑ i ∈ range (3*k), p^i)+p^(3*k)*localSum p := by
      unfold localSum
      ring
    rw [he]
    exact ih.add (dvd_mul_left _ _)

private theorem local_subset_product_dvd {N : ℕ} (hn : N ≠ 0) (T : Finset ℕ)
    (hT : T ⊆ N.primeFactors) (hexp : ∀ p ∈ T, N.factorization p%3 = 1) :
    (∏ p ∈ T, localSum p) ∣ sigma 1 (N^2) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ ?_) (prod_dvd_prod_of_subset _ _ _ hT)
  intro p hp
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  have he := hexp p hp
  have hh : 2*N.factorization p+1 = 3*(2*(N.factorization p/3)+1) := by omega
  rw [hh]
  exact localSum_dvd_blocks p _

private theorem local_product_dvd {N : ℕ} (hn : N ≠ 0)
    (hexp : ∀ p ∈ N.primeFactors, N.factorization p%3 = 1) :
    (∏ p ∈ N.primeFactors, localSum p) ∣ sigma 1 (N^2) :=
  local_subset_product_dvd hn N.primeFactors (fun _ hp => hp) hexp

private theorem local_sum_dvd_sigma {N p : ℕ} (hn : N ≠ 0) (hp : p ∈ N.primeFactors)
    (he : N.factorization p%3 = 1) : localSum p ∣ sigma 1 (N^2) := by
  simpa only [Finset.prod_singleton] using
    local_subset_product_dvd hn {p} (Finset.singleton_subset_iff.mpr hp) (by simpa)

private theorem local_three_power_dvd {N : ℕ} (T : Finset ℕ)
    (hres : ∀ p ∈ T, p % 3 = 1)
    (hprod : (∏ p ∈ T, localSum p) ∣ sigma 1 (N^2)) :
    3^T.card ∣ sigma 1 (N^2) := by
  rw [← Finset.prod_const]
  exact (prod_dvd_prod_of_dvd _ _ (fun p hp => three_dvd_localSum (hres p hp))).trans hprod

private theorem support_three_power_dvd {N : ℕ} (T : Finset ℕ)
    (hT : T ⊆ N.primeFactors) (hres : ∀ p ∈ T, p % 3 = 1)
    (hprod : (∏ p ∈ N.primeFactors, localSum p) ∣ sigma 1 (N^2)) :
    3^T.card ∣ sigma 1 (N^2) :=
  local_three_power_dvd T hres ((prod_dvd_prod_of_subset T N.primeFactors localSum hT).trans hprod)

private theorem local_three_divisor_dvd {N e d : ℕ} (hn : N ≠ 0)
    (h3 : 3 ∈ N.primeFactors) (he : N.factorization 3 = e)
    (hd : d ∣ ∑ i ∈ range (2*e+1), (3:ℕ)^i) : d ∣ sigma 1 (N^2) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  refine dvd_trans ?_ (dvd_prod_of_mem _ h3)
  simpa only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, he] using hd

private theorem cast_eq_one_iff {p q : ℕ} (hq : q.Prime) :
    (p : ZMod q) = 1 ↔ p % q = 1 := by
  simpa only [Nat.cast_one, Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using
    (ZMod.natCast_eq_natCast_iff p 1 q)

/-- Exact divisibility criterion for a prime and a local geometric sum. -/
theorem prime_dvd_geometric_sum_iff {p q k : ℕ} (hq : q.Prime) :
    q ∣ (∑ i ∈ range k, p^i) ↔
      (p % q = 1 ∧ q ∣ k) ∨ (p % q ≠ 1 ∧ orderOf (p : ZMod q) ∣ k) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x = 1 ↔ p % q = 1 := cast_eq_one_iff hq
  rw [← (ZMod.natCast_eq_zero_iff _ q)]
  push_cast
  change (∑ i ∈ range k, x^i) = 0 ↔ _
  by_cases h : x = 1
  · have hr := hx.mp h
    simp [h, hr, ZMod.natCast_eq_zero_iff]
  · have hr := mt hx.mpr h
    simp only [hr, false_and, false_or, and_iff_right hr]
    rw [orderOf_dvd_iff_pow_eq_one]
    have hg := geom_sum_mul x k
    constructor
    · intro hz
      rw [hz, zero_mul] at hg
      exact sub_eq_zero.mp hg.symm
    · intro hk
      change x^k = 1 at hk
      rw [hk, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr h)

/-- A supported divisor of a local sum requires a nontrivial common
divisor between its length and q(q−1). -/
theorem not_coprime_of_prime_dvd_geometric_sum {p q k : ℕ} (hq : q.Prime) (hk : k ≠ 0)
    (hd : q ∣ (∑ i ∈ range k, p^i)) : ¬ Nat.Coprime k (q*(q-1)) := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro hc
  rcases (prime_dvd_geometric_sum_iff hq).mp hd with ⟨_, hqk⟩ | ⟨hp, ho⟩
  · exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hc hqk (dvd_mul_right _ _))
  · have hx : (p : ZMod q) ≠ 1 := mt (cast_eq_one_iff hq).mp hp
    have hx0 : (p : ZMod q) ≠ 0 := by
      intro hz
      have hh := orderOf_dvd_iff_pow_eq_one.mp ho
      rw [hz, zero_pow hk] at hh
      exact zero_ne_one hh
    have hdiv := ZMod.orderOf_dvd_card_sub_one hx0
    exact (mt orderOf_eq_one_iff.mp hx)
      (Nat.eq_one_of_dvd_coprimes hc ho (hdiv.trans (dvd_mul_left _ _)))

/-- If every local length is coprime to q(q−1) for every supported q,
the divisor sum is coprime to the input. -/
theorem sigma_sq_coprime_of_local_lengths {N : ℕ} (hn : N ≠ 0)
    (hcop : ∀ p ∈ N.primeFactors, ∀ q ∈ N.primeFactors,
      Nat.Coprime (2*N.factorization p+1) (q*(q-1))) :
    Nat.Coprime (sigma 1 (N^2)) N := by
  apply Nat.coprime_of_dvd
  intro q hq hsig hNq
  have hqm : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hNq, hn⟩
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)] at hsig
  obtain ⟨p, hp, hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hsig
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one] at hd
  exact not_coprime_of_prime_dvd_geometric_sum hq (by omega) hd (hcop p hp q hqm)

/-- The reduced numerator retains exactly the valuation that exceeds
the corresponding exponent of the original denominator. -/
theorem reduced_numerator_factorization {N : ℕ} (hn : N ≠ 0) (q : ℕ) :
    (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).factorization q =
      (sigma 1 (N^2)).factorization q - 2*N.factorization q := by
  have hn2 : N^2 ≠ 0 := pow_ne_zero _ hn
  have hs := (sigma_pos 1 _ hn2).ne'
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd hs hn2,
    Finsupp.tsub_apply, Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem reduced_numerator_not_prime {N : ℕ} (hn : N ≠ 0)
    (hpow : 3^(2*N.factorization 3+2) ∣ sigma 1 (N^2))
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) : False := by
  have hMv := (Nat.prime_three.pow_dvd_iff_le_factorization
    (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne').mp hpow
  have he := reduced_numerator_factorization hn 3
  rw [hprime.factorization, Finsupp.single_apply] at he
  split at he <;> omega

private theorem odd_prime_valuation_geom_sum {q p k : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : 1 < p)
    (hres : p % q = 1) (hk : k ≠ 0) :
    padicValNat q (∑ i ∈ range k, p^i) = padicValNat q k := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ p-1 := by
    refine ⟨p / q, ?_⟩
    have hdiv := Nat.mod_add_div p q
    rw [hres] at hdiv
    omega
  have hnd : ¬ q ∣ p := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hlte := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2) hp hd hnd hk
  let S := ∑ i ∈ range k, p^i
  have hgeom : S*(p-1)+1 = p^k := by
    simpa only [show p-1+1 = p by omega] using geom_sum_mul_add (p-1) k
  have hS : S ≠ 0 := by
    have hpow : 1 < p^k := one_lt_pow₀ hp hk
    intro hz
    simp [hz] at hgeom
    omega
  have heq : p^k-1 = S*(p-1) := by omega
  rw [one_pow, heq, padicValNat.mul hS (by omega : p-1 ≠ 0)] at hlte
  change padicValNat q S = _
  omega

/-- When the order modulo an odd prime is nontrivial and divides the
length, the valuation is the first power's valuation plus the
valuation of the length. -/
theorem odd_prime_valuation_geom_sum_of_order {p q k : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hp : 1 < p) (hk : k ≠ 0) (hres : p % q ≠ 1)
    (ho : orderOf (p : ZMod q) ∣ k) :
    padicValNat q (∑ i ∈ range k, p^i) =
      padicValNat q (p^(orderOf (p : ZMod q))-1) + padicValNat q k := by
  let _ : Fact q.Prime := ⟨hq⟩
  let d := orderOf (p : ZMod q)
  change d ∣ k at ho
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    have hh := orderOf_dvd_iff_pow_eq_one.mp ho
    rw [hz, zero_pow hk] at hh
    exact zero_ne_one hh
  have hdq : d ∣ q-1 := ZMod.orderOf_dvd_card_sub_one hp0
  have hd0 : d ≠ 0 := by
    intro hz
    have hh := Nat.zero_dvd.mp (hz ▸ ho)
    exact hk hh
  have hqd : ¬ q ∣ d := by
    intro h
    have hq1 := hq.one_lt
    have hle := Nat.le_of_dvd (by omega : 0 < q-1) (h.trans hdq)
    omega
  have hqd1 : q ∣ p^d-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one, sub_self]
  have hqpd : ¬ q ∣ p^d := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_pow, pow_orderOf_eq_one] at hz
    exact one_ne_zero hz
  obtain ⟨m, hm⟩ := ho
  change k = d*m at hm
  have hm0 : m ≠ 0 := by intro hz; simp [hm, hz] at hk
  have hp1 : 1 < p^d := one_lt_pow₀ hp hd0
  have hlte := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2) hp1 hqd1 hqpd hm0
  rw [one_pow, ← pow_mul, ← hm] at hlte
  have hpm : ¬ q ∣ p-1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [Nat.cast_sub hp.le, Nat.cast_one, sub_eq_zero] at hz
    exact hres ((cast_eq_one_iff hq).mp hz)
  let S := ∑ i ∈ range k, p^i
  have hgeom : S*(p-1)+1 = p^k := by
    simpa only [show p-1+1 = p by omega] using geom_sum_mul_add (p-1) k
  have hS : S ≠ 0 := by
    have hpow : 1 < p^k := one_lt_pow₀ hp hk
    intro hz
    simp [hz] at hgeom
    omega
  have heq : p^k-1 = S*(p-1) := by omega
  have hw : padicValNat q k = padicValNat q m := by
    rw [hm, padicValNat.mul hd0 hm0, padicValNat.eq_zero_of_not_dvd hqd, zero_add]
  rw [heq, padicValNat.mul hS (by omega : p-1 ≠ 0),
    padicValNat.eq_zero_of_not_dvd hpm, add_zero, ← hw] at hlte
  exact hlte

/-- Exact valuation of a local divisor sum at any odd prime, in
terms of its order modulo that prime and the length. -/
theorem odd_prime_valuation_geometric_sum {p q k : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hp : 1 < p) (hk : k ≠ 0) :
    padicValNat q (∑ i ∈ range k, p^i) =
      if p % q = 1 then padicValNat q k
      else if orderOf (p : ZMod q) ∣ k then
        padicValNat q (p^(orderOf (p : ZMod q))-1) + padicValNat q k
      else 0 := by
  by_cases hres : p % q = 1
  · rw [if_pos hres]
    exact odd_prime_valuation_geom_sum hq hq2 hp hres hk
  · rw [if_neg hres]
    by_cases ho : orderOf (p : ZMod q) ∣ k
    · rw [if_pos ho]
      exact odd_prime_valuation_geom_sum_of_order hq hq2 hp hk hres ho
    · rw [if_neg ho]
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      rcases (prime_dvd_geometric_sum_iff hq).mp hd with ⟨h, _⟩ | ⟨_, h⟩
      · exact hres h
      · exact ho h

/-- The contribution at q of a geometric sum with base p and length k. -/
noncomputable def localValuation (q p k : ℕ) : ℕ :=
  if p % q = 1 then padicValNat q k
  else if orderOf (p : ZMod q) ∣ k then
    padicValNat q (p^(orderOf (p : ZMod q))-1) + padicValNat q k
  else 0

/-- The exact valuation of the whole divisor sum at any odd prime. -/
theorem odd_prime_valuation_sigma_sq {N q : ℕ} (hn : N ≠ 0)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (sigma 1 (N^2)).factorization q =
      ∑ p ∈ N.primeFactors, localValuation q p (2*N.factorization p+1) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  rw [Nat.factorization_prod_apply]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_def _ hq]
    exact odd_prime_valuation_geometric_sum hq hq2
      (Nat.prime_of_mem_primeFactors hp).one_lt (by omega)
  · intro p _
    have hpos : 0 < ∑ i ∈ range (2*N.factorization p+1), p^i := by
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
    exact hpos.ne'

/-- The valuation of the reduced numerator at an odd prime is the
sum of the local contributions minus the denominator's valuation. -/
theorem odd_prime_valuation_reduced_numerator {N q : ℕ} (hn : N ≠ 0)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).factorization q =
      (∑ p ∈ N.primeFactors, localValuation q p (2*N.factorization p+1)) -
        2*N.factorization q := by
  rw [reduced_numerator_factorization hn, odd_prime_valuation_sigma_sq hn hq hq2]

/-- With a prime reduced numerator, an outside prime exists exactly
when that numerator itself does not divide the input. -/
theorem outside_prime_iff_reduced_numerator_not_dvd {N : ℕ} (hn : N ≠ 0)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    (∃ q : ℕ, q.Prime ∧ q ∣ sigma 1 (N^2) ∧ ¬ q ∣ N^2) ↔
      ¬ sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) ∣ N := by
  let M := sigma 1 (N^2)
  let P := M / M.gcd (N^2)
  have hM := (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne'
  change P.Prime at hprime
  change (∃ q : ℕ, q.Prime ∧ q ∣ M ∧ ¬ q ∣ N^2) ↔ ¬ P ∣ N
  constructor
  · rintro ⟨q, hq, hd, hqN2⟩
    have hqN : ¬ q ∣ N := fun h => hqN2 (dvd_pow h (by decide))
    have hv : 0 < M.factorization q := hq.factorization_pos_of_dvd hM hd
    have he := reduced_numerator_factorization hn q
    change P.factorization q = M.factorization q - 2*N.factorization q at he
    rw [Nat.factorization_eq_zero_of_not_dvd hqN, mul_zero, Nat.sub_zero,
      hprime.factorization, Finsupp.single_apply] at he
    split at he
    · simp [*] at hqN ⊢
    · omega
  · intro hPN
    exact ⟨P, hprime, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left M _),
      fun hd => hPN (hprime.dvd_of_dvd_pow hd)⟩

private theorem three_valuation_geom_sum_zero {p e : ℕ} (hres : p % 3 ≠ 1) :
    padicValNat 3 (∑ i ∈ range (2*e+1), p^i) = 0 := by
  have hsum (x : ZMod 3) (hx : x = 0 ∨ x = -1) :
      ∑ i ∈ range (2*e+1), x^i = 1 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [show 2*(e+1)+1 = (2*e+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih]
      rcases hx with rfl | rfl
      · simp
      · rw [pow_succ (-1 : ZMod 3) (2*e+1)]
        ring
  have hx : (p : ZMod 3) = 0 ∨ (p : ZMod 3) = -1 := by
    rcases (show p % 3 = 0 ∨ p % 3 = 2 by omega) with h | h
    · exact Or.inl ((ZMod.natCast_eq_zero_iff _ 3).mpr (Nat.dvd_of_mod_eq_zero h))
    · right
      rw [show (-1 : ZMod 3) = (2 : ℕ) by decide]
      exact (ZMod.natCast_eq_natCast_iff p 2 3).mpr h
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ 3).mpr hd
  push_cast at hz
  rw [hsum _ hx] at hz
  exact one_ne_zero hz

/-- The valuation of the whole divisor sum is the sum of the local
weights from supported primes congruent to one modulo three. -/
theorem three_valuation_sigma_sq {N : ℕ} (hn : N ≠ 0) :
    (sigma 1 (N^2)).factorization 3 =
      ∑ p ∈ N.primeFactors.filter (fun p => p % 3 = 1),
        padicValNat 3 (2*N.factorization p+1) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  rw [Nat.factorization_prod_apply, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.factorization_def _ Nat.prime_three]
    by_cases hres : p % 3 = 1
    · rw [if_pos hres]
      exact odd_prime_valuation_geom_sum Nat.prime_three (by decide)
        (Nat.prime_of_mem_primeFactors hp).one_lt hres (by omega)
    · rw [if_neg hres]
      exact three_valuation_geom_sum_zero hres
  · intro p _
    have hpos : 0 < ∑ i ∈ range (2*N.factorization p+1), p^i := by
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
    exact hpos.ne'

/-- Primes in the residue class one modulo an odd prime give a lower
bound on the valuation of the whole divisor sum. -/
theorem odd_prime_contributor_weight_le {N q : ℕ} (hn : N ≠ 0)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    (∑ p ∈ N.primeFactors.filter (fun p => p % q = 1),
      padicValNat q (2*N.factorization p+1)) ≤ (sigma 1 (N^2)).factorization q := by
  let T := N.primeFactors.filter (fun p => p % q = 1)
  let w := fun p => padicValNat q (2*N.factorization p+1)
  change ∑ p ∈ T, w p ≤ _
  apply (hq.pow_dvd_iff_le_factorization (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne').mp
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0), ← Finset.prod_pow_eq_pow_sum]
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ ?_)
    (prod_dvd_prod_of_subset _ _ _ (fun p hp => (mem_filter.mp hp).1))
  intro p hp
  have hmem := (mem_filter.mp hp).1
  have hres := (mem_filter.mp hp).2
  have hval := odd_prime_valuation_geom_sum hq hq2 (Nat.prime_of_mem_primeFactors hmem).one_lt
    hres (by omega : 2*N.factorization p+1 ≠ 0)
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  rw [show w p = _ from hval.symm]
  exact pow_padicValNat_dvd

/-- If the lower bound for an odd prime exceeds the denominator's
valuation, that prime must be the entire prime reduced numerator. -/
theorem reduced_numerator_eq_of_odd_prime_weight {N q : ℕ} (hn : N ≠ 0)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hweight : 2*N.factorization q < ∑ p ∈ N.primeFactors.filter (fun p => p % q = 1),
      padicValNat q (2*N.factorization p+1))
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) = q := by
  have hv := odd_prime_contributor_weight_le hn hq hq2
  have he := reduced_numerator_factorization hn q
  rw [hprime.factorization, Finsupp.single_apply] at he
  split at he
  · assumption
  · omega

/-- The valuation of some prime divisor of a geometric sum exceeds
its valuation in the length. -/
theorem geometric_sum_exists_excess {p k : ℕ} (hp : 1 < p) (hk : 1 < k) :
    ∃ r : ℕ, r.Prime ∧ (∑ i ∈ range k, p^i).factorization r > k.factorization r := by
  let S := ∑ i ∈ range k, p^i
  have hsize : k < S := by
    calc
      k = ∑ _i ∈ range k, (1 : ℕ) := by simp
      _ < S := by
        apply Finset.sum_lt_sum
        · intro i _
          exact one_le_pow₀ hp.le
        · exact ⟨1, mem_range.mpr hk, by simpa using hp⟩
  have hS : S ≠ 0 := by omega
  by_contra! hnone
  have hd : S ∣ k := (Nat.factorization_le_iff_dvd hS (by omega)).mp (by
    intro r
    by_cases hr : r.Prime
    · exact hnone r hr
    · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
      exact Nat.zero_le _)
  exact (not_le_of_gt hsize) (Nat.le_of_dvd (by omega) hd)

private theorem geom_sum_dvd_of_length_dvd (p : ℕ) {d k : ℕ} (h : d ∣ k) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range k, p^i := by
  obtain ⟨m, rfl⟩ := h
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, show
      (∑ i ∈ range d, p^(d*m+i)) = p^(d*m) * ∑ i ∈ range d, p^i by
        simp only [pow_add, Finset.mul_sum]]
    exact ih.add (dvd_mul_left _ _)

/-- Under closed support, every nontrivial divisor of a local length
admits a supported prime of nontrivial order dividing that divisor. -/
theorem closed_has_nontrivial_order_of_length_divisor {N p d : ℕ}
    (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hd : 1 < d) (hlen : d ∣ 2*N.factorization p+1) :
    ∃ r ∈ N.primeFactors, p % r ≠ 1 ∧ orderOf (p : ZMod r) ∣ d := by
  let S := ∑ i ∈ range d, p^i
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨r, hr, hval⟩ := geometric_sum_exists_excess hpp.one_lt hd
  change d.factorization r < S.factorization r at hval
  have hrS : r ∣ S := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hval
    omega
  have hrSig : r ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact (hrS.trans (geom_sum_dvd_of_length_dvd p hlen)).trans (dvd_prod_of_mem _ hp)
  have hrN : r ∣ N := hr.dvd_of_dvd_pow (hclosed r hr hrSig)
  have hr2 : r ≠ 2 := by
    intro h
    exact hodd.not_two_dvd_nat (h ▸ hrN)
  refine ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrN, hn⟩, ?_⟩
  rcases (prime_dvd_geometric_sum_iff hr).mp hrS with ⟨hres, _⟩ | horder
  · rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr,
      odd_prime_valuation_geom_sum hr hr2 hpp.one_lt hres (by omega)] at hval
    exact (lt_irrefl _ hval).elim
  · exact horder

/-- Under closed support, every local sum has an odd supported prime
whose order is nontrivial and divides the local length. -/
theorem closed_has_nontrivial_order {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) :
    ∃ r ∈ N.primeFactors, p % r ≠ 1 ∧ orderOf (p : ZMod r) ∣ (2*N.factorization p+1) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  exact closed_has_nontrivial_order_of_length_divisor hn hodd hclosed hp (by omega) (dvd_refl _)

/-- Each prime dividing a local length must occur as an exact order
modulo some supported prime if no outside prime exists. -/
theorem closed_has_exact_order_for_prime_length_divisor {N p l : ℕ}
    (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hl : l.Prime) (hlen : l ∣ 2*N.factorization p+1) :
    ∃ r ∈ N.primeFactors, orderOf (p : ZMod r) = l := by
  obtain ⟨r, hr, hres, hd⟩ :=
    closed_has_nontrivial_order_of_length_divisor hn hodd hclosed hp hl.one_lt hlen
  refine ⟨r, hr, (hl.eq_one_or_self_of_dvd _ hd).resolve_left ?_⟩
  exact mt orderOf_eq_one_iff.mp
    (mt (cast_eq_one_iff (Nat.prime_of_mem_primeFactors hr)).mp hres)

/-- The number of distinct primes in a local length cannot exceed
the number of other supported primes if all divisor-sum primes are supported. -/
theorem closed_local_length_prime_count_le {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) :
    (2*N.factorization p+1).primeFactors.card ≤ (N.primeFactors.erase p).card := by
  let f := fun r : ℕ => orderOf (p : ZMod r)
  calc
    _ ≤ ((N.primeFactors.erase p).image f).card := by
      apply Finset.card_le_card
      intro l hl
      obtain ⟨hlp, hld, _⟩ := Nat.mem_primeFactors.mp hl
      obtain ⟨r, hr, horder⟩ :=
        closed_has_exact_order_for_prime_length_divisor hn hodd hclosed hp hlp hld
      have hne : r ≠ p := by
        intro heq
        rw [heq, ZMod.natCast_self] at horder
        let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        simp at horder
        exact hlp.ne_zero horder.symm
      exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hne, hr⟩, horder⟩
    _ ≤ _ := Finset.card_image_le

private theorem geom_sum_mul_length (p d k : ℕ) :
    (∑ i ∈ range (d*k), p^i) =
      (∑ i ∈ range d, p^i) * ∑ i ∈ range k, (p^d)^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_add, add_comm]

/-- Every positive prime power dividing a local length must occur as
an exact order modulo some supported prime under closed support. -/
theorem closed_has_exact_order_for_prime_power_length_divisor {N p l j : ℕ}
    (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hl : l.Prime) (hlen : l^(j+1) ∣ 2*N.factorization p+1) :
    ∃ r ∈ N.primeFactors, orderOf (p : ZMod r) = l^(j+1) := by
  let B := p^(l^j)
  have hB : 1 < B := one_lt_pow₀ (Nat.prime_of_mem_primeFactors hp).one_lt
    (pow_ne_zero _ hl.ne_zero)
  obtain ⟨r, hr, hval⟩ := geometric_sum_exists_excess hB hl.one_lt
  let T := ∑ i ∈ range l, B^i
  change l.factorization r < T.factorization r at hval
  have hrT : r ∣ T := by
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hval
    omega
  have hrL : r ∣ ∑ i ∈ range (l^(j+1)), p^i := by
    rw [pow_succ, geom_sum_mul_length]
    exact hrT.trans (dvd_mul_left _ _)
  have hrSig : r ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact (hrL.trans (geom_sum_dvd_of_length_dvd p hlen)).trans (dvd_prod_of_mem _ hp)
  have hrN : r ∣ N := hr.dvd_of_dvd_pow (hclosed r hr hrSig)
  have hr2 : r ≠ 2 := hodd.ne_two_of_dvd_nat hrN
  let _ : Fact r.Prime := ⟨hr⟩
  have horder : orderOf (B : ZMod r) ∣ l := by
    rcases (prime_dvd_geometric_sum_iff hr).mp hrT with ⟨hres, _⟩ | ⟨_, hd⟩
    · rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr,
        odd_prime_valuation_geom_sum hr hr2 hB hres hl.ne_zero] at hval
      exact (lt_irrefl _ hval).elim
    · exact hd
  have hB1 : (B : ZMod r) ≠ 1 := by
    intro heq
    have hres := (cast_eq_one_iff hr).mp heq
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr,
      odd_prime_valuation_geom_sum hr hr2 hB hres hl.ne_zero] at hval
    exact (lt_irrefl _ hval)
  have hpw := orderOf_dvd_iff_pow_eq_one.mp horder
  dsimp [B] at hpw hB1
  push_cast at hpw hB1
  rw [← pow_mul, ← pow_succ] at hpw
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hpw
  obtain ⟨b, hb, heq⟩ := (Nat.dvd_prime_pow hl).mp hd
  have hb' : b = j+1 := by
    by_contra hb'
    have hbj : b ≤ j := by omega
    exact hB1 (orderOf_dvd_iff_pow_eq_one.mp (heq ▸ pow_dvd_pow l hbj))
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrN, hn⟩, hb' ▸ heq⟩

/-- The multiplicity of each prime in a local length is bounded by
the number of other supported primes if the support is closed. -/
theorem closed_local_length_valuation_le {N p l : ℕ}
    (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hl : l.Prime) :
    (2*N.factorization p+1).factorization l ≤ (N.primeFactors.erase p).card := by
  let k := 2*N.factorization p+1
  let f := fun j : ℕ => l^(j+1)
  let g := fun r : ℕ => orderOf (p : ZMod r)
  have hf : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    exact Nat.add_right_cancel (Nat.pow_right_injective hl.one_lt hab)
  calc
    _ = ((range (k.factorization l)).image f).card := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_range]
    _ ≤ ((N.primeFactors.erase p).image g).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := Finset.mem_range.mp hj
      have hk : k ≠ 0 := by dsimp [k]; omega
      have hd := (hl.pow_dvd_iff_le_factorization hk).mpr (by omega : j+1 ≤ k.factorization l)
      obtain ⟨r, hr, ho⟩ :=
        closed_has_exact_order_for_prime_power_length_divisor hn hodd hclosed hp hl hd
      have hne : r ≠ p := by
        intro heq
        rw [heq, ZMod.natCast_self] at ho
        let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        simp at ho
        exact (pow_ne_zero _ hl.ne_zero) ho.symm
      exact Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hne, hr⟩, ho⟩
    _ ≤ _ := Finset.card_image_le

private theorem closed_two_prime_order_eq_length {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q) :
    orderOf (p : ZMod q) = 2*N.factorization p+1 := by
  let k := 2*N.factorization p+1
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hk : 1 < k := by dsimp [k]; omega
  have horder {l j : ℕ} (hl : l.Prime) (hd : l^(j+1) ∣ k) :
      orderOf (p : ZMod q) = l^(j+1) := by
    obtain ⟨r, hr, ho⟩ :=
      closed_has_exact_order_for_prime_power_length_divisor hn hodd hclosed hp hl hd
    rcases hs r hr with hh | hh
    · rw [hh, ZMod.natCast_self] at ho
      let _ : Fact p.Prime := ⟨hpp⟩
      simp at ho
      exact ((pow_ne_zero _ hl.ne_zero) ho.symm).elim
    · rw [hh] at ho
      exact ho
  let l := k.minFac
  have hl : l.Prime := Nat.minFac_prime hk.ne'
  have hld : l ∣ k := Nat.minFac_dvd _
  have hlo : orderOf (p : ZMod q) = l := by
    simpa using horder (j := 0) hl (by simpa using hld)
  have hfac : k.factorization = Finsupp.single l (k.factorization l) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i h
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have ho : orderOf (p : ZMod q) = r := by
          simpa using horder (j := 0) hr (by simpa using hd)
        exact h (hlo.symm.trans ho)
      · exact Nat.factorization_eq_zero_of_not_prime k hr
  have hpow : k = l^(k.factorization l) :=
    Nat.eq_pow_of_factorization_eq_single hk.ne_zero hfac
  have hpos := hl.factorization_pos_of_dvd hk.ne_zero hld
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hfinal := horder (j := j) hl (by rw [hpow, hj])
  exact hfinal.trans (hpow.trans (congrArg (fun a => l^a) hj)).symm

private theorem closed_two_prime_excess {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q) :
    2*N.factorization q < (sigma 1 (N^2)).factorization q := by
  let k := 2*N.factorization p+1
  let S := ∑ i ∈ range k, p^i
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact p.Prime := ⟨hpp⟩
  let _ : Fact q.Prime := ⟨hqp⟩
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hk : 1 < k := by dsimp [k]; omega
  have hsize : 1 < S := by
    have hsub : range 2 ⊆ range k := by
      intro i hi
      have := mem_range.mp hi
      exact mem_range.mpr (by omega)
    have hh : ∑ i ∈ range 2, p^i ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [geom_sum_two] at hh
    have := hpp.one_lt
    omega
  have hSsig : S ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact dvd_prod_of_mem _ hp
  have hcast : (S : ZMod p) = 1 := by
    change ((∑ i ∈ range k, p^i : ℕ) : ZMod p) = 1
    push_cast
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne_zero
    rw [hm, Finset.sum_range_succ']
    simp
  have hf : S.factorization = Finsupp.single q (S.factorization q) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i h
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hmem := Nat.mem_primeFactors.mpr
          ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr (hd.trans hSsig)), hn⟩
        rcases hs r hmem with heq | heq
        · rw [heq] at hd
          have hz := (ZMod.natCast_eq_zero_iff S p).mpr hd
          rw [hcast] at hz
          exact one_ne_zero hz
        · exact h heq.symm
      · exact Nat.factorization_eq_zero_of_not_prime S hr
  have hpow : S = q^(S.factorization q) :=
    Nat.eq_pow_of_factorization_eq_single hsize.ne_zero hf
  have hSpos : 0 < S.factorization q := by
    by_contra! hz
    have hh : S.factorization q = 0 := by omega
    rw [hh, pow_zero] at hpow
    omega
  rw [hpow, Nat.cast_pow] at hcast
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hcast
  have hord := closed_two_prime_order_eq_length hn hodd hclosed hq
    (fun r hr => (hs r hr).symm)
  rw [hord] at hdiv
  have hle := Nat.le_of_dvd hSpos hdiv
  have hsig := (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne'
  have hmon := (Nat.factorization_le_iff_dvd hsize.ne_zero hsig).mpr hSsig q
  omega

/-- An odd input supported on two primes has an outside prime
whenever the reduced numerator is prime. -/
theorem outside_prime_of_two_prime_support {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hne : p ≠ q) (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  have hqv := closed_two_prime_excess hn hodd hclosed hp hq hs
  have hpv := closed_two_prime_excess hn hodd hclosed hq hp (fun r hr => (hs r hr).symm)
  have htarget {r : ℕ} (hv : 2*N.factorization r < (sigma 1 (N^2)).factorization r) :
      sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) = r := by
    have he := reduced_numerator_factorization hn r
    rw [hprime.factorization, Finsupp.single_apply] at he
    split at he
    · assumption
    · omega
  exact hne ((htarget hpv).symm.trans (htarget hqv))

/-- Every nontrivial divisor of a local length occurs as an exact
order modulo a supported prime when the support is closed. -/
theorem closed_has_exact_order_for_length_divisor {N p d : ℕ}
    (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (hd : 1 < d) (hlen : d ∣ 2*N.factorization p+1) :
    ∃ r ∈ N.primeFactors, orderOf (p : ZMod r) = d := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp2 := hpp.two_le
  have hp3 : 3 ≤ p := by
    obtain ⟨j, hj⟩ := hpodd
    omega
  have hk : Odd (2*N.factorization p+1) := ⟨N.factorization p, by omega⟩
  obtain ⟨r, hr, ho⟩ := PrimitiveDivisors.exists_prime_of_exact_odd_order
    hp3 hd (hk.of_dvd_nat hlen)
  have hdvd := PrimitiveDivisors.prime_dvd_geometric_sum_of_exact_order hd hr ho hlen
  have hrSig : r ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact hdvd.trans (dvd_prod_of_mem _ hp)
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr hrSig), hn⟩, ho⟩

/-- Under closed support a local length has at most as many divisors
as the input has supported primes. -/
theorem closed_local_length_divisor_count_le {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) :
    (2*N.factorization p+1).divisors.card ≤ N.primeFactors.card := by
  let k := 2*N.factorization p+1
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have hk : Odd k := ⟨N.factorization p, rfl⟩
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp3 : 3 ≤ p := by
    obtain ⟨j, hj⟩ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    omega
  have hle := PrimitiveDivisors.card_divisors_erase_one_le_of_prime_support
    N.primeFactors hp3 hk (fun r hr hd => by
      have hrSig : r ∣ sigma 1 (N^2) := by
        rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
          Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
        exact hd.trans (dvd_prod_of_mem _ hp)
      exact Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr hrSig), hn⟩)
  have h1 : 1 ∈ k.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hk0⟩
  change k.divisors.card ≤ N.primeFactors.card
  calc
    _ = (k.divisors.erase 1).card + 1 := (Finset.card_erase_add_one h1).symm
    _ ≤ (N.primeFactors.erase p).card + 1 := Nat.add_le_add_right hle 1
    _ = _ := Finset.card_erase_add_one hp

/-- One sufficiently large local length at the largest supported
prime forces a prime divisor outside the input. -/
theorem outside_prime_of_large_length_at_max_prime {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hp : p ∈ N.primeFactors) (hmax : ∀ r ∈ N.primeFactors, r ≤ p)
    (hsize : p ≤ 2*(2*N.factorization p+1)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  let k := 2*N.factorization p+1
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hk : 1 < k := by dsimp [k]; omega
  obtain ⟨r, hr, ho⟩ :=
    closed_has_exact_order_for_length_divisor hn hodd hclosed hp hk (dvd_refl k)
  have hrp := Nat.prime_of_mem_primeFactors hr
  let _ : Fact r.Prime := ⟨hrp⟩
  have hx0 : (p : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, orderOf_zero] at ho
    omega
  have hkr := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hkr
  have hko : Odd k := ⟨N.factorization p, rfl⟩
  have hro := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  have h2 : 2 ∣ r-1 := by
    obtain ⟨b, hb⟩ := hro
    exact ⟨b, by omega⟩
  have hprod := (Nat.coprime_two_right.mpr hko).symm.mul_dvd_of_dvd_of_dvd h2 hkr
  have hr1 := hrp.one_lt
  have hle := Nat.le_of_dvd (by omega : 0 < r-1) hprod
  have hmax' := hmax r hr
  change p ≤ 2*k at hsize
  omega

/-- An edge records a nontrivial order of a supported base modulo
another supported prime that divides the local length. -/
def LocalOrderEdge (N : ℕ) (p q : ↥N.primeFactors) : Prop :=
  p.val % q.val ≠ 1 ∧ orderOf (p.val : ZMod q.val) ∣ (2*N.factorization p.val+1)

/-- If every prime of the divisor sum belongs to the input support,
the local-order graph on that support contains a directed cycle. -/
theorem closed_has_local_order_cycle {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2) :
    ∃ p : ↥N.primeFactors, Relation.TransGen (LocalOrderEdge N) p p := by
  classical
  by_contra! hnocycle
  let R (q p : ↥N.primeFactors) := Relation.TransGen (LocalOrderEdge N) p q
  let _ : IsTrans (↥N.primeFactors) R := ⟨fun _ _ _ h₁ h₂ =>
    Relation.TransGen.trans h₂ h₁⟩
  let _ : Std.Irrefl R := ⟨hnocycle⟩
  have hw := Finite.wellFounded_of_trans_of_irrefl R
  have hfalse (p : ↥N.primeFactors) : False := by
    induction p using hw.induction with
    | h p ih =>
      obtain ⟨r, hr, hres, hd⟩ :=
        closed_has_nontrivial_order (by omega) hodd hclosed p.property
      exact ih ⟨r, hr⟩ (Relation.TransGen.single ⟨hres, hd⟩)
  have hsupport : N.primeFactors.Nonempty := by
    by_contra! he
    have := Nat.primeFactors_eq_empty.mp he
    omega
  obtain ⟨p, hp⟩ := hsupport
  exact hfalse ⟨p, hp⟩

/-- Acyclicity of the local-order graph forces an outside prime. -/
theorem outside_prime_of_acyclic_local_orders {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hacyclic : ∀ p : ↥N.primeFactors, ¬ Relation.TransGen (LocalOrderEdge N) p p) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  obtain ⟨p, hp⟩ := closed_has_local_order_cycle hN hodd hclosed
  exact hacyclic p hp

/-- A rank increasing on every local-order edge certifies an outside prime. -/
theorem outside_prime_of_local_order_rank {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (rank : ↥N.primeFactors → ℕ)
    (hstep : ∀ p q, LocalOrderEdge N p q → rank p < rank q) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  apply outside_prime_of_acyclic_local_orders hN hodd
  have hpath {p q : ↥N.primeFactors} (h : Relation.TransGen (LocalOrderEdge N) p q) :
      rank p < rank q := by
    induction h with
    | single h => exact hstep _ _ h
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  exact fun _ h => (lt_irrefl _) (hpath h)

/-- If every nontrivial divisor of a local length is at least half
of its base, then the prime itself ranks all local-order edges. -/
theorem outside_prime_of_large_local_divisors {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hlarge : ∀ p ∈ N.primeFactors, ∀ d : ℕ, 1 < d →
      d ∣ 2*N.factorization p+1 → p ≤ 2*d) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  apply outside_prime_of_local_order_rank hN hodd Subtype.val
  intro p q hedge
  obtain ⟨hres, hd⟩ := hedge
  let d := orderOf (p.val : ZMod q.val)
  change d ∣ 2*N.factorization p.val+1 at hd
  have hqp := Nat.prime_of_mem_primeFactors q.property
  let _ : Fact q.val.Prime := ⟨hqp⟩
  have hx0 : (p.val : ZMod q.val) ≠ 0 := by
    intro hz
    have hh := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hz, zero_pow (by omega : 2*N.factorization p.val+1 ≠ 0)] at hh
    exact zero_ne_one hh
  have hlen : Odd (2*N.factorization p.val+1) := ⟨N.factorization p.val, by omega⟩
  have hdodd : Odd d := hlen.of_dvd_nat hd
  have hd1 : d ≠ 1 := mt orderOf_eq_one_iff.mp
    (mt (cast_eq_one_iff hqp).mp hres)
  have hdlarge : 1 < d := by
    obtain ⟨a, ha⟩ := hdodd
    omega
  have hqodd := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors q.property)
  have h2 : 2 ∣ q.val-1 := by
    obtain ⟨b, hb⟩ := hqodd
    exact ⟨b, by omega⟩
  have hdq : d ∣ q.val-1 := ZMod.orderOf_dvd_card_sub_one hx0
  have hprod := (Nat.coprime_two_right.mpr hdodd).symm.mul_dvd_of_dvd_of_dvd h2 hdq
  have hq1 := hqp.one_lt
  have hle := Nat.le_of_dvd (by omega : 0 < q.val-1) hprod
  have hp := hlarge p.val p.property d hdlarge hd
  change p.val < q.val
  omega

/-- Prime local lengths at least half their bases force an outside prime. -/
theorem outside_prime_of_large_prime_local_lengths {N : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hlen : ∀ p ∈ N.primeFactors,
      (2*N.factorization p+1).Prime ∧ p ≤ 2*(2*N.factorization p+1)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  apply outside_prime_of_large_local_divisors hN hodd
  intro p hp d hd1 hd
  obtain ⟨hprime, hsize⟩ := hlen p hp
  rcases hprime.eq_one_or_self_of_dvd d hd with h | h
  · omega
  · rwa [h]

/-- A single supported base with no nontrivial order among the
supported primes forces a prime divisor outside the input. -/
theorem outside_prime_of_no_nontrivial_order {N p : ℕ} (hn : N ≠ 0) (hodd : Odd N)
    (hp : p ∈ N.primeFactors)
    (horder : ∀ r ∈ N.primeFactors, p % r = 1 ∨
      ¬ orderOf (p : ZMod r) ∣ (2*N.factorization p+1)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  obtain ⟨r, hr, hres, hd⟩ := closed_has_nontrivial_order hn hodd hclosed hp
  exact (horder r hr).elim hres (fun h => h hd)

/-- It suffices that one local length be coprime to r−1 for
every other supported prime r. -/
theorem outside_prime_of_length_coprime_to_other_prime_sub_one {N p : ℕ}
    (hn : N ≠ 0) (hodd : Odd N) (hp : p ∈ N.primeFactors)
    (hcop : ∀ r ∈ N.primeFactors, r ≠ p → Nat.Coprime (2*N.factorization p+1) (r-1)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  apply outside_prime_of_no_nontrivial_order hn hodd hp
  intro r hr
  by_cases hres : p % r = 1
  · exact Or.inl hres
  · right
    intro hd
    let _ : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
    have hpow := orderOf_dvd_iff_pow_eq_one.mp hd
    have hx0 : (p : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega : 2*N.factorization p+1 ≠ 0)] at hpow
      exact zero_ne_one hpow
    have hne : r ≠ p := by
      intro heq
      subst r
      exact hx0 (ZMod.natCast_self p)
    have ho := Nat.eq_one_of_dvd_coprimes (hcop r hr hne) hd
      (ZMod.orderOf_dvd_card_sub_one hx0)
    exact hres ((cast_eq_one_iff (Nat.prime_of_mem_primeFactors hr)).mp
      (orderOf_eq_one_iff.mp ho))

/-- If every other supported prime is one more than a power of two,
one supported base suffices to force an outside prime. -/
theorem outside_prime_of_other_primes_sub_one_pow_two {N p : ℕ}
    (hn : N ≠ 0) (hodd : Odd N) (hp : p ∈ N.primeFactors)
    (hs : ∀ r ∈ N.primeFactors, r ≠ p → ∃ a : ℕ, r-1 = 2^a) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  apply outside_prime_of_length_coprime_to_other_prime_sub_one hn hodd hp
  intro r hr hne
  obtain ⟨a, ha⟩ := hs r hr hne
  have hk : Odd (2*N.factorization p+1) := ⟨N.factorization p, by omega⟩
  rw [ha]
  exact (Nat.coprime_two_right.mpr hk).pow_right a

/-- A prime-power local length forces an outside prime if the prime underlying the length
is absent from the input support and divides the local length
of every supported prime congruent to one modulo it. -/
theorem outside_prime_of_prime_power_local_length {N p l a : ℕ}
    (hn : N ≠ 0) (hodd : Odd N) (hp : p ∈ N.primeFactors)
    (hl : l.Prime) (hlN : ¬ l ∣ N) (hlen : 2*N.factorization p+1 = l^a)
    (hother : ∀ r ∈ N.primeFactors, r % l = 1 → l ∣ 2*N.factorization r+1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  obtain ⟨r, hr, hres, hd⟩ := closed_has_nontrivial_order hn hodd hclosed hp
  have hrp := Nat.prime_of_mem_primeFactors hr
  let _ : Fact r.Prime := ⟨hrp⟩
  let d := orderOf (p : ZMod r)
  change d ∣ 2*N.factorization p+1 at hd
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hd
  have hx0 : (p : ZMod r) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : 2*N.factorization p+1 ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hd1 : d ≠ 1 := mt orderOf_eq_one_iff.mp
    (mt (cast_eq_one_iff hrp).mp hres)
  rw [hlen] at hd
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hl).mp hd
  have hb0 : b ≠ 0 := by
    intro h
    exact hd1 (by simp [hb, h])
  have hld : l ∣ d := by
    rw [hb]
    exact dvd_pow_self l hb0
  have hlr := hld.trans (ZMod.orderOf_dvd_card_sub_one hx0)
  have hl1 := hl.one_lt
  have hr1 := hrp.one_lt
  obtain ⟨t, ht⟩ := hlr
  have hrr : r % l = 1 := by
    have heq : r = 1 + l*t := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl1]
  have hlocal := (prime_dvd_geometric_sum_iff hl).mpr (Or.inl ⟨hrr, hother r hr hrr⟩)
  have hls : l ∣ sigma 1 (N^2) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact hlocal.trans (dvd_prod_of_mem _ hr)
  exact hlN (hl.dvd_of_dvd_pow (hclosed l hl hls))

private theorem legendre_one_of_order_dvd_odd {p q e : ℕ} (hq : q.Prime)
    (hd : orderOf (p : ZMod q) ∣ 2*e+1) :
    let _ : Fact q.Prime := ⟨hq⟩
    legendreSym q p = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x^(2*e+1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega : 2*e+1 ≠ 0)] at hx
    exact zero_ne_one hx
  apply (legendreSym.eq_one_iff' q hx0).mpr
  refine ⟨x^(e+1), ?_⟩
  rw [← pow_add, show e+1+(e+1) = (2*e+1)+1 by omega, pow_succ, hx, one_mul]

private theorem legendre_one_of_dvd_odd_geom_sum {p q e : ℕ} (hq : q.Prime)
    (hd : q ∣ (∑ i ∈ range (2*e+1), p^i)) :
    let _ : Fact q.Prime := ⟨hq⟩
    legendreSym q p = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  rcases (prime_dvd_geometric_sum_iff hq).mp hd with ⟨he, _⟩ | ⟨_, ho⟩
  · have hx := (cast_eq_one_iff hq).mpr he
    exact (legendreSym.eq_one_iff' q (hx.symm ▸ one_ne_zero)).mpr (by rw [hx]; exact ⟨1, by simp⟩)
  · exact legendre_one_of_order_dvd_odd hq ho

/-- For at most three supported primes all congruent to three modulo
four, closed support would make the reduced numerator a square. -/
theorem outside_prime_of_at_most_three_primes_three_mod_four {N : ℕ}
    (hn : N ≠ 0) (hodd : Odd N) (hcard : N.primeFactors.card ≤ 3)
    (hfour : ∀ p ∈ N.primeFactors, p % 4 = 3)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  let A := N.primeFactors
  let S := fun p : ℕ => ∑ i ∈ range (2*N.factorization p+1), p^i
  have hsig : sigma 1 (N^2) = ∏ p ∈ A, S p := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    rfl
  have hsupport {p r : ℕ} (hp : p ∈ A) (hrp : r.Prime) (hd : r ∣ S p) : r ∈ A := by
    have hh := hd.trans (dvd_prod_of_mem S hp)
    rw [← hsig] at hh
    exact Nat.mem_primeFactors.mpr ⟨hrp, hrp.dvd_of_dvd_pow (hclosed r hrp hh), hn⟩
  have hnoself {p : ℕ} (hp : p ∈ A) : ¬ p ∣ S p := by
    intro hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    let _ : Fact p.Prime := ⟨hpp⟩
    have h := legendre_one_of_dvd_odd_geom_sum hpp hd
    have hz := (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by simp)
    omega
  have hanti {p q : ℕ} (hp : p ∈ A) (hq : q ∈ A) (hd : q ∣ S p) : ¬ p ∣ S q := by
    intro hrev
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    let _ : Fact p.Prime := ⟨hpp⟩
    let _ : Fact q.Prime := ⟨hqp⟩
    have h1 := legendre_one_of_dvd_odd_geom_sum hqp hd
    have h2 := legendre_one_of_dvd_odd_geom_sum hpp hrev
    have hqr := legendreSym.quadratic_reciprocity_three_mod_four (hfour p hp) (hfour q hq)
    rw [h1, h2] at hqr
    norm_num at hqr
  have hout {p : ℕ} (hp : p ∈ A) : ∃ q ∈ A, q ∣ S p := by
    obtain ⟨r, hr, hres, hd⟩ := closed_has_nontrivial_order hn hodd hclosed hp
    exact ⟨r, hr, (prime_dvd_geometric_sum_iff (Nat.prime_of_mem_primeFactors hr)).mpr
      (Or.inr ⟨hres, hd⟩)⟩
  have hsquares : ∀ p ∈ A, IsSquare (S p) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := hout hp
    obtain ⟨r, hr, hqr⟩ := hout hq
    have hpqne : p ≠ q := by intro h; exact hnoself hp (h ▸ hpq)
    have hprne : p ≠ r := by intro h; exact hanti hp hq hpq (h ▸ hqr)
    have hqrne : q ≠ r := by intro h; exact hnoself hq (h ▸ hqr)
    have hthree : ∀ t ∈ A, t = p ∨ t = q ∨ t = r := by
      intro t ht
      by_contra! h
      have hh := Finset.three_lt_card.mpr
        ⟨p, hp, q, hq, r, hr, t, ht, hpqne, hprne, h.1.symm, hqrne, h.2.1.symm, h.2.2.symm⟩
      exact (not_lt_of_ge hcard) hh
    obtain ⟨t, ht, hrt⟩ := hout hr
    have hrp : p ∣ S r := by
      rcases hthree t ht with h | h | h
      · simpa only [h] using hrt
      · exact (hanti hq hr hqr (h ▸ hrt)).elim
      · exact (hnoself hr (h ▸ hrt)).elim
    have hS : S p ≠ 0 := by
      intro hz
      have hd := dvd_prod_of_mem S hp
      rw [← hsig, hz] at hd
      exact (sigma_pos 1 _ (pow_ne_zero 2 hn)).ne' (Nat.zero_dvd.mp hd)
    have hf : (S p).factorization = Finsupp.single q ((S p).factorization q) := by
      ext u
      rw [Finsupp.single_apply]
      split
      · rename_i h
        rw [h]
      · rename_i h
        by_cases hup : u.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          rcases hthree u (hsupport hp hup hd) with heq | heq | heq
          · exact hnoself hp (heq ▸ hd)
          · exact h heq.symm
          · exact hanti hr hp hrp (heq ▸ hd)
        · exact Nat.factorization_eq_zero_of_not_prime _ hup
    have heq : S p = q^((S p).factorization q) := Nat.eq_pow_of_factorization_eq_single hS hf
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    let _ : Fact p.Prime := ⟨hpp⟩
    let _ : Fact q.Prime := ⟨hqp⟩
    have hcast : ((S p : ℕ) : ZMod p) = 1 := by
      change ((∑ i ∈ range (2*N.factorization p+1), p^i : ℕ) : ZMod p) = 1
      push_cast
      rw [Finset.sum_range_succ']
      simp
    rw [heq, Nat.cast_pow] at hcast
    have hev : Even ((S p).factorization q) := by
      by_contra h
      obtain ⟨e, he⟩ := Nat.not_even_iff_odd.mp h
      rw [show (S p).factorization q = 2*e+1 by omega] at hcast
      have hrev := legendre_one_of_order_dvd_odd hpp (orderOf_dvd_iff_pow_eq_one.mpr hcast)
      have hforward := legendre_one_of_dvd_odd_geom_sum hqp hpq
      have hqr' := legendreSym.quadratic_reciprocity_three_mod_four (hfour p hp) (hfour q hq)
      rw [hforward, hrev] at hqr'
      norm_num at hqr'
    obtain ⟨e, he⟩ := hev
    exact ⟨q^e, by rw [heq, he, pow_add]⟩
  have hsq : IsSquare (sigma 1 (N^2)) := hsig ▸ Finset.isSquare_prod S hsquares
  obtain ⟨b, hb⟩ := hsq
  let P := sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)
  have he := reduced_numerator_factorization hn P
  change P.Prime at hprime
  change P.factorization P = (sigma 1 (N^2)).factorization P - 2*N.factorization P at he
  rw [hprime.factorization, Finsupp.single_eq_same, hb, ← pow_two, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at he
  omega

/-- Two supported primes both congruent to three modulo four cannot
contain all prime factors of the divisor sum. -/
theorem outside_prime_of_two_primes_three_mod_four {N p q : ℕ} (hn : N ≠ 0)
    (hodd : Odd N) (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = q) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hqp := Nat.prime_of_mem_primeFactors hq
  let _ : Fact p.Prime := ⟨hpp⟩
  let _ : Fact q.Prime := ⟨hqp⟩
  have hedge {a b : ℕ} (ha : a ∈ N.primeFactors)
      (hs' : ∀ r ∈ N.primeFactors, r = a ∨ r = b) :
      orderOf (a : ZMod b) ∣ 2*N.factorization a+1 := by
    obtain ⟨r, hr, _, hd⟩ := closed_has_nontrivial_order hn hodd hclosed ha
    rcases hs' r hr with heq | heq
    · rw [heq] at hd
      let _ : Fact a.Prime := ⟨Nat.prime_of_mem_primeFactors ha⟩
      have hh := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [ZMod.natCast_self, zero_pow (by omega : 2*N.factorization a+1 ≠ 0)] at hh
      exact (zero_ne_one hh).elim
    · rw [heq] at hd
      exact hd
  have hpq := legendre_one_of_order_dvd_odd hqp (hedge hp hs)
  have hqp' := legendre_one_of_order_dvd_odd hpp (hedge hq (fun r hr => (hs r hr).symm))
  have hqr := legendreSym.quadratic_reciprocity_three_mod_four hp4 hq4
  rw [hpq, hqp'] at hqr
  norm_num at hqr

/-- A local sum of odd length greater than one at prime p has some
prime divisor different from both p and 3. -/
theorem local_odd_sum_prime_other_than_base_and_three {p e : ℕ}
    (hp : p.Prime) (he : 0 < e) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (∑ i ∈ range (2*e+1), p^i) ∧ r ≠ p ∧ r ≠ 3 := by
  let k := 2*e+1
  let S := ∑ i ∈ range k, p^i
  have hk : 1 < k := by dsimp [k]; omega
  have hsize : k < S := by
    calc
      k = ∑ _i ∈ range k, (1 : ℕ) := by simp
      _ < S := by
        apply Finset.sum_lt_sum
        · intro i _
          exact one_le_pow₀ hp.one_lt.le
        · exact ⟨1, mem_range.mpr hk, by simpa using hp.one_lt⟩
  have hS : S ≠ 0 := by omega
  have hpS : ¬ p ∣ S := by
    intro hd
    let _ : Fact p.Prime := ⟨hp⟩
    rcases (prime_dvd_geometric_sum_iff hp).mp hd with ⟨h, _⟩ | ⟨_, h⟩
    · simp at h
    · have hpow := orderOf_dvd_iff_pow_eq_one.mp h
      rw [ZMod.natCast_self, zero_pow (by omega : k ≠ 0)] at hpow
      exact zero_ne_one hpow
  by_contra! hnone
  have hf : S.factorization = Finsupp.single 3 (S.factorization 3) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · subst r
      rfl
    · rename_i hr
      by_cases hpr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact hr (hnone r hpr hd (fun h => hpS (h ▸ hd))).symm
      · exact Nat.factorization_eq_zero_of_not_prime S hpr
  have heq : S = 3^(S.factorization 3) := Nat.eq_pow_of_factorization_eq_single hS hf
  have hval : padicValNat 3 S ≤ padicValNat 3 k := by
    by_cases hres : p % 3 = 1
    · exact (odd_prime_valuation_geom_sum Nat.prime_three (by decide)
        hp.one_lt hres (by omega)).le
    · rw [show padicValNat 3 S = 0 from three_valuation_geom_sum_zero hres]
      exact Nat.zero_le _
  have hd : S ∣ k := by
    rw [heq, Nat.factorization_def _ Nat.prime_three]
    exact (pow_dvd_pow _ hval).trans pow_padicValNat_dvd
  exact (not_le_of_gt hsize) (Nat.le_of_dvd (by omega) hd)

/-- Any input whose prime support lies in {3,p}, with p supported,
has an outside prime in the divisor sum. -/
theorem outside_prime_of_support_three_and_prime {N p : ℕ} (hn : N ≠ 0)
    (hp : p ∈ N.primeFactors) (hs : ∀ r ∈ N.primeFactors, r = p ∨ r = 3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨r, hr, hd, hrp, hr3⟩ := local_odd_sum_prime_other_than_base_and_three hpp he
  refine ⟨r, hr, ?_, ?_⟩
  · rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
    exact hd.trans (dvd_prod_of_mem _ hp)
  · intro h
    have hm := Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow h, hn⟩
    exact (hs r hm).elim hrp hr3

/-- A prime reduced numerator bounds the sum of all 3-adic local
weights from supported primes congruent to one modulo three. -/
theorem three_contributor_weight_le {N : ℕ} (hn : N ≠ 0)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    (∑ p ∈ N.primeFactors.filter (fun p => p % 3 = 1),
      padicValNat 3 (2*N.factorization p+1)) ≤ 2*N.factorization 3+1 := by
  rw [← three_valuation_sigma_sq hn]
  by_contra! hcount
  have hpos := sigma_pos 1 _ (pow_ne_zero 2 hn)
  exact reduced_numerator_not_prime hn
    ((Nat.prime_three.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)) hprime

/-- Each supported prime congruent to one modulo three whose exponent
is also one modulo three contributes to the valuation of the divisor sum. -/
theorem three_contributor_count_le {N : ℕ} (hn : N ≠ 0)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    (N.primeFactors.filter (fun p => p % 3 = 1 ∧ N.factorization p % 3 = 1)).card
      ≤ 2*N.factorization 3+1 := by
  let T := N.primeFactors.filter (fun p => p % 3 = 1 ∧ N.factorization p % 3 = 1)
  change T.card ≤ 2*N.factorization 3+1
  by_contra! hcount
  have hres : ∀ p ∈ T, p % 3 = 1 := fun _ hp => (mem_filter.mp hp).2.1
  have hexp : ∀ p ∈ T, N.factorization p % 3 = 1 := fun _ hp => (mem_filter.mp hp).2.2
  have hT : T ⊆ N.primeFactors := fun _ hp => (mem_filter.mp hp).1
  have hpow := local_three_power_dvd T hres (local_subset_product_dvd hn T hT hexp)
  exact reduced_numerator_not_prime hn ((pow_dvd_pow _ (show
    2*N.factorization 3+2 ≤ T.card by omega)).trans hpow) hprime

/-- Without 3 in the input support, a supported prime of exponent one
modulo three can only send prime divisors of its local trinomial to
supported primes of residue one and exponent different from one. -/
theorem closed_three_free_local_divisor {N p q : ℕ} (hn : N ≠ 0) (h3 : ¬ 3 ∣ N)
    (hclosed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hp : p ∈ N.primeFactors) (he : N.factorization p % 3 = 1)
    (hq : q.Prime) (hd : q ∣ p^2+p+1) :
    q ∈ N.primeFactors ∧ q % 3 = 1 ∧ N.factorization q % 3 ≠ 1 := by
  have hmem {r : ℕ} (hr : r.Prime) (hd : r ∣ sigma 1 (N^2)) : r ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow (hclosed r hr hd), hn⟩
  have hnot : 3 ∉ N.primeFactors := fun h => h3 (Nat.dvd_of_mem_primeFactors h)
  have hqmem := hmem hq (hd.trans (local_sum_dvd_sigma hn hp he))
  have hqres := (prime_dvd_localSum hq hd).resolve_left (by
    intro heq
    exact hnot (heq ▸ hqmem))
  refine ⟨hqmem, hqres, ?_⟩
  intro hqe
  exact hnot (hmem Nat.prime_three
    ((three_dvd_localSum hqres).trans (local_sum_dvd_sigma hn hqmem hqe)))

/-- If 3 is absent, any supported exponent of residue one forces an outside
prime unless some supported prime of residue one has a different exponent residue. -/
theorem three_free_outside_prime {N p : ℕ} (hn : N ≠ 0) (h3 : ¬ 3 ∣ N)
    (hp : p ∈ N.primeFactors) (he : N.factorization p % 3 = 1)
    (hexp : ∀ q ∈ N.primeFactors, q % 3 = 1 → N.factorization q % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ sigma 1 (N^2) ∧ ¬ q ∣ N^2 := by
  by_contra! hclosed
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hsum : 1 < localSum p := by dsimp [localSum]; nlinarith [hpprime.two_le]
  let q := (localSum p).minFac
  have hqp : q.Prime := Nat.minFac_prime hsum.ne'
  obtain ⟨hq, hres, hne⟩ :=
    closed_three_free_local_divisor hn h3 hclosed hp he hqp (Nat.minFac_dvd _)
  exact hne (hexp q hq hres)

/-- For exponent one at 3, only supported primes on the indicated chain
need to have exponent one modulo three. -/
theorem outside_prime_of_three_exponent_one {N : ℕ} (hNf : N.factorization 3 = 1)
    (hexp : ∀ p ∈ ({13, 61, 97, 3169} : Finset ℕ), p ∈ N.primeFactors →
      N.factorization p%3 = 1)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N^2) ∧ ¬ p ∣ N^2 := by
  by_contra! hno
  have hn : N ≠ 0 := by
    intro hz
    simp [hz] at hNf
  have h3 : 3 ∈ N.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hNf]
    decide
  have hclose {p q : ℕ} (hp : p ∈ N.primeFactors) (he : N.factorization p%3 = 1)
      (hq : q.Prime) (hd : q ∣ localSum p) : q ∈ N.primeFactors := by
    have hdm := hd.trans (local_sum_dvd_sigma hn hp he)
    exact Nat.mem_primeFactors.mpr ⟨hq, hq.dvd_of_dvd_pow (hno q hq hdm), hn⟩
  have h13 : 13 ∈ N.primeFactors := hclose h3 (by rw [hNf]) (by decide) (by decide)
  have h61 : 61 ∈ N.primeFactors := hclose h13 (hexp 13 (by decide) h13) (by norm_num) (by decide)
  have h97 : 97 ∈ N.primeFactors := hclose h61 (hexp 61 (by decide) h61) (by norm_num) (by decide)
  have h3169 : 3169 ∈ N.primeFactors :=
    hclose h97 (hexp 97 (by decide) h97) (by norm_num) (by decide)
  let T : Finset ℕ := {13, 61, 97, 3169}
  have hT : T ⊆ N.primeFactors := by
    intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hres : ∀ p ∈ T, p % 3 = 1 := by decide
  have hcard : T.card = 4 := by decide
  apply reduced_numerator_not_prime hn _ hprime
  rw [hNf, ← show T.card = 2*1+2 by exact hcard]
  exact local_three_power_dvd T hres (local_subset_product_dvd hn T hT (fun p hp => hexp p hp (hT hp)))

/-- If all prime exponents are one modulo three and the exponent at 3
is at most seven, a prime reduced numerator forces
a prime outside the input support. -/
theorem outside_prime_of_three_exponent_le_seven {N : ℕ} (hN : 1 < N)
    (hNf : N.factorization 3 ≤ 7) (hexp : ∀ p ∈ N.primeFactors, N.factorization p%3 = 1)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N^2) ∧ ¬ p ∣ N^2 := by
  classical
  by_contra! hno
  have hn : N ≠ 0 := by omega
  let S := N.primeFactors
  have hprod : (∏ p ∈ S, localSum p) ∣ sigma 1 (N^2) := local_product_dvd hn hexp
  have hclose {p q : ℕ} (hp : p ∈ S) (hq : q.Prime) (hd : q ∣ localSum p) : q ∈ S := by
    have hdm : q ∣ sigma 1 (N^2) := (hd.trans (dvd_prod_of_mem localSum hp)).trans hprod
    exact Nat.mem_primeFactors.mpr ⟨hq, hq.dvd_of_dvd_pow (hno q hq hdm), hn⟩
  have hS : S.Nonempty := by
    by_contra! hz
    have hh := Nat.primeFactors_eq_empty.mp hz
    omega
  obtain ⟨r, hr⟩ := hS
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hsum : 1 < localSum r := by dsimp [localSum]; nlinarith [hrp.two_le]
  let q := (localSum r).minFac
  have hqp : q.Prime := Nat.minFac_prime hsum.ne'
  have hqd : q ∣ localSum r := Nat.minFac_dvd _
  have h3 : 3 ∈ S := by
    rcases prime_dvd_localSum hqp hqd with hq3 | hq1
    · exact hq3 ▸ hclose hr hqp hqd
    · exact hclose (hclose hr hqp hqd) Nat.prime_three (three_dvd_localSum hq1)
  have h13 : 13 ∈ S := hclose h3 (by decide) (by decide)
  have h61 : 61 ∈ S := hclose h13 (by norm_num) (by decide)
  have h97 : 97 ∈ S := hclose h61 (by norm_num) (by decide)
  have h3169 : 3169 ∈ S := hclose h97 (by norm_num) (by decide)
  have hpow : 3^(2*N.factorization 3+2) ∣ sigma 1 (N^2) := by
    by_cases hsmall : N.factorization 3 ≤ 1
    · let T : Finset ℕ := {13, 61, 97, 3169}
      have hT : T ⊆ S := by
        intro p hp
        simp only [T, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      have hres : ∀ p ∈ T, p % 3 = 1 := by decide
      have hcard : T.card = 4 := by decide
      exact (pow_dvd_pow _ (show 2*N.factorization 3+2 ≤ T.card by omega)).trans
        (support_three_power_dvd T hT hres hprod)
    · by_cases hfour : N.factorization 3 = 4
      · have hp757 : Nat.Prime 757 := by norm_num
        have h757 : 757 ∈ S := Nat.mem_primeFactors.mpr
          ⟨hp757, hp757.dvd_of_dvd_pow (hno _ hp757 (local_three_divisor_dvd hn h3 hfour (by decide))), hn⟩
        have h14713 : 14713 ∈ S := hclose h757 (by norm_num) (by decide)
        have h19 : 19 ∈ S := hclose h14713 (by norm_num) (by decide)
        have h127 : 127 ∈ S := hclose h19 (by norm_num) (by decide)
        have h5419 : 5419 ∈ S := hclose h127 (by norm_num) (by decide)
        have h313 : 313 ∈ S := hclose h5419 (by norm_num) (by decide)
        let T : Finset ℕ := {13, 61, 97, 3169, 757, 14713, 19, 127, 5419, 313}
        have hT : T ⊆ S := by
          intro p hp
          simp only [T, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hres : ∀ p ∈ T, p % 3 = 1 := by decide
        have hcard : T.card = 10 := by decide
        rw [hfour, ← show T.card = 2*4+2 by exact hcard]
        exact support_three_power_dvd T hT hres hprod
      · have hseven : N.factorization 3 = 7 := by
          have := hexp 3 h3
          omega
        have hp4561 : Nat.Prime 4561 := by norm_num
        have h4561 : 4561 ∈ S := Nat.mem_primeFactors.mpr
          ⟨hp4561, hp4561.dvd_of_dvd_pow (hno _ hp4561 (local_three_divisor_dvd hn h3 hseven (by decide))), hn⟩
        have h7 : 7 ∈ S := hclose h4561 (by norm_num) (by decide)
        have h19 : 19 ∈ S := hclose h7 (by norm_num) (by decide)
        have h127 : 127 ∈ S := hclose h19 (by norm_num) (by decide)
        have h5419 : 5419 ∈ S := hclose h127 (by norm_num) (by decide)
        have h37 : 37 ∈ S := hclose h4561 (by norm_num) (by decide)
        have h439 : 439 ∈ S := hclose h4561 (by norm_num) (by decide)
        have h67 : 67 ∈ S := hclose h37 (by norm_num) (by decide)
        have h31 : 31 ∈ S := hclose h67 (by norm_num) (by decide)
        have h331 : 331 ∈ S := hclose h31 (by norm_num) (by decide)
        have h313 : 313 ∈ S := hclose h5419 (by norm_num) (by decide)
        have h181 : 181 ∈ S := hclose h313 (by norm_num) (by decide)
        let T : Finset ℕ :=
          {13, 61, 97, 3169, 4561, 7, 19, 127, 5419, 37, 439, 67, 31, 331, 313, 181}
        have hT : T ⊆ S := by
          intro p hp
          simp only [T, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
        have hres : ∀ p ∈ T, p % 3 = 1 := by decide
        have hcard : T.card = 16 := by decide
        rw [hseven, ← show T.card = 2*7+2 by exact hcard]
        exact support_three_power_dvd T hT hres hprod
  exact reduced_numerator_not_prime hn hpow hprime

/-- The outside-prime claim when the exponent at 3 is at most four. -/
theorem outside_prime_of_three_exponent_le_four {N : ℕ} (hN : 1 < N)
    (hNf : N.factorization 3 ≤ 4) (hexp : ∀ p ∈ N.primeFactors, N.factorization p%3 = 1)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N^2) ∧ ¬ p ∣ N^2 :=
  outside_prime_of_three_exponent_le_seven hN (hNf.trans (by decide)) hexp hprime

/-- The outside-prime claim for the original exponent hypotheses. -/
theorem outside_prime_of_exponent_classes {N : ℕ} (hN : 1 < N)
    (hNf : N.factorization 3 ≤ 1) (hexp : ∀ p ∈ N.primeFactors, N.factorization p%3 = 1)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N^2) ∧ ¬ p ∣ N^2 :=
  outside_prime_of_three_exponent_le_four hN (hNf.trans (by decide)) hexp hprime

/-- In particular, the outside-prime claim holds for every squarefree input. -/
theorem squarefree_outside_prime {N : ℕ} (hN : 1 < N) (hs : Squarefree N)
    (hprime : (sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)).Prime) :
    ∃ p : ℕ, p.Prime ∧ p ∣ sigma 1 (N^2) ∧ ¬ p ∣ N^2 := by
  apply outside_prime_of_exponent_classes hN (hs.natFactorization_le_one 3) _ hprime
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

#print axioms prime_dvd_geometric_sum_iff
#print axioms sigma_sq_coprime_of_local_lengths
#print axioms reduced_numerator_factorization
#print axioms reduced_numerator_eq_of_odd_prime_weight
#print axioms odd_prime_valuation_reduced_numerator
#print axioms outside_prime_iff_reduced_numerator_not_dvd
#print axioms odd_prime_valuation_geometric_sum
#print axioms outside_prime_of_at_most_three_primes_three_mod_four
#print axioms outside_prime_of_two_prime_support
#print axioms outside_prime_of_two_primes_three_mod_four
#print axioms outside_prime_of_prime_power_local_length
#print axioms outside_prime_of_other_primes_sub_one_pow_two
#print axioms outside_prime_of_large_prime_local_lengths
#print axioms outside_prime_of_large_length_at_max_prime
#print axioms closed_local_length_divisor_count_le
#print axioms closed_local_length_valuation_le
#print axioms closed_local_length_prime_count_le
#print axioms outside_prime_of_local_order_rank
#print axioms outside_prime_of_no_nontrivial_order
#print axioms outside_prime_of_support_three_and_prime
#print axioms three_valuation_sigma_sq
#print axioms three_contributor_weight_le
#print axioms three_contributor_count_le
#print axioms closed_three_free_local_divisor
#print axioms three_free_outside_prime
#print axioms outside_prime_of_three_exponent_one
#print axioms outside_prime_of_three_exponent_le_seven
#print axioms outside_prime_of_three_exponent_le_four
#print axioms outside_prime_of_exponent_classes
#print axioms squarefree_outside_prime

end A193072
