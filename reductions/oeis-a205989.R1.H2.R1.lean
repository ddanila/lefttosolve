import OMAReductions.R_oeis_a205989_R1
import Mathlib

/-!
# Bounding the remaining denominator search in A205989

Powers of seven give an explicit covering denominator in (2N,14N],
where N = 10^n. The prime gap condition is therefore necessary.
At the other end, isolate a multiple of the smallest prime factor.

Source: https://oeis.org/A205989
-/

namespace OMA.R_oeis_a205989_R1_H2_R1
open OMA.S_oeis_a205989

private theorem seven_order (a : ℕ) {j : ℕ} (h : 7^(a+1) ∣ 10^j - 1) :
    7^a * 6 ∣ j := by
  have div : 7 ∣ 10^j - 1 := (dvd_pow_self 7 (by omega : a+1 ≠ 0)).trans h
  have md := (Nat.modEq_iff_dvd' (Nat.one_le_pow j 10 (by decide))).mpr div
  have six : 6 ∣ j := by
    have reduce : 10^(j%6) ≡ 1 [MOD 7] := by
      have e : 10^j ≡ 10^(j%6) [MOD 7] := by
        conv_lhs => rw [← Nat.mod_add_div j 6, pow_add, pow_mul]
        simpa using (Nat.ModEq.refl (10^(j%6))).mul
          ((show 10^6 ≡ 1 [MOD 7] by decide).pow (j/6))
      exact e.symm.trans md.symm
    have check : ∀ i : Fin 6, 10^i.val ≡ 1 [MOD 7] → i.val = 0 := by decide
    exact Nat.dvd_of_mod_eq_zero (check ⟨j%6, Nat.mod_lt _ (by decide)⟩ reduce)
  obtain ⟨m,rfl⟩ := six
  rw [pow_mul] at h
  have lift := Nat.emultiplicity_pow_sub_pow (by decide : Nat.Prime 7)
    (by decide) (by decide : 7 ∣ 10^6-1) (by decide) m
  rw [one_pow, emultiplicity_eq_of_dvd_of_not_dvd
    (by decide : 7^1 ∣ 10^6-1) (by decide)] at lift
  rw [pow_dvd_iff_le_emultiplicity, lift, Nat.add_comm a, Nat.cast_add] at h
  have dm : 7^a ∣ m := pow_dvd_iff_le_emultiplicity.mpr
    ((ENat.add_le_add_iff_left (by simp : (↑(1:ℕ) : ℕ∞) ≠ ⊤)).mp h)
  rw [mul_comm (7^a)]
  exact Nat.mul_dvd_mul_left 6 dm

private theorem hit (a r : ℕ) (hr : r < 7^(a+1)) (cop : ¬7 ∣ r) :
    ∃ i : ℕ, 10^i % 7^(a+1) = r := by
  let k := 7^(a+1)
  let _ : NeZero k := ⟨by unfold k; positivity⟩
  let u := ZMod.unitOfCoprime 10 ((by decide : Nat.Coprime 10 7).pow_right (a+1))
  have card : Fintype.card (ZMod k)ˣ = 7^a * 6 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow (by decide : Nat.Prime 7)
      (by omega : 0 < a+1)]
    rfl
  have power : (10 : ZMod k) ^ orderOf u = 1 := by
    simpa only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat,
      Units.val_one] using congrArg (fun v : (ZMod k)ˣ => (v : ZMod k)) (pow_orderOf_eq_one u)
  have md : 1 ≡ 10^orderOf u [MOD k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, power]
  have dvd := seven_order a ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ 10 (by decide))).mp md)
  have ord : orderOf u = Fintype.card (ZMod k)ˣ := by
    apply Nat.dvd_antisymm orderOf_dvd_card
    rw [card]
    exact dvd
  let f : Fin (orderOf u) → (ZMod k)ˣ := fun i => u^i.val
  have sur : Function.Surjective f := by
    apply Function.Bijective.surjective
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, ord]⟩
    intro i j eq
    exact Fin.ext (pow_injOn_Iio_orderOf (x := u) i.isLt j.isLt eq)
  have rc : r.Coprime k := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
    cop).symm.pow_right _
  obtain ⟨i,hi⟩ := sur (ZMod.unitOfCoprime r rc)
  have cast : (10 : ZMod k)^i.val = (r : ZMod k) := by
    simpa [f,u] using congrArg (fun v : (ZMod k)ˣ => (v : ZMod k)) hi
  refine ⟨i.val, ?_⟩
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, cast, ZMod.val_natCast, Nat.mod_eq_of_lt hr]

theorem seven_covers {N a : ℕ} (hn : 0 < N) (wide : 2*N < 7^(a+1)) :
    ∀ b < N, ∃ i : ℕ, N * (10^i % 7^(a+1)) / 7^(a+1) = b := by
  intro b hb
  let k := 7^(a+1)
  let t := b*k/N
  obtain ⟨r,lr,ur,good⟩ : ∃ r : ℕ, t < r ∧ r ≤ t+2 ∧ ¬7 ∣ r := by
    by_cases h : 7 ∣ t+1
    · exact ⟨t+2, by omega, le_rfl, by omega⟩
    · exact ⟨t+1, by omega, by omega, h⟩
  have lower : b*k < N*r := by
    rw [mul_comm N]
    exact (Nat.div_lt_iff_lt_mul hn).mp lr
  have upper : N*r < (b+1)*k := by
    have q : N*t ≤ b*k := Nat.mul_div_le _ _
    have := Nat.mul_le_mul_left N ur
    change 2*N < k at wide
    nlinarith
  have rk : r < k := by
    by_contra! h
    exact (upper.trans_le (Nat.mul_le_mul_right k hb)).not_ge (Nat.mul_le_mul_left N h)
  obtain ⟨i,hi⟩ := hit a r rk good
  refine ⟨i, ?_⟩
  rw [hi]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr upper))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr lower.le)

private theorem cop_mod {a k : ℕ} : (a % k).Coprime k ↔ a.Coprime k := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm k a]

private theorem last_block {N k : ℕ} (hn : 10 ≤ N) (hk : 0 < k)
    (small : k < 2*N) (cover : (∀ a < N, ∃ i : ℕ, N * (10^i % k) / k = a)) : N ≤ k ∧ Nat.Coprime 10 k := by
  obtain ⟨i,hi⟩ := cover (N-1) (by omega)
  have hlo := (Nat.le_div_iff_mul_le hk).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (10^i) hk
  have h : N * k ≤ N * (10^i % k) + k := by omega
  have hr' : 10^i % k + 1 = k := by
    by_contra ne
    have := Nat.mul_le_mul_left N (show 10^i % k + 2 ≤ k by omega)
    nlinarith
  have nk : N ≤ k := by nlinarith [congrArg (N * ·) hr']
  refine ⟨nk, ?_⟩
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hr'
    omega
  apply Nat.Coprime.of_dvd_left (dvd_pow_self 10 nz)
  rw [← cop_mod, show 10^i % k = k-1 by omega, Nat.coprime_self_sub_left hk]
  exact Nat.coprime_one_left k

private theorem middle {N m : ℕ} (hm : 2 ≤ m) (co : N.Coprime m) :
    ∃ j < m, m ≤ 2*(N*j % m)+1 ∧ 2*(N*j % m) ≤ m := by
  let _ : NeZero m := ⟨by omega⟩
  let z : ZMod m := (N : ZMod m)⁻¹ * ↑(m/2)
  refine ⟨z.val, ZMod.val_lt _, ?_⟩
  have inv : (N : ZMod m)⁻¹ * N = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul co
  have eq : N * z.val % m = m/2 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, mul_comm (N : ZMod m), inv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : m/2 < m)]
  rw [eq]
  omega

/-- The nonunit d*j is the sole integer in the block with index N*j/m. -/
private theorem isolate {N d m j r : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (small : d*m+d ≤ 2*N) (lo : m ≤ 2*(N*j % m)+1) (hi : 2*(N*j % m) ≤ m)
    (eq : N*r/(d*m) = N*j/m) : r = d*j := by
  have pos : 0 < d*m := by positivity
  have l := (Nat.le_div_iff_mul_le pos).mp eq.ge
  have h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le eq.le)
  have id := congrArg (d * ·) (Nat.mod_add_div (N*j) m)
  have l' := Nat.mul_le_mul_left d lo
  have h' := Nat.mul_le_mul_left d hi
  rcases lt_trichotomy r (d*j) with hr | hr | hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, hd, h', id, l]
  · exact hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, l', id, h]


private theorem divisor_gap {n k d : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : k < 2*10^n) (cover : ∀ a < 10^n, ∃ i : ℕ, 10^n * (10^i % k) / k = a)
    (dvd : d ∣ k) (hd : 2 ≤ d) (lt : d < k) : 2*10^n < k+d := by
  by_contra! hgap
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  obtain ⟨m,rfl⟩ := dvd
  have hm : 2 ≤ m := by
    by_contra! h
    nlinarith
  obtain ⟨j,hj,lo,hi⟩ := middle hm ((co.pow_left n).of_dvd_right (dvd_mul_left _ _))
  have a : 10^n*j/m < 10^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  obtain ⟨i,eq⟩ := cover _ a
  have unit := cop_mod.mpr (co.pow_left i)
  rw [isolate hm hd hgap lo hi eq] at unit
  have dd := (unit.of_dvd_left (dvd_mul_right d j)).eq_one_of_dvd (dvd_mul_right d m)
  omega

private theorem rem_pow (p i : ℕ) : ((10 : ZMod p)^i).val = 10^i % p := by
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]

private theorem candidate_of_prime {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (pr : k.Prime) (small : k < 2*10^n) (cover : (∀ a < (10^n), ∃ i : ℕ, (10^n) * (10^i % k) / k = a)) : k ∈ Cands n := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  let _ : Fact k.Prime := ⟨pr⟩
  have ten : (10 : ZMod k) ≠ 0 := by
    intro h
    have := ZMod.val_inv_mul co
    rw [Nat.cast_ofNat, h, mul_zero] at this
    exact zero_ne_one this
  refine ⟨pr,nk,?_⟩
  let D := orderOf (10 : ZMod k)
  have dvd : D ∣ k-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ten)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos dvd (by omega)
  let f := fun i : ℕ => 10^n * (10^i % k) / k
  have sub : Finset.range (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    refine Finset.mem_image.mpr ⟨i % D, Finset.mem_range.mpr (Nat.mod_lt i dp), ?_⟩
    unfold f D
    rw [← rem_pow, pow_mod_orderOf, rem_pow]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_range] at bound
  obtain ⟨m,hm⟩ := dvd
  change D = _
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left D (show 2 ≤ m+1+1 by omega)
    omega

/-- The gap condition is necessary, independently of any estimate for Artin primes. -/
theorem necessary (h : OMA.R_oeis_a205989_R1.H2) (n p : ℕ) (hn : 1 ≤ n)
    (hp : IsLeast (Cands n) p) :
    p ≤ 7^(Nat.log 7 (2*10^n)+1) ∧ 7^(Nat.log 7 (2*10^n)+1) ≤ 14*10^n := by
  have wide := Nat.lt_pow_succ_log_self (by decide : 1 < 7) (2*10^n)
  constructor
  · by_contra! lt
    exact h n p hn hp _ (by omega) lt (seven_covers (by positivity) wide)
  · have := Nat.pow_log_le_self 7 (by positivity : 2*10^n ≠ 0)
    rw [pow_succ]
    omega

/-- An explicit upper bound on the first candidate whenever one exists. -/
def H1 : Prop := ∀ n p : ℕ, 2 ≤ n → IsLeast (Cands n) p →
  p ≤ 7^(Nat.log 7 (2*10^n)+1)

/-- Even the first candidate has to be near twice the block count or larger. -/
def H2 : Prop := ∀ n p : ℕ, 2 ≤ n → IsLeast (Cands n) p →
  2*10^n + 1 < p + p.sqrt →
  ∀ k : ℕ, 3 * 10^n ≤ 2*k → k < p → k < 7^(Nat.log 7 (2*10^n)+1) →
    (k < 2*10^n → ¬ k.Prime ∧ 2*10^n < k + k.minFac) →
    ¬ (∀ a < 10^n, ∃ i : ℕ, 10^n * (10^i % k) / k = a)

theorem main : H1 → H2 → OMA.R_oeis_a205989_R1.H2 := by
  intro bound exclude n p hn hp k low lt cover
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have narrow : k < 2*10^n → ¬ k.Prime ∧ 2*10^n < k + k.minFac := by
    intro small
    have np : ¬ k.Prime := by
      intro pr
      exact lt.not_ge (hp.2 (candidate_of_prime hn (by omega) pr small cover))
    exact ⟨np, divisor_gap hn (by omega) small cover (Nat.minFac_dvd k)
      (Nat.minFac_prime (by omega : k ≠ 1)).two_le
      ((Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ k)).mp np)⟩
  have far : 2*10^n + 1 < p + p.sqrt := by
    have pos : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
    by_cases small : k < 2*10^n
    · obtain ⟨np,gap⟩ := narrow small
      have sq := Nat.minFac_sq_le_self (by omega : 0 < k) np
      rw [pow_two] at sq
      have := Nat.le_sqrt.mpr (sq.trans lt.le)
      omega
    · omega
  have two : 2 ≤ n := by
    by_contra! h
    obtain rfl : n = 1 := by omega
    have cand : 17 ∈ Cands 1 := by
      refine ⟨by decide, by decide, ?_⟩
      apply orderOf_eq_prime_pow (p:=2) (n:=3) <;> decide
    have := hp.2 cand
    have hs : p.sqrt < 5 := by
      by_contra! h5
      have := Nat.le_sqrt.mp h5
      omega
    norm_num at far
    omega
  exact exclude n p two hp far k low lt (lt_of_lt_of_le lt (bound n p two hp)) narrow cover

end OMA.R_oeis_a205989_R1_H2_R1
