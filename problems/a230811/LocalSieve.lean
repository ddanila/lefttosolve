import Mathlib

/-! Local strong tests for the six positions in A230811. -/
namespace LocalSieve

/-- A primitive prime divisor for a prime exponent, including signed bases. -/
theorem fresh {b : ℤ} (hb : 2 ≤ b.natAbs) (hb' : b.natAbs ≤ 4)
    {r : ℕ} (hr : r.Prime) (hr5 : 5 < r) :
    ∃ p : ℕ, p.Prime ∧ r < p ∧ (b : ZMod p) ^ r = 1 := by
  let s := ∑ i ∈ Finset.range r, b ^ i
  have he : s * (b - 1) = b ^ r - 1 := geom_sum_mul b r
  have hs : s.natAbs ≠ 1 := by
    intro h
    have hu := congrArg Int.natAbs he
    rw [Int.natAbs_mul, h, one_mul] at hu
    have hl := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ r)).trans
      (Nat.pow_le_pow_left hb r)
    rw [← Int.natAbs_pow] at hl
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hs
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (s : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr (Int.natCast_dvd.mpr hd)
  have hpow : (b : ZMod p) ^ r = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) he
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one, hz, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hn : (b : ZMod p) ≠ 1 := by
    intro h
    have hpr : p ∣ r := by
      apply (ZMod.natCast_eq_zero_iff r p).mp
      simpa [s,h] using hz
    have hpb : p ∣ (b-1).natAbs := by
      rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [h]
    have := Nat.le_of_dvd (by omega : 0 < (b-1).natAbs) hpb
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    omega
  have ho : orderOf (b : ZMod p) = r :=
    ((Nat.dvd_prime hr).mp (orderOf_dvd_iff_pow_eq_one.mpr hpow)).resolve_left
      (by simpa using hn)
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h
    simp [h, hr.ne_zero] at hpow
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hb0)
  rw [ho] at hdvd
  have := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p-1) hdvd
  exact ⟨p,hp,by omega,hpow⟩

/-- The factor occurs exactly once and passes the prescribed signed test
for the odd part d of n-1 (in fact for any such decomposition). -/
def Pass (b : ℤ) (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n ∧
  ∀ s d : ℕ, n = 1 + 2^s*d → (b : ZMod p)^d = 1

/-- Refine any progression, forcing k distinct new prime factors. -/
theorem refineAt (a M i B : ℕ) (hM : 0 < M) {b : ℤ}
    (hb : 2 ≤ b.natAbs) (hb' : b.natAbs ≤ 4) (k : ℕ) :
    ∃ c N : ℕ, 0 < N ∧ ∃ P : Finset ℕ, P.card = k ∧
      ∀ x : ℕ, x ≡ c [MOD N] → x ≡ a [MOD M] ∧
        ∀ p ∈ P, B < p ∧ Pass b (x+i) p := by
  induction k with
  | zero => exact ⟨a,M,hM,∅,rfl,fun x hx => ⟨hx,by simp⟩⟩
  | succ k ih =>
    obtain ⟨c,N,hN,P,hP,old⟩ := ih
    obtain ⟨r,hrb,hr⟩ := Nat.exists_infinite_primes (N + B + i + 6 + P.sup id)
    obtain ⟨p,hp,hrp,hpow⟩ := fresh hb hb' hr (by omega)
    have hnew : p ∉ P := by
      intro h
      have hh : p ≤ P.sup id := Finset.le_sup (f := id) h
      omega
    have hrN := Nat.coprime_of_lt_prime hN.ne' (by omega : N < r) hr
    have hpN := Nat.coprime_of_lt_prime hN.ne' (by omega : N < p) hp
    have hpr := Nat.coprime_of_lt_prime hr.ne_zero hrp hp
    obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder hrN.symm c (r+1-i)
    obtain ⟨v,hv1,hv2⟩ := Nat.chineseRemainder
      ((hpN.mul_right hpr).pow_left 2).symm u (p-i)
    refine ⟨v,N*r*p^2,by have := hp.pos; have := hr.pos; positivity,
      insert p P,by rw [Finset.card_insert_of_notMem hnew,hP],?_⟩
    intro x hx
    have xu := (hx.of_mul_right _).trans hv1
    obtain ⟨ha,hprev⟩ := old x ((xu.of_mul_right _).trans hu)
    refine ⟨ha,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · have hq2 := ((hx.of_mul_left _).trans hv2).add_right i
      rw [Nat.sub_add_cancel (by omega : i ≤ q)] at hq2
      have hqr := ((xu.of_mul_left _).trans hv).add_right i
      rw [Nat.sub_add_cancel (by omega : i ≤ r+1)] at hqr
      have hlt : q < q^2 := by nlinarith [hp.one_lt]
      refine ⟨by omega,hp,(hq2.dvd_iff (by exact dvd_pow_self q (by decide : 2 ≠ 0))).mpr
        (dvd_refl q),fun hd => ?_,?_⟩
      · exact (not_le_of_gt hlt) (Nat.le_of_dvd hp.pos ((hq2.dvd_iff (dvd_refl _)).mp hd))
      · intro s d he
        rw [he] at hqr
        have h1 : r+1 ≡ 1 [MOD r] := by simp [Nat.ModEq]
        have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 2^s*d)).mp (hqr.trans h1).symm
        rw [Nat.add_sub_cancel_left] at hd
        have hrd := (hr.dvd_mul.mp hd).resolve_left (fun h =>
          (by omega : ¬ r ≤ 2) (Nat.le_of_dvd (by decide) (hr.dvd_of_dvd_pow h)))
        obtain ⟨t,rfl⟩ := hrd
        rw [pow_mul,hpow,one_pow]
    · exact hprev q h

/-- The selected branches at offsets 0,2,4,6,8,10 are respectively
minus, minus, squared minus, plus, minus and minus. -/
def base (i : ℕ) : ℤ := if i = 2 then -4 else if i = 3 then 2 else -2

def Many (x i B k : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, B < p ∧ Pass (base i) (x+2*i) p

theorem simultaneous (a M B k : ℕ) (hm : 0 < M) (l : ℕ) :
    ∃ c N : ℕ, 0 < N ∧ ∀ x : ℕ, x ≡ c [MOD N] →
      x ≡ a [MOD M] ∧ ∀ i < l, Many x i B k := by
  induction l with
  | zero => exact ⟨a,M,hm,fun x hx => ⟨hx,by simp⟩⟩
  | succ l ih =>
    obtain ⟨c,N,hN,old⟩ := ih
    obtain ⟨u,T,hT,P,hP,new⟩ := refineAt c N (2*l) B hN (b := base l)
      (by unfold base; split_ifs <;> decide) (by unfold base; split_ifs <;> decide) k
    refine ⟨u,T,hT,?_⟩
    intro x hx
    obtain ⟨h,hf⟩ := new x hx
    obtain ⟨ha,hg⟩ := old x h
    refine ⟨ha,fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
    · exact ⟨P,hP,hf⟩
    · exact hg i hlt

/-- Arbitrarily large starts in any prescribed residue class. -/
theorem six (a M B k L : ℕ) (hm : 0 < M) :
    ∃ x : ℕ, L < x ∧ x ≡ a [MOD M] ∧ ∀ i < 6, Many x i B k := by
  obtain ⟨c,N,hN,h⟩ := simultaneous a M B k hm 6
  exact ⟨c + (L+1)*N,by nlinarith,h _ (by simp [Nat.ModEq])⟩

/-- Keep the six prescribed small-prime patterns and exclude every
additional prime up to B, independently of the number of forced factors. -/
theorem obstruction (B k L : ℕ) :
    ∃ x : ℕ, L < x ∧ x ≡ 2641 [MOD 12600] ∧
      (∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ B → ∀ i < 6, ¬ p ∣ x + 2*i) ∧
      ∀ i < 6, Many x i (max B 10) k := by
  let S := (Finset.Icc 11 B).filter Nat.Prime
  let m := ∏ p ∈ S, p
  have hm : 0 < m := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hco : Nat.Coprime 12600 m := by
    refine Nat.coprime_prod_right_iff.mpr ?_
    intro p hp
    obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
    have := (Finset.mem_Icc.mp hb).1
    have h : p.Coprime 2 ∧ p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 7 := by
      repeat' first | constructor | exact Nat.coprime_of_lt_prime (by decide) (by omega) hp
    rw [show 12600 = 2^3 * 3^2 * 5^2 * 7 by decide]
    exact (((h.1.pow_right 3).mul_right (h.2.1.pow_right 2)).mul_right
      (h.2.2.1.pow_right 2) |>.mul_right h.2.2.2).symm
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder hco 2641 (m-1)
  obtain ⟨x,hx,hxa,hf⟩ := six a (12600*m) (max B 10) k L (by positivity)
  refine ⟨x,hx,(hxa.of_mul_right _).trans ha,?_,hf⟩
  intro p hp h11 hB i hi hd
  have hpm : p ∣ m := Finset.dvd_prod_of_mem id
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h11,hB⟩,hp⟩ : p ∈ S)
  have hc := ((hxa.of_mul_left _).trans ha').add_right 1
  rw [Nat.sub_add_cancel hm] at hc
  have hp1 := (hc.dvd_iff hpm).mpr hpm
  by_cases h : i = 0
  · subst i
    simp only [mul_zero,add_zero] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hp1)
  · have hh := Nat.dvd_sub hd hp1
    have := Nat.le_of_dvd (by omega : 0 < x + 2*i - (x+1)) hh
    omega

private theorem small_table : ∀ i : Fin 6, ∀ p : Fin 11, p.val.Prime →
    p.val ∣ 12600 ∧ (p.val ∣ 2641+2*i.val → p.val^2 ∣ 12600 ∧
      ¬ p.val^2 ∣ 2641+2*i.val ∧ p.val ∣ (base i.val - 1).natAbs) := by
  decide +kernel

/-- Every actual factor up to B passes the same selected test as the
forced factors beyond B. No assertion is made for the remaining cofactor. -/
theorem local_tests (B k L : ℕ) :
    ∃ x : ℕ, L < x ∧ x ≡ 2641 [MOD 12600] ∧ ∀ i < 6,
      Many x i (max B 10) k ∧
      ∀ p ≤ B, p.Prime → p ∣ x+2*i → Pass (base i) (x+2*i) p := by
  obtain ⟨x,hx,hr,avoid,h⟩ := obstruction B k L
  refine ⟨x,hx,hr,?_⟩
  intro i hi
  refine ⟨h i hi,?_⟩
  intro p hB hp hd
  have hsmall : p < 11 := lt_of_not_ge (fun h11 => avoid p hp h11 hB i hi hd)
  obtain ⟨hs,ht⟩ := small_table ⟨i,hi⟩ ⟨p,hsmall⟩ hp
  have hc := hr.add_right (2*i)
  obtain ⟨hsq,hn,hb⟩ := ht ((hc.dvd_iff hs).mp hd)
  refine ⟨hp,hd,fun hh => hn ((hc.dvd_iff hsq).mp hh),?_⟩
  intro s d _
  have he : (base i : ZMod p) = 1 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (base i - 1) p).mpr (Int.natCast_dvd.mpr hb)
    simpa [sub_eq_zero] using hz
  rw [he,one_pow]

#print axioms local_tests

end LocalSieve
