import Aggregate
import SlowLoss

/-! No future minimum is needed for simultaneous long-lived primes. -/
namespace ManyPrimes263
open Filter Finset Joint263 SlowLoss263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem many (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) (B k : ℕ) :
    ∀ᶠ m in atTop, ∃ S : Finset ℕ, (m-S.card)*k < m ∧
      ∀ p ∈ S, p.Prime ∧ m+B^m < p ∧
        (∀ j ∈ Icc m (m+B^m), p ∣ v j) ∧ (∀ j ∈ Ico m (m+B^m), ¬ p ∣ b j) := by
  let L := 4*(k+1)
  let D := ((B+2)^2)^L
  have lp : 0 < L := by unfold L; omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Crowding263.linear h cap).2
  filter_upwards [Support263.active h hb large L,Crowding263.separated h hb cap D,
    eventually_gt_atTop ((D+v 0+L+2)*L),eventually_ge_atTop N] with m count sep big late
  let A := (v m).primeFactors
  let S := A.filter (fun p => m+B^m < p)
  let T := (A \ range (m/L)) \ S
  have mp : 0 < m := by omega
  have data (p : ℕ) (hp : p ∈ T) :
      p.Prime ∧ D ≤ p ∧ m ≤ p^2 ∧ p ≤ m+B^m ∧ ∃ i < m, p ∣ b i := by
    obtain ⟨a,c⟩ := mem_sdiff.mp hp
    obtain ⟨ap,r⟩ := mem_sdiff.mp a
    have pr := Nat.prime_of_mem_primeFactors ap
    have l := not_lt.mp (mt mem_range.mpr r)
    have z := (Nat.le_div_iff_mul_le lp).mpr big.le
    have s := (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_of_le l)
    have size : m ≤ p^2 := by nlinarith [show L+1 ≤ p by omega]
    exact ⟨pr,by omega,size,le_of_not_gt (fun e => c (mem_filter.mpr ⟨ap,e⟩)),
      source h pr (fun x => by have := Nat.le_of_dvd (h.data 0).2.1 x; omega) m
        (Nat.dvd_of_mem_primeFactors ap)⟩
  have small : L*T.card < m := by
    by_contra! no
    have ne : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (mp.trans_le no))
    obtain ⟨p,hp,le⟩ := geometric D T ne (fun p hp => (data p hp).2.1) (by
      intro p hp q hq lt
      obtain ⟨pr,_,sq,_,x⟩ := data p hp
      obtain ⟨qr,_,_,_,y⟩ := data q hq
      exact sep p q pr qr lt sq x y)
    have z : ((B+2)^m)^2 ≤ p := by
      rw [← pow_mul,mul_comm m,pow_mul]
      exact (Nat.pow_le_pow_right (by positivity) no).trans (by rw [pow_mul]; exact le)
    have a := (m.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ B+2) m)
    have bnd := Nat.pow_le_pow_left (by omega : B ≤ B+2) m
    have upper := (data p hp).2.2.2.1
    nlinarith
  have size : A.card ≤ m/L + T.card + S.card := by
    have sub : A ⊆ (range (m/L) ∪ T) ∪ S := by
      intro p hp
      by_cases s : p ∈ S
      · exact mem_union_right _ s
      by_cases r : p < m/L
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr r))
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hp,mt mem_range.mp r⟩,s⟩))
    have z := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rwa [card_range] at z
  refine ⟨S,?_,?_⟩
  · have le : m-S.card ≤ m-A.card + m/L + T.card := by have := Nat.zero_le (m/L); omega
    have a := Nat.mul_le_mul_right L le
    rw [add_mul,add_mul] at a
    rw [mul_comm L] at small
    have z := Nat.div_mul_le_self m L
    change (m-A.card)*L < m at count
    have t : (m-S.card)*L < 3*m := by omega
    unfold L at t
    nlinarith
  intro p hp
  obtain ⟨ap,gt⟩ := mem_filter.mp hp
  have pr := Nat.prime_of_mem_primeFactors ap
  have avoid (j : ℕ) (lt : j < m+B^m) : ¬ p ∣ g j := fun dv =>
    (hN _ (late.trans (Nat.le_add_right _ _)) j lt).not_ge
      (gt.le.trans (Nat.le_of_dvd (h.move j).1 dv))
  have keep (j : ℕ) (hj : j ∈ Icc m (m+B^m)) : p ∣ v j := by
    obtain ⟨mj,jn⟩ := mem_Icc.mp hj
    by_contra gone
    obtain ⟨i,hi,_,gi⟩ := Persistence263.interval h hb (k := 1) pr mj
      (by simpa using Nat.dvd_of_mem_primeFactors ap) (by simpa)
    exact avoid i ((mem_Ico.mp hi).2.trans_le jn)
      ((dvd_pow_self p (by decide : 1+1 ≠ 0)).trans gi)
  refine ⟨pr,gt,keep,?_⟩
  intro j hj d
  have e := (Aggregate263.localPrice (keep j (Ico_subset_Icc_self hj)) (h.data j).2.1
    (h.data j).1 (h.data (j+1)).1 (h.move j).2.1 (h.move j).2.2).2
  exact avoid j (mem_Ico.mp hj).2 ((dvd_mul_of_dvd_right (Nat.dvd_gcd (dvd_refl p) d) _).trans e)

#print axioms many
end ManyPrimes263
