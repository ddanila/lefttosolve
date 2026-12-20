import Spacing

/-! Cook's odd-multiple obstruction (Section 7.3), localized at a
future minimum. Active support supplies a prime without a size comparison
to the previous maximum. -/
namespace OddCrossing263
open Filter Topology Finset Budget263 Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem adjacent (i : ℕ) : (u i).Coprime (u (i+1)) := by
  apply Nat.eq_one_of_dvd_one
  apply dvd_trans _ (show (u i).gcd (v i) ∣ 1 by rw [show (u i).gcd (v i) = 1 from (h.data i).1])
  have d := Nat.gcd_dvd_left (u i) (u (i+1))
  have e := dvd_mul_of_dvd_right d (b i)
  rw [(h.move i).2.1] at e
  exact Nat.dvd_gcd d ((Nat.dvd_add_left (dvd_mul_of_dvd_right
    (Nat.gcd_dvd_right (u i) (u (i+1))) (g i))).mp e)

theorem crossing (hb : ∀ i, 0 < b i) {m p : ℕ} (low : Low u m)
    (rates : ∀ i ≥ m, rate b i < 2) (hp : p.Prime) (large : 7 ≤ p) (dv : p ∣ v m) :
    ∃ i ≥ m, u i < p*(2*u m+1) ∧ p*(2*u m+1) < u (i+1) ∧
      u i+2 < u (i+1) ∧ ∀ j ∈ Icc m i, u j < p*(2*u m+1) := by
  classical
  let S := p*(2*u m+1)
  have up : 0 < u m := Nat.pos_of_mul_pos_right
    (show 0 < u m*U m from h.flow.hp _)
  have above : u m < S := by unfold S; nlinarith
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop S))
    exact ⟨max m n,le_max_left _ _,hn _ (le_max_right _ _)⟩
  let n := Nat.find reached
  have spec : m ≤ n ∧ S ≤ u n := Nat.find_spec reached
  have mn : m < n := spec.1.lt_of_ne (by intro eq; have := spec.2; rw [← eq] at this; omega)
  have pre (i : ℕ) (mi : m ≤ i) (inn : i < n) : u i < S :=
    lt_of_not_ge (fun ge => Nat.find_min reached inn ⟨mi,ge⟩)
  have keep : p ∣ v n := by
    by_contra no
    obtain ⟨i,hi,_,d⟩ := Persistence263.interval h hb hp mn.le
      (show p^1 ∣ v m by simpa) (by simpa)
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    have a : (g i:ℝ)*u (i+1) < 2*(S:ℝ) := by
      rw [h.ru]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rates i l).le (by positivity))
        (mul_lt_mul_of_pos_left (by exact_mod_cast pre i l r) (by norm_num))
    have z : p^2*u m < 2*S :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_dvd (h.move i).1 d) (low (i+1) (by omega)))
        (by exact_mod_cast a)
    unfold S at z
    have c : 2*(2*u m+1) ≤ p*u m := by nlinarith
    nlinarith [Nat.mul_le_mul_left p c]
  have gt : S < u n := spec.2.lt_of_ne (by
    intro eq
    have z : p ∣ u n := eq ▸ dvd_mul_right _ _
    exact hp.not_dvd_one ((h.data n).1 ▸ Nat.dvd_gcd z keep))
  have odd : S % 2 = 1 := by
    have pp : p % 2 = 1 := by
      have := hp.odd_of_ne_two (by omega)
      exact Nat.odd_iff.mp this
    unfold S
    rw [Nat.mul_mod,pp]
    omega
  have a := pre (n-1) (by omega) (by omega)
  refine ⟨n-1,by omega,a,?_,?_,fun j hj => pre j (mem_Icc.mp hj).1
    (by have := (mem_Icc.mp hj).2; omega)⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact gt
  · rw [Nat.sub_add_cancel (by omega)]
    by_contra! small
    have c := adjacent h (n-1)
    rw [Nat.sub_add_cancel (by omega)] at c
    have bad : 2 ∣ 1 := c ▸ Nat.dvd_gcd (by omega : 2 ∣ u (n-1)) (by omega : 2 ∣ u n)
    omega

theorem frequent (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i) (N : ℕ) :
    ∃ m ≥ N, Low u m ∧ ∃ i ≥ m, u i+2 < u (i+1) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Support263.active h hb large 2)
  obtain ⟨c,hc⟩ := eventually_atTop.1
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)))
  obtain ⟨m,hm,low⟩ := late u (N+a+c+16)
  have big := ha m (by omega)
  have ex : ∃ p ∈ (v m).primeFactors, 7 ≤ p := by
    by_contra! no
    have sub : (v m).primeFactors ⊆ range 7 := fun p hp => mem_range.mpr (no p hp)
    have z := card_le_card sub
    rw [card_range] at z
    omega
  obtain ⟨p,hp,l⟩ := ex
  obtain ⟨i,mi,_,_,jump,_⟩ := crossing h hb low (fun i hi => hc i (by omega))
    (Nat.prime_of_mem_primeFactors hp) l (Nat.dvd_of_mem_primeFactors hp)
  exact ⟨m,by omega,low,i,mi,jump⟩

#print axioms adjacent
#print axioms crossing
#print axioms frequent
end OddCrossing263
