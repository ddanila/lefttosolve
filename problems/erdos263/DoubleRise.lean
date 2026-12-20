import Turnover
import Jump

/-! A last crossing forces two consecutive rises of three. At a multiple
of four, Cook's square constraint rules out an incoming rise of one. -/
namespace DoubleRise263
open Filter Topology Finset Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem clean (i : ℕ) (rateBound : rate b i < 2) (rise : u i < u (i+1)) : g i = 1 := by
  have pos := (h.move i).1
  by_contra bad
  have two : (2:ℝ) ≤ g i := by exact_mod_cast (show 2 ≤ g i by omega)
  have step : (u i:ℝ) < u (i+1) := by exact_mod_cast rise
  nlinarith [h.ru i, mul_le_mul_of_nonneg_right two (Nat.cast_nonneg (α := ℝ) (u (i+1))),
    mul_le_mul_of_nonneg_right rateBound.le (Nat.cast_nonneg (α := ℝ) (u i))]

theorem matchRise (i : ℕ) (g0 : g i = 1) (g1 : g (i+1) = 1)
    (four : 4 ∣ u (i+1)) (rise : u i < u (i+1)) (cap : u (i+1) ≤ u i+3)
    (out : u (i+2) = u (i+1)+3) : u (i+1) = u i+3 := by
  obtain ⟨_,x,y⟩ := h.move i
  have z := (h.move (i+1)).2.1
  rw [g0,one_mul] at x y
  rw [g1,one_mul] at z
  have eq : b i^2*u i + u (i+2) = (b i+b (i+1))*u (i+1) := by
    rw [sq,mul_assoc,x,mul_add,y,add_mul,z]
    ring
  have e : (b i:ℤ)^2*u i + u (i+2) = ((b i:ℤ)+b (i+1))*u (i+1) := by exact_mod_cast eq
  have mod4 := (Jump263.jump _ _ _ _ _ e).of_dvd
    (show (4:ℤ) ∣ (u (i+1):ℤ) by exact_mod_cast four)
  have d := Int.modEq_iff_dvd.mp mod4
  have odd : ¬ 2 ∣ u i := fun dv => by
    have d2 : 2 ∣ 1 := (OddCrossing263.adjacent h i) ▸ Nat.dvd_gcd dv (by omega : 2 ∣ u (i+1))
    omega
  by_contra bad
  rw [show (u (i+1):ℤ)-u i = 1 by omega, mul_one,
    show (u (i+2):ℤ)-u (i+1) = 3 by omega] at d
  rcases Int.even_or_odd (b i:ℤ) with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [hk, show (k+k)^2 = 4*k^2 by ring] at d
    omega
  · rw [hk, show (2*k+1)^2 = 4*(k^2+k)+1 by ring] at d
    omega

theorem protectedRun (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    {p a : ℕ} (hp : 1 < p) (pn : Nat.Coprime 3 p) (dp : 4 ∣ p) (da : 4 ∣ a)
    (N : ℕ) : ∃ i ≥ N, p ∣ u (i+1)+a ∧ u (i+1) = u i+3 ∧ u (i+2) = u (i+1)+3 ∧
      g i = 1 ∧ g (i+1) = 1 ∧ ∃ n ≥ i+2, u (i+1)+3*p < u n ∧
        ∀ j, i < j → j ≤ n → u (i+1) ≤ u j := by
  obtain ⟨C,hC⟩ := eventually_atTop.1 (cap.and
    (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  obtain ⟨m,⟨test,card⟩,big⟩ := ((Turnover263.highWall h hb cap |>.and
    (Support263.active h hb large 3)).and (eventually_ge_atTop (4*(N+C+p+4)))).exists
  have ex : ∃ q ∈ (v m).primeFactors, m ≤ 2*q := by
    by_contra! no
    have sub : (v m).primeFactors ⊆ range ((m+1)/2) :=
      fun q hq => mem_range.mpr (by have := no q hq; omega)
    have z := card_le_card sub
    rw [card_range] at z
    omega
  obtain ⟨q,hq,l⟩ := ex
  have prime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨t,n,mn,mt,_,un,d0,d1,d2,keep⟩ := test p q a hp prime pn
    (by omega) (by omega) (by nlinarith) (Nat.dvd_of_mem_primeFactors hq)
  let P (k : ℕ) := m ≤ k ∧ u k ≤ t
  classical
  let i := Nat.findGreatest P n
  have hi : P i := Nat.findGreatest_spec mn (show P m from ⟨le_rfl,mt⟩)
  obtain ⟨mi,prev⟩ := hi
  have bound : i ≤ n := Nat.findGreatest_le n
  have after (j : ℕ) (ij : i < j) (jn : j ≤ n) : t < u j ∧ u j ≠ t+2 := by
    have bad : ¬ P j := Nat.findGreatest_is_greatest ij jn
    exact ⟨lt_of_not_ge (fun e => bad ⟨by omega,e⟩),fun e =>
      prime.not_dvd_one ((h.data j).1 ▸ Nat.dvd_gcd (e.symm ▸ d2 : q ∣ u j)
        (keep j (mem_Icc.mpr ⟨by omega,jn⟩)))⟩
  have lt : i < n := lt_of_le_of_ne bound (by intro eq; rw [eq] at prev; omega)
  have a1 := after (i+1) (by omega) lt
  have step := (hC i (by omega)).1
  have top : ¬ t+3 ≤ u (i+1) := fun ge =>
    ShortBlock263.basic (P := 3) (by decide) (dvd_refl 3) t (by simpa) _ _ prev ge step
      (OddCrossing263.adjacent h i)
  have hit : u (i+1) = t+1 := by omega
  have four : 4 ∣ u (i+1) := by have := dp.trans d1; omega
  have jn : i+2 ≤ n := by
    by_contra! bad
    rw [show n=i+1 by omega] at un
    omega
  have a2 := after (i+2) (by omega) jn
  have odd : ¬ 2 ∣ u (i+2) := fun dv => by
    have d : 2 ∣ 1 := (OddCrossing263.adjacent h (i+1)) ▸ Nat.dvd_gcd
      (by omega : 2 ∣ u (i+1)) dv
    omega
  have out : u (i+2) = u (i+1)+3 := by have c : u (i+2) ≤ u (i+1)+3 := (hC (i+1) (by omega)).1; omega
  have g0 := clean h i (hC i (by omega)).2 (by omega)
  have g1 := clean h (i+1) (hC (i+1) (by omega)).2 (show u (i+1) < u (i+2) by omega)
  exact ⟨i,by omega,by rwa [hit],matchRise h i g0 g1 four (by omega) step out,out,g0,g1,
    n,jn,by omega,fun j ij hj => by have := (after j ij hj).1; omega⟩

theorem forced (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3)
    {p a : ℕ} (hp : 1 < p) (pn : Nat.Coprime 3 p) (dp : 4 ∣ p) (da : 4 ∣ a)
    (N : ℕ) : ∃ i ≥ N, p ∣ u (i+1)+a ∧ u (i+1) = u i+3 ∧ u (i+2) = u (i+1)+3 ∧
      g i = 1 ∧ g (i+1) = 1 := by
  obtain ⟨i,hi,div,left,right,x,y,_⟩ := protectedRun h hb large cap hp pn dp da N
  exact ⟨i,hi,div,left,right,x,y⟩

#print axioms protectedRun
#print axioms clean
#print axioms matchRise
#print axioms forced
end DoubleRise263
