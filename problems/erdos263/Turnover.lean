import Crowding

/-! With upward jumps at most three, a sufficiently large active prime
survives until the numerator hits a prescribed congruence class. -/
namespace Turnover263
open Filter Topology Finset Budget263 Joint263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem highWall (hb : ∀ i, 0 < b i) (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) :
    ∀ᶠ m in atTop, ∀ p q a : ℕ, 1 < p → q.Prime → Nat.Coprime 3 p → q ≠ 3 → p < q →
      m ≤ q^2 → q ∣ v m →
      ∃ t n, m ≤ n ∧ u m ≤ t ∧ t < u m + 3*p*q ∧ t+1+3*p < u n ∧
        3 ∣ t ∧ p ∣ t+1+a ∧ q ∣ t+2 ∧ ∀ l ∈ Icc m n, q ∣ v l := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cap.and
    ((h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))).and
      (h.escape.eventually (eventually_ge_atTop 24))))
  filter_upwards [eventually_ge_atTop N, (Crowding263.linear h cap).1] with m hm bound
  intro p q a hp hq pn qn lt size qd
  classical
  let S := u m + 3*p*q + 1 + 3*p
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.escape.eventually (eventually_ge_atTop S))
    exact ⟨max m n,le_max_left _ _,hn _ (le_max_right _ _)⟩
  obtain ⟨mn,gain⟩ := Nat.find_spec reached
  have pre (i : ℕ) (mi : m ≤ i) (hi : i < Nat.find reached) : u i < S :=
    lt_of_not_ge fun ge => Nat.find_min reached hi ⟨mi,ge⟩
  have keep (i : ℕ) (mi : m ≤ i) (hi : i ≤ Nat.find reached) : q ∣ v i := by
    by_contra no
    obtain ⟨l,hl,_,e⟩ := Persistence263.interval h hb hq mi
      (show q^1 ∣ v m by simpa) (by simpa)
    obtain ⟨ml,li⟩ := mem_Ico.mp hl
    have a : (g l:ℝ)*u (l+1) < 2*(S:ℝ) := by
      rw [h.ru]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hN l (by omega)).2.1.le (by positivity))
        (mul_lt_mul_of_pos_left (by exact_mod_cast pre l ml (li.trans_le hi)) (by norm_num))
    have z : q^2*24 < 2*S :=
      lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_dvd (h.move l).1 e) (hN (l+1) (by omega)).2.2)
        (by exact_mod_cast a)
    unfold S at z
    nlinarith [Nat.mul_le_mul_right q lt.le, hq.two_le]
  have pq : p.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun d => lt.not_ge (Nat.le_of_dvd (by omega) d))).symm
  have tq := (Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm qn)
  let f (i : ℕ) := if i=0 then 3 else if i=1 then p else q
  have pair : Set.Pairwise (↑(range 3) : Set ℕ) (fun i j => (f i).Coprime (f j)) := by
    intro i hi j hj ne
    have := mem_range.mp hi
    have := mem_range.mp hj
    interval_cases i <;> interval_cases j <;> first
      | exact pn | exact pn.symm | exact pq | exact pq.symm | exact tq | exact tq.symm | omega
  have pos : ∀ i, 0 < f i := by
    intro i
    have := hq.pos
    unfold f
    split_ifs <;> omega
  let shift (i : ℕ) := if i=1 then 1+a else i
  let rem := fun i => f i - (u m + shift i) % f i
  have nz : ∀ i ∈ range 3, f i ≠ 0 := fun i _ => (pos i).ne'
  let r := Nat.chineseRemainderOfFinset rem f (range 3) nz pair
  have small : r.val < ∏ i ∈ range 3, f i :=
    Nat.chineseRemainderOfFinset_lt_prod rem f nz pair
  let t := u m + r.val
  have div (i : ℕ) (hi : i < 3) : f i ∣ t+shift i := by
    have eq := (r.property i (mem_range.mpr hi)).add
      (show u m+shift i ≡ (u m+shift i)%f i [MOD f i] by simp [Nat.ModEq])
    change r.val + _ ≡ f i - _ + _ [MOD f i] at eq
    rw [Nat.sub_add_cancel (Nat.mod_lt _ (pos i)).le,
      show r.val + (u m+shift i) = t+shift i by unfold t; omega] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have ts : t < u m + 3*p*q := Nat.add_lt_add_left
    (by simpa [prod_range_succ,f] using small) _
  have un : t+1+3*p < u (Nat.find reached) := lt_of_lt_of_le (by unfold S; omega) gain
  exact ⟨t, Nat.find reached, mn, Nat.le_add_right _ _,ts,un,
    by simpa [f,shift] using div 0 (by decide),
    by rw [add_assoc]; exact div 1 (by decide),div 2 (by decide),
    fun l hl => keep l (mem_Icc.mp hl).1 (mem_Icc.mp hl).2⟩

theorem wall (hb : ∀ i, 0 < b i) (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) :
    ∀ᶠ m in atTop, ∀ p q a : ℕ, 1 < p → q.Prime → Nat.Coprime 3 p → q ≠ 3 → p < q →
      m ≤ q^2 → q ∣ v m →
      ∃ t n, m ≤ n ∧ u m ≤ t ∧ t < u m + 3*p*q ∧ t+1 < u n ∧
        3 ∣ t ∧ p ∣ t+1+a ∧ q ∣ t+2 ∧ ∀ l ∈ Icc m n, q ∣ v l := by
  filter_upwards [highWall h hb cap] with m test
  intro p q a hp hq pn qn lt size qd
  obtain ⟨t,n,mn,mt,ts,un,rest⟩ := test p q a hp hq pn qn lt size qd
  exact ⟨t,n,mn,mt,ts,by omega,rest⟩

theorem ordered (hb : ∀ i, 0 < b i) (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) :
    ∀ᶠ m in atTop, ∀ p q a : ℕ, 1 < p → q.Prime → Nat.Coprime 3 p → q ≠ 3 → p < q →
      m ≤ q^2 → q ∣ v m →
      ∃ j ≥ m, p ∣ u j + a ∧ (∀ i ∈ Icc m j, q ∣ v i) ∧
        ∀ i ∈ Ico m j, u i < u m + 3*p*q := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 cap
  filter_upwards [eventually_ge_atTop N, wall h hb cap] with m hm test
  intro p q a hp hq pn qn lt size qd
  obtain ⟨t,n,mn,mt,ts,un,d0,d1,d2,keep⟩ := test p q a hp hq pn qn lt size qd
  classical
  have passed : ∃ j, m ≤ j ∧ t < u j := ⟨n,mn,by omega⟩
  let j := Nat.find passed
  obtain ⟨mj,cross⟩ := Nat.find_spec passed
  have jn : j ≤ n := Nat.find_min' passed ⟨mn,by omega⟩
  refine ⟨j,mj,?_,fun l hl => keep l (mem_Icc.mpr
    ⟨(mem_Icc.mp hl).1,((mem_Icc.mp hl).2.trans jn)⟩),?_⟩
  swap
  ·
    intro l hl
    have le : u l ≤ t := le_of_not_gt fun gt =>
      Nat.find_min passed (mem_Ico.mp hl).2 ⟨(mem_Ico.mp hl).1,gt⟩
    exact le.trans_lt ts
  change t < u j at cross
  have strict : m < j := lt_of_le_of_ne mj (by intro eq; rw [← eq] at cross; omega)
  have prev : u (j-1) ≤ t := le_of_not_gt fun gt =>
    Nat.find_min passed (show j-1 < j by omega) ⟨by omega,gt⟩
  have step := hN (j-1) (by omega)
  have cop := OddCrossing263.adjacent h (j-1)
  rw [Nat.sub_add_cancel (by omega)] at step cop
  have bad : u j ≠ t+2 := fun e => hq.not_dvd_one
    ((h.data j).1 ▸ Nat.dvd_gcd (e.symm ▸ d2 : q ∣ u j) (keep j (mem_Icc.mpr ⟨mj,jn⟩)))
  have top : ¬ t+3 ≤ u j := fun ge =>
    ShortBlock263.basic (P := 3) (by decide) (dvd_refl 3) t (by simpa) _ _ prev ge step cop
  rw [show u j = t+1 by omega]
  exact d1

theorem recurrent (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (cap : ∀ᶠ i in atTop, u (i+1) ≤ u i+3) {p : ℕ} (hp : 1 < p) (pn : Nat.Coprime 3 p) (a : ℕ)
    (N : ℕ) : ∃ j ≥ N, p ∣ u j + a := by
  let B := N+p+4
  obtain ⟨m,⟨test,card⟩,big⟩ := ((ordered h hb cap |>.and (Support263.active h hb large 3)).and
    (eventually_ge_atTop (4*B))).exists
  have ex : ∃ q ∈ (v m).primeFactors, m ≤ 2*q := by
    by_contra! no
    have sub : (v m).primeFactors ⊆ range ((m+1)/2) :=
      fun q hq => mem_range.mpr (by have := no q hq; omega)
    have z := card_le_card sub
    rw [card_range] at z
    omega
  obtain ⟨q,hq,l⟩ := ex
  unfold B at big
  obtain ⟨j,mj,d,_⟩ := test p q a hp (Nat.prime_of_mem_primeFactors hq) pn
    (by omega) (by omega) (by nlinarith) (Nat.dvd_of_mem_primeFactors hq)
  exact ⟨j,by omega,d⟩

#print axioms highWall
#print axioms wall
#print axioms ordered
#print axioms recurrent
end Turnover263
