import Adaptive
import Finance

/-! At a future minimum of U, even a single LCM loss requires doubling.
The eventual square divisibility transfers this protection to u. -/
namespace NearDouble263
open Filter Topology Finset Budget263 Density263 Joint263 Finance263
variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem scaled (i : ℕ) : (shared b i:ℝ)*U (i+1) = rate b i * U i := by
  rw [multiple h (i+1),multiple h i,Nat.cast_mul,Nat.cast_mul,
    ← mul_assoc,mul_comm (shared b i:ℝ),← Nat.cast_mul,update h,Nat.cast_mul,
    mul_assoc,h.ru]
  ring

theorem crossing (hb : ∀ i, 0 < b i) {t R : ℝ} (one : 1 < t) (rp : 1 < R)
    (small : t*R < 2) :
    ∀ᶠ m in atTop, Low U m →
      ∃ n > m, t*u m < (u n:ℝ) ∧ (u n:ℝ) ≤ t*R*u m ∧
        (∀ j ∈ Ico m n, g j = 1 ∧ shared b j = 1) ∧
        ∀ j ∈ Icc m n, mult u U j = mult u U m := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((square h hb).and (h.limit.eventually (gt_mem_nhds rp)))
  filter_upwards [eventually_ge_atTop N] with m hm
  intro low
  have pos (i : ℕ) : 0 < U i :=
    Nat.pos_of_mul_pos_left (show 0 < u i*U i from h.flow.hp _)
  have mp : (0:ℝ) < U m := by exact_mod_cast pos m
  have existsN : ∃ n, m ≤ n ∧ t*U m < (U n:ℝ) := by
    obtain ⟨K,hK⟩ := exists_nat_gt (t*U m)
    obtain ⟨a,ha⟩ := eventually_atTop.1 (h.escU.eventually (eventually_ge_atTop K))
    exact ⟨max a m,le_max_right _ _,hK.trans_le (by exact_mod_cast ha _ (le_max_left a m))⟩
  let n := Nat.find existsN
  have reach : m ≤ n ∧ t*U m < (U n:ℝ) := Nat.find_spec existsN
  have mn : m < n := reach.1.lt_of_ne (by
    intro eq
    have := reach.2
    rw [← eq] at this
    nlinarith)
  have bound (j : ℕ) (hj : j ∈ Ico m n) :
      (shared b j:ℝ)*U (j+1) ≤ t*R*U m := by
    obtain ⟨mj,jn⟩ := mem_Ico.mp hj
    have le : (U j:ℝ) ≤ t*U m :=
      le_of_not_gt (fun z => Nat.find_min existsN jn ⟨mj,z⟩)
    rw [scaled h]
    calc
      _ ≤ R*(t*U m) := mul_le_mul (hN j (hm.trans mj)).2.le le
        (by positivity) (by linarith)
      _ = _ := by ring
  have clean (j : ℕ) (hj : j ∈ Ico m n) : g j = 1 ∧ shared b j = 1 := by
    have mj := (mem_Ico.mp hj).1
    have sp : 0 < shared b j := Nat.gcd_pos_of_pos_right _ (hb j)
    have f : shared b j = 1 := by
      by_contra no
      have l : (2:ℝ)*U m ≤ (shared b j:ℝ)*U (j+1) := by
        exact_mod_cast Nat.mul_le_mul (show 2 ≤ shared b j by omega) (low (j+1) (by omega))
      exact (mul_lt_mul_of_pos_right small mp).not_ge (l.trans (bound j hj))
    have d := (hN j (hm.trans mj)).1
    rw [f,one_pow] at d
    exact ⟨Nat.eq_one_of_dvd_one d,f⟩
  have same (j : ℕ) (hj : j ∈ Icc m n) : mult u U j = mult u U m := by
    obtain ⟨mj,jn⟩ := mem_Icc.mp hj
    clear hj
    induction j, mj using Nat.le_induction with
    | base => rfl
    | succ j mj ih =>
      have c := clean j (mem_Ico.mpr ⟨mj,jn⟩)
      have e := update h j
      rw [c.1,c.2,mul_one,mul_one] at e
      exact e.trans (ih (by omega))
  have top := bound (n-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [(clean (n-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2,Nat.cast_one,one_mul,
    Nat.sub_add_cancel (by omega)] at top
  have gt := reach.2
  have p := pos m
  rw [multiple h m] at p
  have d : (0:ℝ) < mult u U m := by exact_mod_cast Nat.pos_of_mul_pos_right p
  rw [multiple h m,multiple h n,same n (mem_Icc.mpr ⟨mn.le,le_rfl⟩),
    Nat.cast_mul,Nat.cast_mul] at gt top
  refine ⟨n,mn,?_,?_,clean,same⟩
  · apply lt_of_mul_lt_mul_left _ d.le
    rwa [mul_left_comm _ t]
  · apply le_of_mul_le_mul_left _ d
    rwa [mul_left_comm _ (t*R)]

#print axioms scaled
#print axioms crossing
end NearDouble263
