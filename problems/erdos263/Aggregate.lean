import ClearanceCost

/-! Running common divisor of the denominators. A factor that disappears
and returns still counts as a loss. -/
namespace Aggregate263
open Filter Finset Joint263 Budget263 Topology

def common (v : ℕ → ℕ) (m n : ℕ) := (Icc m n).gcd v
def lost (v : ℕ → ℕ) (m n : ℕ) := v m / common v m n
def overlap (v b : ℕ → ℕ) (m i : ℕ) := Nat.gcd (common v m i) (b i)
def hit (v u : ℕ → ℕ) (m n : ℕ) := Nat.gcd (v m) (∏ j ∈ Icc m n, u j)

lemma commonDvd {v : ℕ → ℕ} {m n i : ℕ} (mi : m ≤ i) (in' : i ≤ n) :
    common v m n ∣ v i := gcd_dvd (mem_Icc.mpr ⟨mi,in'⟩)

lemma commonNext (v : ℕ → ℕ) {m n : ℕ} (mn : m ≤ n) :
    common v m (n+1) = Nat.gcd (common v m n) (v (n+1)) := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (dvd_gcd_iff.mpr fun i hi => ?_) (commonDvd (by omega) le_rfl)
    exact commonDvd (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (by omega))
  apply dvd_gcd_iff.mpr
  intro i hi
  obtain ⟨mi,il⟩ := mem_Icc.mp hi
  rcases Nat.eq_or_lt_of_le il with rfl | l
  · exact Nat.gcd_dvd_right _ _
  exact (Nat.gcd_dvd_left _ _).trans (commonDvd mi (by omega))

/-- Charge the full shared part of the input as well as the actual loss. -/
lemma localPrice {a b u v g w z : ℕ} (av : a ∣ v) (vp : 0 < v)
    (cop : u.Coprime v) (wz : w.Coprime z) (num : b*u = v+g*w) (den : b*v = g*z) :
    a / Nat.gcd a z ∣ Nat.gcd a b ∧
    a / Nat.gcd a z * Nat.gcd a b ∣ g := by
  let c := Nat.gcd a z
  let d := a/c
  let t := z/c
  have cp : 0 < c := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos av vp)
  have dc : d*c = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a z)
  have tc : t*c = z := Nat.div_mul_cancel (Nat.gcd_dvd_right a z)
  have dt : d.Coprime t := Nat.coprime_div_gcd_div_gcd cp
  have da : d ∣ a := ⟨c,dc.symm⟩
  have e : b*d ∣ g*t := by
    apply Nat.dvd_of_mul_dvd_mul_right cp
    rw [mul_assoc,dc,mul_assoc,tc,← den]
    exact Nat.mul_dvd_mul_left _ av
  have dg := dt.dvd_of_dvd_mul_right ((dvd_mul_left d b).trans e)
  have dv := da.trans av
  have db := (cop.symm.coprime_dvd_left dv).dvd_of_dvd_mul_right
    (show d ∣ b*u by rw [num]; exact dvd_add dv (dvd_mul_of_dvd_left dg _))
  have kg : Nat.gcd a b ∣ g := by
    have x := (Nat.gcd_dvd_left a b).trans av
    have y := Nat.gcd_dvd_right a b
    have f : Nat.gcd a b ∣ g*w := (Nat.dvd_add_right x).mp (num ▸ dvd_mul_of_dvd_left y _)
    have zdiv : Nat.gcd a b ∣ g*z := den ▸ dvd_mul_of_dvd_left y _
    have := Nat.dvd_gcd f zdiv
    rwa [Nat.gcd_mul_left,show w.gcd z = 1 from wz,mul_one] at this
  refine ⟨Nat.dvd_gcd da db,?_⟩
  let k := Nat.gcd a b
  have kp : 0 < k := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos av vp)
  have f : d ∣ g/k*t := by
    apply Nat.dvd_of_mul_dvd_mul_left kp
    rw [← mul_assoc,Nat.mul_div_cancel' kg]
    exact (Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (dvd_refl d)).trans e
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd kg).mp (dt.dvd_of_dvd_mul_right f)

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem price {m n : ℕ} (mn : m ≤ n) :
    lost v m n ∣ ∏ i ∈ Ico m n, overlap v b m i ∧
    lost v m n * (∏ i ∈ Ico m n, overlap v b m i) ∣ ∏ i ∈ Ico m n, g i := by
  induction n,mn using Nat.le_induction with
  | base => simp [lost,common,Nat.div_self (h.data m).2.1]
  | succ n mn ih =>
    let d := common v m n / common v m (n+1)
    have step : lost v m (n+1) = lost v m n * d := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos
        (commonDvd le_rfl (show m ≤ n+1 by omega)) (h.data m).2.1)
      unfold lost
      rw [Nat.div_mul_cancel (commonDvd (v := v) (m := m) le_rfl (show m ≤ n+1 by omega)),mul_assoc,
        show d * common v m (n+1) = common v m n from Nat.div_mul_cancel
          (by rw [commonNext v mn]; exact Nat.gcd_dvd_left _ _),
        Nat.div_mul_cancel (commonDvd le_rfl mn)]
    have t : d ∣ overlap v b m n ∧ d * overlap v b m n ∣ g n := by
      unfold d overlap
      rw [commonNext v mn]
      exact localPrice (commonDvd mn le_rfl) (h.data n).2.1 (h.data n).1
        (h.data (n+1)).1 (h.move n).2.1 (h.move n).2.2
    rw [step,prod_Ico_succ_top mn,prod_Ico_succ_top mn]
    exact ⟨Nat.mul_dvd_mul ih.1 t.1,by rw [mul_mul_mul_comm]; exact Nat.mul_dvd_mul ih.2 t.2⟩

theorem square {m n : ℕ} (mn : m ≤ n) :
    lost v m n ^ 2 ∣ ∏ i ∈ Ico m n, g i := by
  obtain ⟨x,y⟩ := price h mn
  rw [sq]
  exact (Nat.mul_dvd_mul_left _ x).trans y

theorem encounter {m n : ℕ} (mn : m ≤ n) : hit v u m n ∣ lost v m n := by
  have cp : (common v m n).Coprime (∏ i ∈ Icc m n, u i) :=
    Nat.coprime_prod_right_iff.mpr fun i hi => (h.data i).1.symm.coprime_dvd_left
      (commonDvd (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  have eq : lost v m n * common v m n = v m := Nat.div_mul_cancel (commonDvd le_rfl mn)
  exact (cp.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right
    (show hit v u m n ∣ lost v m n * common v m n by rw [eq]; exact Nat.gcd_dvd_left _ _)

theorem cube (hb : ∀ i, 0 < b i) :
    ∀ᶠ m in atTop, ∀ n ≥ m, lost v m n ^ 3 ∣ ∏ i ∈ Ico m n, cost g b i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Finance263.square h hb)
  filter_upwards [eventually_ge_atTop N] with m nm n mn
  have t := square h mn
  have d : lost v m n ∣ ∏ i ∈ Ico m n, Density263.shared b i := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [← prod_pow]
    exact t.trans (prod_dvd_prod_of_dvd _ _ fun i hi => hN i (nm.trans (mem_Ico.mp hi).1))
  unfold cost
  rw [prod_mul_distrib,pow_succ]
  exact Nat.mul_dvd_mul t d

#print axioms localPrice
#print axioms price
#print axioms square
#print axioms encounter
#print axioms cube
end Aggregate263
