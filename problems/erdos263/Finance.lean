import FirstGain

/-! The LCM factor pays for reduced cancellation, including multiplicities. -/
namespace Finance263
open Filter Topology Finset Budget263 Density263 Joint263 RecordSeries263

def mult (u U : ℕ → ℕ) (i : ℕ) := U i / u i

lemma advance (b : ℕ → ℕ) (i : ℕ) :
    lcmB b (i+1) = Nat.lcm (lcmB b i) (b i) := by
  simp [lcmB,range_add_one,Finset.lcm_insert,Nat.lcm_comm]
  rfl

theorem stabilize (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (q : ℕ) (qp : 0 < q) :
    ∀ᶠ i in atTop, Nat.gcd (Nat.lcm q (lcmB b i)) (b i) = shared b i := by
  let d (i : ℕ) := Nat.gcd q (lcmB b i)
  have dp (i : ℕ) : 0 < d i := Nat.gcd_pos_of_pos_left _ qp
  have cap (i : ℕ) : d i ≤ q := Nat.le_of_dvd qp (Nat.gcd_dvd_left _ _)
  have mono : Monotone d := monotone_nat_of_le_succ (fun i => by
    apply Nat.le_of_dvd (dp _)
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [advance]
    exact (Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_left _ _))
  obtain ⟨m,_,low⟩ := late (fun i => q - d i) 0
  filter_upwards [eventually_ge_atTop m] with i hi
  have eq : d (i+1) = d i := by
    have a : q - d m ≤ q - d (i+1) := low (i+1) (by omega)
    have := cap (i+1)
    have := mono hi
    have : d i ≤ d (i+1) := mono (Nat.le_succ i)
    have := cap m
    omega
  let C (i : ℕ) := Nat.lcm q (lcmB b i)
  have c (j : ℕ) : d j*C j = q*lcmB b j := Nat.gcd_mul_lcm _ _
  have pc : 0 < C (i+1) := Nat.lcm_pos qp (Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne')))
  have step : Nat.gcd (C i) (b i)*C (i+1) = C i*b i := by
    have w : C (i+1) = Nat.lcm (C i) (b i) := by
      unfold C
      rw [advance,Nat.lcm_assoc]
    rw [w,Nat.gcd_mul_lcm]
  have base : shared b i*lcmB b (i+1) = lcmB b i*b i := by
    rw [advance]; exact Nat.gcd_mul_lcm _ _
  apply Nat.eq_of_mul_eq_mul_right pc
  change Nat.gcd (C i) (b i)*C (i+1) = _
  rw [step]
  apply Nat.eq_of_mul_eq_mul_left (dp i)
  have ce := c (i+1)
  rw [eq] at ce
  rw [← mul_assoc,c,mul_left_comm (d i),ce,← mul_assoc (shared b i),mul_comm (shared b i) q,
    mul_assoc q,mul_assoc q (shared b i),base]

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem square (hb : ∀ i, 0 < b i) :
    ∀ᶠ i in atTop, g i ∣ shared b i ^ 2 := by
  filter_upwards [stabilize b hb (v 0) (h.data 0).2.1] with i eq
  have vd : v i ∣ Nat.lcm (v 0) (lcmB b i) := by
    apply (Cumulative263.prefixDiv b u v g i (fun j => (h.data j).1)
      (fun j => (h.move j).2.1) (fun j => (h.move j).2.2) (fun j => (h.move j).1)).trans
    apply Finset.lcm_dvd
    rintro (_|j) hj
    · exact Nat.dvd_lcm_left _ _
    · exact (Finset.dvd_lcm (f := b) (mem_range.mpr
        (Nat.lt_of_succ_lt_succ (mem_range.mp hj)))).trans (Nat.dvd_lcm_right _ _)
  obtain ⟨_,e,f⟩ := h.move i
  have can := Reduced263.cancel (h.data i).1 (h.data (i+1)).1 e f
  let d := Nat.gcd (g i*u (i+1)) (b i)
  have dv : d ∣ v i := (Nat.dvd_add_left (show d ∣ g i*u (i+1) from Nat.gcd_dvd_left _ _)).mp
    (e ▸ dvd_mul_of_dvd_left (show d ∣ b i from Nat.gcd_dvd_right _ _) _)
  have df : d ∣ shared b i := eq ▸ Nat.dvd_gcd (dv.trans vd) (Nat.gcd_dvd_right _ _)
  have gd : g i ∣ d^2 := by
    rw [← can]
    exact gcd_pow_right_dvd_pow_gcd (a := g i*u (i+1)) (b := b i) (k := 2)
  exact gd.trans (pow_dvd_pow_of_dvd df 2)

theorem multiple (i : ℕ) : U i = mult u U i * u i := by
  obtain ⟨q,_,scale⟩ := h.scale
  have z : U i*v i = q*lcmB b i*u i := by
    have zz : (U i:ℝ)*v i = q*(lcmB b i:ℝ)*u i := by
      rw [scale,(h.data i).2.2]; ring
    exact_mod_cast zz
  exact (Nat.div_mul_cancel ((h.data i).1.dvd_of_dvd_mul_right
    (show u i ∣ U i*v i by rw [z]; exact dvd_mul_left _ _))).symm

theorem update (i : ℕ) :
    mult u U (i+1)*shared b i = mult u U i*g i := by
  have e := h.flow.step i
  rw [cost,height,height,multiple h (i+1),multiple h i] at e
  push_cast at e
  have up : (0:ℝ) < u (i+1) := by
    exact_mod_cast Nat.pos_of_mul_pos_right (show 0 < u (i+1)*U (i+1) from h.flow.hp _)
  have gp : (0:ℝ) < g i := by exact_mod_cast (h.move i).1
  suffices (mult u U (i+1):ℝ)*shared b i = mult u U i*(g i:ℝ) by exact_mod_cast this
  apply mul_right_cancel₀ (mul_pos gp (pow_pos up 2)).ne'
  have r := congrArg (fun z : ℝ => z^2) (h.ru i)
  linear_combination e - (mult u U i:ℝ)*r

def dual (u U : ℕ → ℕ) (i : ℕ) := mult u U i ^ 2 * u i
def residual (b g : ℕ → ℕ) (i : ℕ) := shared b i ^ 2 / g i

theorem dualStep (hb : ∀ i, 0 < b i) :
    ∀ᶠ i in atTop, 0 < residual b g i ∧
      (residual b g i:ℝ)*dual u U (i+1) = rate b i * dual u U i := by
  filter_upwards [square h hb] with i hi
  have sp : 0 < shared b i := Nat.gcd_pos_of_pos_right _ (hb i)
  have e : residual b g i * g i = shared b i ^ 2 := Nat.div_mul_cancel hi
  have f : residual b g i * mult u U (i+1)^2 = mult u U i^2*g i := by
    apply Nat.eq_of_mul_eq_mul_right (h.move i).1
    rw [mul_right_comm,e,← mul_pow,mul_comm (shared b i),update h,mul_pow]
    ring
  refine ⟨Nat.pos_of_mul_pos_right (show 0 < residual b g i * g i by rw [e]; positivity),?_⟩
  have w : (residual b g i:ℝ) * (mult u U (i+1):ℝ)^2 = (mult u U i:ℝ)^2*g i := by
    exact_mod_cast f
  unfold dual
  push_cast
  rw [← mul_assoc,w,mul_assoc,h.ru]
  ring

theorem accumulated (hb : ∀ i, 0 < b i) :
    ∀ᶠ m in atTop, ∀ n ≥ m,
      mult u U n^2 * (∏ i ∈ Ico m n, residual b g i) =
      mult u U m^2 * (∏ i ∈ Ico m n, g i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (square h hb)
  filter_upwards [eventually_ge_atTop N] with m hm
  intro n mn
  induction n, mn using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    have e : residual b g n * g n = shared b n ^ 2 := Nat.div_mul_cancel (hN n (hm.trans le))
    have f : mult u U (n+1)^2 * residual b g n = mult u U n^2*g n := by
      apply Nat.eq_of_mul_eq_mul_right (h.move n).1
      rw [mul_assoc,e,← mul_pow,update h,mul_pow]
      ring
    rw [prod_Ico_succ_top le,prod_Ico_succ_top le,mul_comm _ (residual b g n),
      ← mul_assoc,f,mul_right_comm,ih,mul_assoc]

#print axioms stabilize
#print axioms square
#print axioms multiple
#print axioms update
#print axioms dualStep
#print axioms accumulated
end Finance263
