import OriginGrowth

/-! The integer sequence at the fixed origin itself satisfies the seed conditions. -/
namespace OriginPath263
open Filter Topology ReducedSeries263 Orbit263 CurveInput263 OriginSignal263
open Triples263 Seed263 Expansion263

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include o hb

theorem pos (i : ℕ) : 0 < X i := by
  have v : 0 < scaledPrefix b i := div_pos
    (by exact_mod_cast Finset.prod_pos fun i _ => hb i) (by exact_mod_cast hb i)
  have w : 0 < (X i:ℝ) := by
    rw [o.approx]
    exact add_pos (mul_pos o.qp v) (o.rp i)
  exact_mod_cast w

include lim

theorem ratioLimit : Tendsto (fun i => (X (i+1):ℝ)/X i) atTop (𝓝 1) := by
  have inv : Tendsto (fun i => (b i:ℝ)/A i) atTop (𝓝 1) := by
    simpa [Pi.inv_def,inv_div] using lim.inv₀ one_ne_zero
  have t : Tendsto (quotient b) atTop (𝓝 1) := by
    have e := (inv.pow 2).mul (lim.comp (tendsto_add_atTop_nat 1))
    norm_num at e
    apply e.congr'
    filter_upwards with i
    unfold quotient
    rw [square]
    have := ap i
    have u := hb (i+1)
    field_simp
  have z (f : ℕ → ℝ) (p : ∀ i, 0 < f i) (l : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun i => f i/X i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    · exact fun i => div_nonneg (p i).le (by positivity)
    · intro i
      have u : (1:ℝ) ≤ (X i:ℝ) := by exact_mod_cast (show 1 ≤ X i from pos o hb i)
      exact div_le_self (p i).le u
  have a := z R o.rp o.zero
  have c := z (fun i => R (i+1)) (fun i => o.rp _) (o.zero.comp (tendsto_add_atTop_nat 1))
  have h := ((((tendsto_const_nhds (x := (1:ℝ))).sub a).mul t).add c)
  norm_num at h
  apply h.congr'
  filter_upwards with i
  have xp := pos o hb i
  rw [o.approx (i+1),OriginSignal263.step hb]
  field_simp
  linear_combination quotient b i * o.approx i

theorem seed : ∃ n, path b X n := by
  have xp := pos o hb
  have ratio := ratioLimit o hb lim
  have inv : Tendsto (fun i => (b i : ℝ) / A i) atTop (𝓝 1) := by
    simpa [Pi.inv_def, inv_div] using lim.inv₀ one_ne_zero
  have cap := Sparse263.subexp X xp ratio 2 (by norm_num)
  have base : ∀ᶠ i in atTop, band b i ∧ 7*X i ≤ 8*X (i+1) ∧ 8*X (i+1) ≤ 9*X i := by
    have l : (7:ℝ)/8 < 1 := by norm_num
    have r : (1:ℝ) < 9/8 := by norm_num
    filter_upwards [inv.eventually (lt_mem_nhds l),inv.eventually (gt_mem_nhds r),
      ratio.eventually (lt_mem_nhds l),ratio.eventually (gt_mem_nhds r)] with i f g j h
    have p : 0 < (X i:ℝ) := by exact_mod_cast xp _
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · linarith [(lt_div_iff₀ (ap i)).mp f]
    · linarith [(div_lt_iff₀ (ap i)).mp g]
    · exact_mod_cast (show 7*(X i:ℝ) ≤ 8*X (i+1) by linarith [(lt_div_iff₀ p).mp j])
    · exact_mod_cast (show 8*(X (i+1):ℝ) ≤ 9*X i by linarith [(div_lt_iff₀ p).mp h])
  have pairs : ∀ᶠ i in atTop, pair (b i) (b (i+1)) (X i) (X (i+1)) (X (i+2)) := by
    filter_upwards [base,(tendsto_add_atTop_nat 1).eventually base,cap,eventually_ge_atTop 3]
      with i a c l hi
    have huge : 16*2^i < (2:ℕ)^2^i := by
      rw [show 16 = (2:ℕ)^4 by decide,← pow_add]
      apply Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      clear * - hi
      induction i,hi using Nat.le_induction with
      | base => decide
      | succ i li ih => rw [pow_succ]; omega
    have u : (16:ℝ)*2^i < A i := by unfold A; exact_mod_cast huge
    have r : 8*X (i+2) ≤ 9*X (i+1) := c.2.2
    exact ⟨xp _,xp _,by exact_mod_cast (show 2*(X (i+1):ℝ) < b i by linarith [a.1.1]),
      xp _,by have := xp (i+1); omega,(o.edge i).symm⟩
  obtain ⟨n,l⟩ := eventually_atTop.1 (base.and (pairs.and cap))
  have ne (i : ℕ) (ni : n ≤ i) : X (i+1) ≠ X i := by
    intro eq
    have same (j : ℕ) (hj : i ≤ j) : X (j+1) = X j := by
      induction j,hj using Nat.le_induction with
      | base => exact eq
      | succ j hj ih =>
        have p := (l j (by omega)).2.1
        have dvd := SignedSeed263.row p
        rw [← ih, Nat.gcd_self] at dvd
        obtain ⟨m,e⟩ := dvd
        have t := p.2.2.2.2.1
        rw [e,mul_comm 2] at t
        have k := Nat.lt_of_mul_lt_mul_left t
        have v := xp (j+2)
        rw [e] at v
        have := Nat.pos_of_mul_pos_left v
        rw [e,show m = 1 by omega,mul_one]
    obtain ⟨j,hj,big⟩ := o.jump 0 i
    simp [same j hj] at big
  refine ⟨n+1,fun k => ⟨⟨fun i a _ => (l i (by omega)).1.1,
    fun i a _ => (l i (by omega)).2.1⟩,?_,?_,fun i a _ =>
      ⟨ne i (by omega),(l i (by omega)).1.2⟩⟩⟩
  · have u : X (n+1) ≤ 2^n := by exact_mod_cast (l n le_rfl).2.2.le
    rw [pow_succ]
    omega
  · exact_mod_cast (l (n+1) (by omega)).2.2.le

#print axioms pos
#print axioms ratioLimit
#print axioms seed
end OriginPath263
