import PrefixTrap

/-! Uniformly identify all passing trial denominators up to a moving cutoff. -/
namespace PassSpectrum263
open Filter Finset Joint263 PrefixScale263 PrefixTrap263 ReducedSeries263 Topology
variable {b u v g U : ℕ → ℕ} {a q r i : ℕ}

theorem unique (bp : 0 < b i) (aq : a.Coprime q)
    (base : pass b q i) (num : guess b q i + q*P b i = a*D b i)
    (size : 2*q*r < b i) (hit : pass b r i) : q ∣ r := by
  obtain ⟨qr,_,_⟩ := base
  obtain ⟨rr,c,eq⟩ := hit
  have cap (s : ℕ) (large : b i ≤ s*D b i) : guess b s i*b i ≤ 2*s*D b i := by
    unfold guess
    rw [add_mul,one_mul,mul_assoc]
    have := Nat.div_mul_le_self (s*D b i) (b i)
    omega
  have dp : 0 < D b i := Nat.pos_of_mul_pos_left (bp.trans_le qr)
  have bound := Nat.mul_lt_mul_of_pos_right size dp
  have h : r*guess b q i < D b i := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (b i))
    nlinarith only [bound,Nat.mul_le_mul_left r (cap q qr)]
  have l : q*guess b r i < D b i := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (b i))
    nlinarith only [bound,Nat.mul_le_mul_left q (cap r rr)]
  have t : r*a = q*c := by
    have e : r*a*D b i + q*guess b r i = q*c*D b i + r*guess b q i := by
      linear_combination (norm := ring) q*eq - r*num
    rcases lt_trichotomy (r*a) (q*c) with low | same | high
    · nlinarith only [Nat.mul_le_mul_right (D b i) (Nat.succ_le_of_lt low),e,l,
        Nat.zero_le (r*guess b q i)]
    · exact same
    nlinarith only [Nat.mul_le_mul_right (D b i) (Nat.succ_le_of_lt high),e,h,
      Nat.zero_le (q*guess b r i)]
  exact aq.symm.dvd_of_dvd_mul_right (by rw [t]; exact dvd_mul_right _ _)

theorem multiple {z t m : ℕ} (size : b i ≤ q*D b i)
    (num : z + q*P b i = a*D b i) (step : b i*z = q*D b i + t)
    (tp : 0 < t) (mp : 0 < m) (small : m*t ≤ b i) : pass b (q*m) i := by
  have x : b i*(m*z) = q*m*D b i + m*t := by
    linear_combination (norm := ring) m*step
  have pos := Nat.mul_pos mp tp
  have nz : 0 < m*z := Nat.pos_of_mul_pos_left (show 0 < b i*(m*z) by omega)
  have eq : q*m*D b i/b i = m*z-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm,Nat.mul_sub,mul_one]; omega
    rw [Nat.sub_add_cancel nz,mul_comm (m*z)]
    omega
  have gg : guess b (q*m) i = m*z := by unfold guess; omega
  refine ⟨size.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ mp)),m*a,?_⟩
  rw [gg]
  linear_combination (norm := ring) m*num

theorem spectrum (hb : ∀ i, 0 < b i) (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (o : Orbit b u v g U) :
    ∀ᶠ i in atTop, ∀ r : ℕ, 0 < r → r*v 0*2^i ≤ b i →
      (pass b r i ↔ v 0 ∣ r) := by
  filter_upwards [recover hb lim o,Horizon263.prefixSmall o 1,eventually_ge_atTop 2]
    with i hr small big r rp size
  obtain ⟨num,hu,hv,_,_,div⟩ := normalize hb o i
  have qp := (o.data 0).2.1
  constructor
  · have t : 2*v 0*r < b i := by
      have l : 2 < 2^i := lt_of_lt_of_le (by decide : 2 < (2:ℕ)^2)
        (Nat.pow_le_pow_right (by decide) big)
      have := (Nat.mul_lt_mul_of_pos_left l (Nat.mul_pos rp qp)).trans_le size
      nlinarith
    exact unique (hb i) (o.data 0).1 hr.2 (by rw [hr.1]; exact num) t
  rintro ⟨m,rfl⟩
  have mp := Nat.pos_of_mul_pos_left rp
  let h := H b (u 0) (v 0) i
  have hp : 0 < h := Nat.pos_of_mul_pos_right (show 0 < h*v i by
    rw [show h*v i = _ from hv]; exact Nat.mul_pos qp (reduced hb i).1)
  have t : b i*Z b (u 0) (v 0) i = v 0*D b i + h*(g i*u (i+1)) := by
    unfold h
    rw [← hu,← hv,mul_left_comm,(o.move i).2.1,mul_add]
  have up : 0 < u (i+1) := Nat.pos_of_mul_pos_right
    (show 0 < u (i+1)*U (i+1) from o.flow.hp _)
  apply multiple hr.2.1 num t (Nat.mul_pos hp (Nat.mul_pos (o.move i).1 up)) mp
  rw [pow_one,prod_range_succ,mul_assoc] at small
  have low : 0 < ∏ j ∈ range i, g j := prod_pos fun j _ => (o.move j).1
  have bnd := Nat.mul_le_mul (Nat.le_of_dvd (pow_pos qp 2) div)
    ((Nat.le_mul_of_pos_left _ low).trans small.le)
  exact (Nat.mul_le_mul_left m bnd).trans (by
    rw [show m*(v 0^2*2^i) = v 0*m*v 0*2^i by ring]
    exact size)

#print axioms unique
#print axioms multiple
#print axioms spectrum
end PassSpectrum263

namespace PassSpectrum263
open PrefixScale263 PrefixTrap263 Finset

/-- Legendre's criterion compresses a search for small passing fractions. -/
theorem convergent {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) {a q i : ℕ}
    (qp : 0 < q) (aq : a.Coprime q) (size : 2*q < D b i)
    (num : guess b q i + q*P b i = a*D b i) :
    ∃ n, (a:ℚ)/q = Real.convergent (∑ j ∈ range (i+1), (1:ℝ)/b j) n := by
  have den : ((a:ℚ)/q).den = q := by
    have e := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := (q:ℤ))
      (by exact_mod_cast qp) (by simpa using aq)
    simpa using e
  apply Real.exists_rat_eq_convergent
  rw [den,sum_range_succ,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have dp : (0:ℝ) < D b i := by exact_mod_cast (reduced hb i).1
  have bp : (0:ℝ) < b i := by exact_mod_cast hb i
  have q0 : (0:ℝ) < q := by exact_mod_cast qp
  have eq : (guess b q i:ℝ)+q*(P b i:ℝ) = a*(D b i:ℝ) := by exact_mod_cast num
  rw [(reduced hb i).2.2] at eq
  have low : (q:ℝ)*D b i < (guess b q i:ℝ)*b i := by
    exact_mod_cast (show q*D b i < guess b q i*b i by
      unfold guess
      rw [add_mul,one_mul,mul_comm (q*D b i/b i)]
      have := Nat.mod_add_div (q*D b i) (b i)
      have := Nat.mod_lt (q*D b i) (hb i)
      omega)
  have hi : (guess b q i:ℝ)*b i ≤ q*(D b i:ℝ)+b i := by
    exact_mod_cast (show guess b q i*b i ≤ q*D b i+b i by
      unfold guess; rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have e : (∑ j ∈ range i, (1:ℝ)/b j) + 1/b i - a/(q:ℝ) =
      -(((guess b q i:ℝ)*b i-q*D b i)/(q*(D b i:ℝ)*b i)) := by
    field_simp
    linear_combination (b i:ℝ)*eq
  rw [e,abs_neg,abs_of_pos (div_pos (sub_pos.mpr low) (by positivity))]
  have s : 2*(q:ℝ) < D b i := by exact_mod_cast size
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr hi) (by positivity))
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_right s (show 0 < (q:ℝ)*b i by positivity)]

#print axioms convergent
end PassSpectrum263
