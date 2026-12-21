import PrefixScale

/-! Any common divisor of the reduced prefix denominator and the centered input
must fit inside a nonzero signed displacement. -/
namespace CenterDivisor263
open Filter Topology Joint263 PrefixScale263 ReducedSeries263

def common (b : ℕ → ℕ) (i : ℕ) := Nat.gcd (b i-1) (D b i)

theorem gap {d x y : ℕ} (a : d ∣ x) (c : d ∣ y) (ne : x ≠ y) :
    (d:ℝ) ≤ |(x:ℝ)-y| := by
  rcases lt_or_gt_of_ne ne with l|l
  · have t := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub c a)
    have h : (d:ℝ)+x ≤ y := by exact_mod_cast (show d+x ≤ y by omega)
    linarith [neg_le_abs ((x:ℝ)-y)]
  have t := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub a c)
  have h : (d:ℝ)+y ≤ x := by exact_mod_cast (show d+y ≤ x by omega)
  linarith [le_abs_self ((x:ℝ)-y)]

variable {b u v g U : ℕ → ℕ} (hb : ∀ i, 0 < b i) (o : Orbit b u v g U)
include hb o

theorem charge (i : ℕ) (big : 1 < u i) :
    (common b i:ℝ) ≤ |rate b i-1| * Z b (u 0) (v 0) i := by
  let h := H b (u 0) (v 0) i
  let z := Z b (u 0) (v 0) i
  obtain ⟨_,hu,hv,_⟩ := normalize hb o i
  have hp : 0 < h := Nat.pos_of_mul_pos_right (show 0 < h*v i by
    rw [show h*v i = _ from hv]; exact Nat.mul_pos (o.data 0).2.1 (reduced hb i).1)
  have ne : (b i-1)*z ≠ v 0*D b i := by
    intro eq
    change (b i-1)*Z b (u 0) (v 0) i = _ at eq
    rw [← hu,← hv,mul_left_comm] at eq
    have d : u i ∣ v i := ⟨b i-1,by
      rw [mul_comm]; exact (Nat.eq_of_mul_eq_mul_left hp eq).symm⟩
    have t : u i ∣ 1 := (o.data i).1 ▸ Nat.dvd_gcd (dvd_refl _) d
    exact big.ne (Nat.eq_one_of_dvd_one t).symm
  have t := gap (d := common b i) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) z)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) (v 0)) ne
  have step : (b i:ℝ)*u i = v i + (g i:ℝ)*u (i+1) := by exact_mod_cast (o.move i).2.1
  rw [o.ru] at step
  apply t.trans
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Z b (u 0) (v 0) i)),← abs_mul]
  have e : (((b i-1)*z:ℕ):ℝ) - ((v 0*D b i:ℕ):ℝ) =
      (rate b i-1)*Z b (u 0) (v 0) i := by
    unfold z
    rw [← hu,← hv,Nat.cast_mul,Nat.cast_sub (hb i),Nat.cast_one,Nat.cast_mul,Nat.cast_mul]
    linear_combination (H b (u 0) (v 0) i:ℝ)*step
  exact le_of_eq (congrArg abs e)

theorem thin (largeB : ∀ᶠ i in atTop, 4 ≤ b i) (K : ℕ) :
    ∀ᶠ i in atTop, K*common b i*b i < D b i := by
  have qp : (0:ℝ) < v 0 := by exact_mod_cast (o.data 0).2.1
  have eps : 0 < 1 / (4*((K:ℝ)+1)*v 0) := by positivity
  filter_upwards [largeB,o.escape.eventually (eventually_gt_atTop 1),
    Metric.tendsto_nhds.mp o.limit _ eps,
    o.limit.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with i bi large small cap
  rw [Real.dist_eq] at small
  have hi := charge hb o i large
  let z := Z b (u 0) (v 0) i
  have zp : (0:ℝ) < z := by
    obtain ⟨_,hu,hv,_⟩ := normalize hb o i
    have hp := Nat.pos_of_mul_pos_right (show 0 < H b (u 0) (v 0) i*v i by
      rw [hv]; exact Nat.mul_pos (o.data 0).2.1 (reduced hb i).1)
    exact_mod_cast (show 0 < z by unfold z; rw [← hu]; exact Nat.mul_pos hp (by omega))
  have small' : (4:ℝ)*K*v 0*common b i < z := by
    have t := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp small) zp
    have w := mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ 4*((K:ℝ)+1)*v 0 by positivity)
    change (4:ℝ)*((K:ℝ)+1)*v 0*common b i ≤ _ * (|rate b i-1| * (z:ℝ)) at w
    linarith [mul_nonneg qp.le (Nat.cast_nonneg (α := ℝ) (common b i))]
  have e : (b i:ℝ)*z = (v 0:ℝ)*D b i + rate b i*z := by
    obtain ⟨_,hu,hv,_⟩ := normalize hb o i
    have a : (b i:ℝ)*u i = v i + (g i:ℝ)*u (i+1) := by exact_mod_cast (o.move i).2.1
    rw [o.ru] at a
    unfold z
    rw [← Nat.cast_mul (v 0) (D b i),← hv,← hu,Nat.cast_mul,Nat.cast_mul]
    linear_combination (H b (u 0) (v 0) i:ℝ)*a
  have q : (4:ℝ) ≤ b i := by exact_mod_cast bi
  have bp : (0:ℝ) < b i := by exact_mod_cast hb i
  have res : (K:ℝ)*common b i*b i < D b i := by
    apply lt_of_mul_lt_mul_left _ qp.le
    linarith [mul_lt_mul_of_pos_right small' bp,mul_lt_mul_of_pos_right cap zp,
      mul_le_mul_of_nonneg_right q zp.le]
  exact_mod_cast res

omit o in
theorem large (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) :
    Tendsto b atTop atTop := by
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  refine tendsto_atTop.2 fun C => ?_
  filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
    big.eventually (eventually_ge_atTop (2*(C:ℝ)))] with i l r
  have pb : (0:ℝ) < b i := by exact_mod_cast hb i
  exact_mod_cast (show (C:ℝ) ≤ b i by linarith [(div_lt_iff₀ pb).mp l])

omit o in
theorem irrational (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (K : ℕ) (often : ∃ᶠ i in atTop, D b i ≤ K*common b i*b i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,h⟩ := Joint263.necessary b hb lim rat
  exact often ((thin hb h ((large hb lim).eventually (eventually_ge_atTop 4)) K).mono
    fun _ e => e.not_ge)

#print axioms gap
#print axioms charge
#print axioms thin
#print axioms large
#print axioms irrational
end CenterDivisor263
