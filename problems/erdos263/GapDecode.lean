import SignedDivision
import PrefixTrap

/-! Recover the signed carry and the outgoing unreduced numerator using only
two consecutive inputs. All tests are over integers. -/
namespace GapDecode263
open Filter Topology Finset Joint263 ReducedSeries263 SignedDivision263 SylvesterBridge263

structure Code where
  c : ℤ
  m : ℕ

def Code.rest (s : Code) (b : ℕ → ℕ) (i : ℕ) :=
  (b i:ℤ)^2*s.c - gap b i*s.m

structure Hit (b : ℕ → ℕ) (i : ℕ) (s : Code) : Prop where
  big : 2*2^i < b i
  pos : 0 < s.m
  cap : s.m < 2^i
  cop : s.c.natAbs.Coprime s.m
  ne : s.c ≠ 0
  centered : 2*|s.c| < s.m
  close : 2*|s.rest b i| < s.m

def link (b : ℕ → ℕ) (i : ℕ) (s t : Code) : Prop :=
  s.rest b i * ((t.m:ℤ)-t.c) = (s.m:ℤ)*t.c

variable {b u v g U : ℕ → ℕ} {i : ℕ} {s t : Code}

theorem unique (h : Hit b i s) (j : Hit b i t) : s = t := by
  have sm : (0:ℤ) < s.m := by exact_mod_cast h.pos
  have tm : (0:ℤ) < t.m := by exact_mod_cast j.pos
  have bd : (s.m:ℤ)*t.m < (b i:ℤ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt (show s.m < b i by have := h.cap; have := h.big; omega)
      (show t.m < b i by have := j.cap; have := j.big; omega)
  have det : s.c*(t.m:ℤ) = t.c*(s.m:ℤ) := by
    have eq : (b i:ℤ)^2*(s.c*t.m-t.c*s.m) = s.rest b i*t.m-t.rest b i*s.m := by
      unfold Code.rest; ring
    by_contra no
    have large : 1 ≤ |s.c*(t.m:ℤ)-t.c*s.m| := by
      have := abs_pos.mpr (sub_ne_zero.mpr no); omega
    have a := mul_le_mul_of_nonneg_left large (sq_nonneg (b i:ℤ))
    rw [mul_one,← abs_of_nonneg (sq_nonneg (b i:ℤ)),← abs_mul,eq] at a
    have w := a.trans (abs_sub _ _)
    rw [abs_mul,abs_mul _ (s.m:ℤ),abs_of_pos tm,abs_of_pos sm,
      abs_of_nonneg (sq_nonneg (b i:ℤ))] at w
    linarith [mul_lt_mul_of_pos_right h.close tm,mul_lt_mul_of_pos_right j.close sm]
  have rat : (s.c:ℚ)/(s.m:ℤ) = (t.c:ℚ)/(t.m:ℤ) := by
    apply (div_eq_div_iff (by exact_mod_cast sm.ne') (by exact_mod_cast tm.ne')).mpr
    exact_mod_cast det
  obtain ⟨c,m⟩ := Rat.div_int_inj sm tm (by simpa using h.cop) (by simpa using j.cop) rat
  cases s; cases t
  simp_all only [Int.ofNat_inj]

theorem nonzero (h : Hit b i s) : gap b i ≠ 0 := by
  intro eq
  have w := h.close
  unfold Code.rest at w
  rw [eq,zero_mul,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg _)] at w
  have big : (s.m:ℤ) < b i := by
    exact_mod_cast (show s.m < b i by have := h.cap; have := h.big; omega)
  have l : 1 ≤ |s.c| := by have := abs_pos.mpr h.ne; omega
  nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg (b i:ℤ))]

theorem convergent (h : Hit b i s) :
    ∃ n, (s.c:ℚ)/s.m = Real.convergent ((gap b i:ℝ)/(b i:ℝ)^2) n := by
  have mp : (0:ℝ) < s.m := by exact_mod_cast h.pos
  have bp : (2:ℝ)*s.m < b i := by
    exact_mod_cast (show 2*s.m < b i by have := h.cap; have := h.big; omega)
  have bp' : (0:ℝ) < b i := by linarith
  have den : ((s.c:ℚ)/s.m).den = s.m := by
    have e := Rat.den_div_eq_of_coprime (a := s.c) (b := (s.m:ℤ))
      (by exact_mod_cast h.pos) (by simpa using h.cop)
    simpa using e
  apply Real.exists_rat_eq_convergent
  rw [den,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,abs_sub_comm,div_sub_div _ _ mp.ne'
    (pow_ne_zero 2 bp'.ne'),abs_div,abs_of_pos (show (0:ℝ) < s.m*(b i:ℝ)^2 by positivity)]
  have l := h.close
  unfold Code.rest at l
  have r : 2*|(b i:ℝ)^2*s.c-(gap b i:ℝ)*s.m| < s.m := by exact_mod_cast l
  rw [mul_comm (s.c:ℝ),mul_comm (s.m:ℝ) (gap b i:ℝ)]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [mul_lt_mul_of_pos_right r (sq_pos_of_pos mp),
    mul_lt_mul_of_pos_right (show (s.m:ℝ)^2 < (b i:ℝ)^2 by nlinarith) mp]

def actual (u g : ℕ → ℕ) (i : ℕ) : Code := ⟨carryInt u g i,g i*u (i+1)⟩

variable (o : Orbit b u v g U)
include o

theorem primitive (i : ℕ) : (carryInt u g i).natAbs.Coprime (g i*u (i+1)) := by
  let m := g i*u (i+1)
  let d := (carryInt u g i).natAbs.gcd m
  have dm : d ∣ m := Nat.gcd_dvd_right _ _
  have dc : (d:ℤ) ∣ carryInt u g i := Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using (show d ∣ (carryInt u g i).natAbs from Nat.gcd_dvd_left _ _))
  have du : d ∣ u i := by
    have e : (d:ℤ) ∣ (m:ℤ)-carryInt u g i := dvd_sub (by exact_mod_cast dm) dc
    unfold m carryInt at e
    rw [Nat.cast_mul,sub_sub_cancel] at e
    exact_mod_cast e
  have dv : d ∣ v i := (Nat.dvd_add_left dm).mp (by
    change d ∣ v i + g i*u (i+1)
    rw [← (o.move i).2.1]
    exact dvd_mul_of_dvd_right du _)
  have h := Nat.dvd_gcd du dv
  rw [(o.data i).1.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one h

theorem residual (i : ℕ) :
    (actual u g i).rest b i = (g i:ℤ)*carryInt u g (i+1) := by
  have e : (g i:ℤ)*coef b g i = (b i:ℤ)^2 := by exact_mod_cast (coefficient o i).1
  simp only [Code.rest,actual,Nat.cast_mul]
  linear_combination (g i:ℤ)*reduced o i - carryInt u g i*e

theorem linked (i : ℕ) : link b i (actual u g i) (actual u g (i+1)) := by
  unfold link
  rw [residual o]
  simp only [actual,carryInt,Nat.cast_mul]
  ring

theorem recover (i : ℕ) :
    let a := actual u g i
    (a.m:ℤ)-a.c = u i ∧ (b i:ℤ)*((a.m:ℤ)-a.c)-a.m = v i ∧
    a.m.gcd (b i^2) = g i ∧ a.m/g i = u (i+1) ∧
    a.rest b i / g i = carryInt u g (i+1) := by
  have e : (b i:ℤ)*u i = v i+(g i:ℤ)*u (i+1) := by exact_mod_cast (o.move i).2.1
  refine ⟨by simp [actual,carryInt],by simp [actual,carryInt,e],
    Reduced263.cancel (o.data i).1 (o.data (i+1)).1 (o.move i).2.1 (o.move i).2.2,
    Nat.mul_div_cancel_left _ (o.move i).1,?_⟩
  rw [residual o,Int.mul_ediv_cancel_left _ (by exact_mod_cast (o.move i).1.ne')]

theorem tight : ∀ᶠ i in atTop, 4*|carryInt u g i| < u i := by
  filter_upwards [Metric.tendsto_nhds.mp o.limit (1/4) (by norm_num)] with i near
  rw [Real.dist_eq] at near
  have up : (0:ℝ) < u i := by exact_mod_cast SylvesterBridge263.pos o i
  have e : (carryInt u g i:ℝ) = (rate b i-1)*u i := by
    unfold carryInt; push_cast; rw [o.ru]; ring
  have goal : (4:ℝ)*|(carryInt u g i:ℝ)| < u i := by
    rw [e,abs_mul,abs_of_pos up]
    linarith [mul_lt_mul_of_pos_right near up]
  exact_mod_cast goal

theorem hits (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, Hit b i (actual u g i) := by
  filter_upwards [PrefixTrap263.dominate hb lim 2,Horizon263.prefixSmall o 1,
    tight o,(tendsto_add_atTop_nat 1).eventually (tight o),
    o.escape.eventually (eventually_gt_atTop 1)] with i big cap lo hi up
  rw [pow_one,prod_range_succ,mul_assoc] at cap
  have mp := Nat.mul_pos (o.move i).1 (SylvesterBridge263.pos o (i+1))
  have m := (Nat.le_mul_of_pos_left _ (show 0 < ∏ j ∈ range i, g j from
    prod_pos fun j _ => (o.move j).1)).trans_lt cap
  refine ⟨big,mp,m,primitive o i,?_,?_,?_⟩
  · intro no
    have e : carryInt u g i = 0 := no
    have p := primitive o i
    rw [e,Int.natAbs_zero,Nat.coprime_zero_left] at p
    unfold carryInt at e
    rw [← Nat.cast_mul] at e
    omega
  · change 2*|carryInt u g i| < ((g i*u (i+1):ℕ):ℤ)
    have r := (recover o i).1
    change ((g i*u (i+1):ℕ):ℤ)-carryInt u g i = u i at r
    have := neg_le_abs (carryInt u g i)
    omega
  rw [residual o,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  change 2*((g i:ℤ)*|carryInt u g (i+1)|) < ((g i*u (i+1):ℕ):ℤ)
  rw [Nat.cast_mul,mul_left_comm]
  exact mul_lt_mul_of_pos_left (by omega) (by exact_mod_cast (o.move i).1)

#print axioms unique
#print axioms nonzero
#print axioms convergent
#print axioms primitive
#print axioms residual
#print axioms linked
#print axioms recover
#print axioms tight
#print axioms hits
end GapDecode263
