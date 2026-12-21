import ReturnGraph
import LiftGap

/-! Relate the denominator of a reduced partial sum to the reduced tail. -/
namespace PrefixScale263
open Finset Joint263 RecordSeries263 PrefixReturn263

def P (b : ℕ → ℕ) (i : ℕ) := numer b i / content b i
def D (b : ℕ → ℕ) (i : ℕ) := lcmB b i / content b i
def Z (b : ℕ → ℕ) (a q i : ℕ) := a*D b i - q*P b i
def H (b : ℕ → ℕ) (a q i : ℕ) := Nat.gcd (Z b a q i) (q*D b i)

theorem bound {a q p d z h : ℕ} (aq : a.Coprime q) (pd : p.Coprime d)
    (e : z+q*p = a*d) (defh : h = z.gcd (q*d)) :
    q.gcd d ∣ h ∧ h ∣ (q.gcd d)^2 := by
  have zh : h ∣ z := defh ▸ Nat.gcd_dvd_left _ _
  have hd : h ∣ q*d := defh ▸ Nat.gcd_dvd_right _ _
  constructor
  · rw [defh]
    have dq := q.gcd_dvd_left d
    have dd := q.gcd_dvd_right d
    refine Nat.dvd_gcd ?_ (dvd_mul_of_dvd_right dd _)
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left dq p)).mp
    rw [e]
    exact dvd_mul_of_dvd_right dd _
  have hq : h.gcd q ∣ q.gcd d := by
    refine Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_
    apply (aq.symm.coprime_dvd_left (h.gcd_dvd_right q)).dvd_of_dvd_mul_left
    rw [← e]
    exact dvd_add ((h.gcd_dvd_left q).trans zh) (dvd_mul_of_dvd_left (h.gcd_dvd_right q) _)
  have he : h.gcd d ∣ q.gcd d := by
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    apply (pd.symm.coprime_dvd_left (h.gcd_dvd_right d)).dvd_of_dvd_mul_right
    apply (Nat.dvd_add_right ((h.gcd_dvd_left d).trans zh)).mp
    rw [e]
    exact dvd_mul_of_dvd_right (h.gcd_dvd_right d) _
  rw [pow_two]
  exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hd).trans (mul_dvd_mul hq he)

variable {b u v g U : ℕ → ℕ} (hb : ∀ i, 0 < b i)
include hb

theorem reduced (i : ℕ) :
    0 < D b i ∧ (P b i).Coprime (D b i) ∧
    (P b i:ℝ) = D b i * ∑ j ∈ range i, (1:ℝ)/b j := by
  have lp : 0 < lcmB b i := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have cp : 0 < content b i := Nat.gcd_pos_of_pos_right _ lp
  have m : content b i * D b i = lcmB b i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have t : content b i * P b i = numer b i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  refine ⟨Nat.pos_of_mul_pos_left (show 0 < content b i * D b i by omega),
    Nat.coprime_div_gcd_div_gcd cp,?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast cp.ne' : (content b i:ℝ) ≠ 0)
  rw [← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,m,t,clearSum b hb]

variable (o : Orbit b u v g U)
include o

theorem cross (i : ℕ) :
    u 0*D b i*v i = v 0*P b i*v i + v 0*D b i*u i := by
  have sm : Summable (fun j => (1:ℝ)/b j) := by
    by_contra no
    have z := (o.data 0).2.2
    simp only [tail,zero_add,tsum_eq_zero_of_not_summable no,mul_zero,Nat.cast_eq_zero] at z
    have := Nat.pos_of_mul_pos_right (show 0 < u 0*U 0 from o.flow.hp 0)
    omega
  have s : tail b i + ∑ j ∈ range i, (1:ℝ)/b j = tail b 0 := by
    unfold tail
    simp only [zero_add]
    simpa only [add_comm] using sm.sum_add_tsum_nat_add i
  have e : (u 0:ℝ)*D b i*v i = (v 0:ℝ)*P b i*v i + (v 0:ℝ)*D b i*u i := by
    rw [(o.data 0).2.2,(o.data i).2.2,(reduced hb i).2.2,← s]
    ring
  exact_mod_cast e

theorem normalize (i : ℕ) :
    let a := u 0
    let q := v 0
    let h := H b a q i
    Z b a q i + q*P b i = a*D b i ∧
    h*u i = Z b a q i ∧ h*v i = q*D b i ∧
    q.gcd (D b i) ∣ h ∧ h ∣ (q.gcd (D b i))^2 ∧ h ∣ q^2 := by
  intro a q h
  have e : a*D b i*v i = q*P b i*v i + q*D b i*u i := cross hb o i
  have le : q*P b i ≤ a*D b i := Nat.le_of_mul_le_mul_right (by rw [e]; omega) (o.data i).2.1
  have t : Z b a q i + q*P b i = a*D b i := Nat.sub_add_cancel le
  have r : Z b a q i * v i = q*D b i*u i := by
    rw [← t,add_mul] at e
    omega
  have f : v i ∣ q*D b i := (o.data i).1.symm.dvd_of_dvd_mul_right
    (by rw [← r]; exact dvd_mul_left _ _)
  obtain ⟨l,hl⟩ := f
  have m : Z b a q i = l*u i := by
    apply Nat.eq_of_mul_eq_mul_right (o.data i).2.1
    rw [r,hl]; ring
  have w : h = l := by
    change Nat.gcd (Z b a q i) (q*D b i) = l
    rw [m,hl,mul_comm (v i),Nat.gcd_mul_left,show (u i).gcd (v i) = 1 from (o.data i).1,mul_one]
  have z := bound (o.data 0).1 (reduced hb i).2.1 t (show h = _ from rfl)
  exact ⟨t,by rw [w,m],by rw [w,hl,mul_comm],z.1,z.2,
    z.2.trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2)⟩

#print axioms bound
#print axioms reduced
#print axioms cross
#print axioms normalize
end PrefixScale263
