import FloorGrowth

/-! Recover hidden multipliers and adjacent gcds from observed heights. -/
namespace HeightGCD263
open Joint263 Finance263 RecordSeries263 Density263

def factor (b U : ℕ → ℕ) (i : ℕ) := Nat.gcd (U i) (shared b i * U (i+1))
def link (U : ℕ → ℕ) (i : ℕ) := Nat.gcd (U i) (U (i+1))

variable {b u v g U : ℕ → ℕ} (o : Orbit b u v g U)
include o

theorem prefixFactor :
    ∃ q : ℕ, 0 < q ∧ ∀ i, mult u U i * v i = q*lcmB b i ∧
      (U i).gcd (q*lcmB b i) = mult u U i := by
  obtain ⟨q,qp,scale⟩ := o.scale
  refine ⟨q,qp,fun i => ?_⟩
  have z : U i*v i = q*lcmB b i*u i := by
    exact_mod_cast (show (U i:ℝ)*v i = q*(lcmB b i:ℝ)*u i by
      rw [scale,(o.data i).2.2]; ring)
  have e : mult u U i * v i = q*lcmB b i := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_right
      (show 0 < u i*U i from o.flow.hp i))
    rw [mul_right_comm,← multiple o,z]
  refine ⟨e,?_⟩
  rw [← e,multiple o i,Nat.gcd_mul_left,show (u i).gcd (v i) = 1 from (o.data i).1,mul_one]

theorem recover (i : ℕ) : factor b U i = mult u U i := by
  have c : Nat.gcd (u i) (g i*u (i+1)) = 1 := by
    apply Nat.eq_one_of_dvd_one
    have d := Nat.gcd_dvd_left (u i) (g i*u (i+1))
    have h := dvd_mul_of_dvd_right d (b i)
    rw [(o.move i).2.1] at h
    exact (Nat.dvd_gcd d ((Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp h)).trans
      (by rw [show (u i).gcd (v i) = 1 from (o.data i).1])
  unfold factor
  rw [multiple o i,multiple o (i+1),← mul_assoc,mul_comm (shared b i),update o,
    mul_assoc,Nat.gcd_mul_left,c,mul_one]

theorem common (i : ℕ) :
    link U i = Nat.gcd (factor b U i) (factor b U (i+1)) := by
  obtain ⟨q,_,h⟩ := prefixFactor o
  have d : link U i ∣ factor b U i := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  have e : factor b U i ∣ q*lcmB b (i+1) := by
    rw [recover o,← (h i).2,advance]
    exact (Nat.gcd_dvd_right _ _).trans (mul_dvd_mul_left q (Nat.dvd_lcm_left _ _))
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd d
    rw [recover o,← (h (i+1)).2]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (d.trans e)
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))

theorem triple (i : ℕ) :
    factor b U (i+1)*shared b i = factor b U i*g i := by
  rw [recover o,recover o,update o]

theorem four (i : ℕ) :
    factor b U (i+2)*(shared b (i+1)*shared b i) =
      factor b U i*(g i*g (i+1)) := by
  rw [← mul_assoc,triple o (i+1),mul_right_comm,triple o i,mul_assoc]

theorem overlap (i : ℕ) :
    Nat.lcm (link U i) (link U (i+1)) ∣ factor b U (i+1) := by
  rw [common o i,common o (i+1)]
  exact Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)

#print axioms prefixFactor
#print axioms recover
#print axioms common
#print axioms triple
#print axioms four
#print axioms overlap
end HeightGCD263
