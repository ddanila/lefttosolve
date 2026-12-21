import SylvesterBridge

/-! Division with the true cancellation factored out, including the
negative branch where Euclidean and centered quotients differ. -/
namespace SignedDivision263
open Filter Joint263 SylvesterBridge263 Topology

def coef (b g : ℕ → ℕ) (i : ℕ) := b i ^ 2 / g i
def carryInt (u g : ℕ → ℕ) (i : ℕ) : ℤ := (g i:ℤ)*u (i+1)-u i

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem coefficient (i : ℕ) : g i * coef b g i = b i^2 ∧ (coef b g i).Coprime (u (i+1)) := by
  have c := Reduced263.cancel (h.data i).1 (h.data (i+1)).1 (h.move i).2.1 (h.move i).2.2
  have d : g i ∣ b i^2 := c ▸ Nat.gcd_dvd_right (g i*u (i+1)) (b i^2)
  have e : g i * coef b g i = b i^2 := Nat.mul_div_cancel' d
  refine ⟨e,?_⟩
  rw [← e,Nat.gcd_mul_left] at c
  exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_left (h.move i).1
    (c.trans (mul_one _).symm))

theorem reduced (i : ℕ) :
    (coef b g i:ℤ)*carryInt u g i = gap b i*u (i+1)+carryInt u g (i+1) := by
  have e : (g i:ℤ)*coef b g i = (b i:ℤ)^2 := by exact_mod_cast (coefficient h i).1
  apply mul_left_cancel₀ (show (g i:ℤ) ≠ 0 by exact_mod_cast (h.move i).1.ne')
  rw [← mul_assoc,e]
  unfold carryInt
  linear_combination -(carry h i)

lemma small : ∀ᶠ i in atTop, -(u i:ℤ) < carryInt u g i ∧ carryInt u g i < u i := by
  filter_upwards [PrimeCollapse263.rateBound h] with i rate
  have p := Nat.mul_pos (h.move i).1 (pos h (i+1))
  have a := rate i le_rfl
  unfold carryInt
  rw [← Nat.cast_mul]
  omega

theorem quotient :
    ∀ᶠ i in atTop, (coef b g i:ℤ)*carryInt u g i / (u (i+1):ℤ) =
      gap b i - (if carryInt u g (i+1) < 0 then 1 else 0) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (small h)] with i near
  obtain ⟨lo,hi⟩ := near
  have p : 0 < (u (i+1):ℤ) := by exact_mod_cast pos h _
  rw [reduced h]
  split_ifs <;> apply le_antisymm
  all_goals
    first
    | apply Int.le_of_lt_add_one
      rw [Int.ediv_lt_iff_lt_mul p]
      nlinarith
    | rw [Int.le_ediv_iff_mul_le p]
      nlinarith

#print axioms coefficient
#print axioms reduced
#print axioms quotient
end SignedDivision263
