import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod

namespace MO459066

private theorem half_nsmul_cases (m : ℕ) (hm : 0 < m) (x : ZMod (2 * m)) :
    m • x = 0 ∨ m • x = (m : ZMod (2 * m)) := by
  let : NeZero (2 * m) := ⟨by omega⟩
  have hx : x.val = 2 * (x.val / 2) + x.val % 2 := (Nat.div_add_mod x.val 2).symm
  have hc : x = (2 * (x.val / 2 : ℕ) + x.val % 2 : ℕ) := by
    rw [← hx, ZMod.natCast_zmod_val]
  have hzero : (m : ZMod (2 * m)) * ((2 : ℕ) : ZMod (2 * m)) = 0 := by
    rw [← Nat.cast_mul, Nat.mul_comm m 2]
    exact ZMod.natCast_self _
  rw [nsmul_eq_mul, hc, Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, hzero,
    zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h]

/-- The two free dyadic coordinates allow a full-order character to kill
the half-order power of a prescribed element. -/
theorem exists_wang_compatible_character {A : Type*} [AddCommGroup A]
    (m : ℕ) (hm : 0 < m) (ρ : A →+ ZMod (2 * m) × ZMod (2 * m))
    (hρ : Function.Surjective ρ) (b : A) :
    ∃ χ : A →+ ZMod (2 * m), Function.Surjective χ ∧ χ (m • b) = 0 := by
  let M := ZMod (2 * m)
  let f : A →+ M := (AddMonoidHom.fst M M).comp ρ
  let g : A →+ M := (AddMonoidHom.snd M M).comp ρ
  have hf (x : M) : ∃ a : A, f a = x ∧ g a = 0 := by
    obtain ⟨a, ha⟩ := hρ (x, 0)
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  have hg (x : M) : ∃ a : A, f a = 0 ∧ g a = x := by
    obtain ⟨a, ha⟩ := hρ (0, x)
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  rcases half_nsmul_cases m hm (f b) with h₁ | h₁
  · exact ⟨f, fun x => (hf x).imp fun _ h => h.1, by rw [map_nsmul, h₁]⟩
  rcases half_nsmul_cases m hm (g b) with h₂ | h₂
  · exact ⟨g, fun x => (hg x).imp fun _ h => h.2, by rw [map_nsmul, h₂]⟩
  refine ⟨f + g, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, ha'⟩ := hf x
    exact ⟨a, by change f a + g a = x; rw [ha, ha', add_zero]⟩
  · change f (m • b) + g (m • b) = 0
    rw [map_nsmul, map_nsmul, h₁, h₂, ← Nat.cast_add, ← two_mul]
    exact ZMod.natCast_self _

end MO459066
