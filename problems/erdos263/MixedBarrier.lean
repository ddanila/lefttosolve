import MovingOrder

/-! Geometric residues prevent every mixed difference supported in the block
from vanishing, even when ordinary subset-sum collisions are abundant. -/
namespace MixedBarrier263
open MovingOrder263

theorem obstruction {p : ℕ} [Fact p.Prime] (X : ℕ → ℤ) (a : ZMod p)
    (nonzero : a ≠ 0) (m n : ℕ)
    (model : ∀ i, m ≤ i → i ≤ n → (X i : ZMod p) = a^i)
    (ls : List ℕ) (order : ∀ l ∈ ls, a^l ≠ 1)
    (i : ℕ) (lo : m ≤ i) (hi : i+ls.sum ≤ n) :
    mixed X ls i ≠ 0 := by
  have t : ∃ c : ZMod p, c ≠ 0 ∧ ∀ j, m ≤ j → j+ls.sum ≤ n →
      ((mixed X ls j : ℤ) : ZMod p) = a^j*c := by
    clear hi
    induction ls with
    | nil =>
      refine ⟨1,one_ne_zero,fun j u v => ?_⟩
      simp only [mixed,mul_one]
      exact model j u (by simpa using v)
    | cons l ls ih =>
      obtain ⟨c,hc,e⟩ := ih (fun x hx => order x (by simp [hx]))
      refine ⟨(1-a^l)*c,mul_ne_zero (sub_ne_zero.mpr (order l (by simp)).symm) hc,?_⟩
      intro j u v
      rw [List.sum_cons] at v
      rw [mixed,Int.cast_sub,e j u (by omega),e (j+l) (by omega) (by omega),pow_add]
      ring
  obtain ⟨c,hc,e⟩ := t
  intro z
  have h := e i lo hi
  rw [z,Int.cast_zero] at h
  exact mul_ne_zero (pow_ne_zero _ nonzero) hc h.symm

#print axioms obstruction
end MixedBarrier263
