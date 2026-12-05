import Mathlib

namespace MO314570

/-- The nonzero Hom relation on one line of indecomposable objects. -/
def LineHom (a b : ℤ) : Prop := b = a ∨ b = a + 1

/-- The nonzero Hom relation on two disjoint directed lines. -/
def TwoLineHom (a b : Bool × ℤ) : Prop := a.1 = b.1 ∧ LineHom a.2 b.2

/-- An injective map preserving the two-line graph acts by a permutation
of the blocks and translates each block by a constant. -/
theorem twoLineHom_preserving_translation (F : Bool × ℤ → Bool × ℤ)
    (hF : Function.Injective F)
    (hmap : ∀ a b, TwoLineHom a b → TwoLineHom (F a) (F b)) :
    ∃ (π : Equiv.Perm Bool) (t : Bool → ℤ), ∀ b z, F (b, z) = (π b, z + t b) := by
  have step (b : Bool) (z : ℤ) : F (b, z + 1) = ((F (b, z)).1, (F (b, z)).2 + 1) := by
    obtain ⟨hb, hp | hp⟩ := hmap (b, z) (b, z + 1) ⟨rfl, Or.inr rfl⟩
    · have h := hF (Prod.ext hb.symm hp)
      have := congrArg Prod.snd h
      dsimp at this
      omega
    · exact Prod.ext hb.symm hp
  let π (b : Bool) := (F (b, 0)).1
  let t (b : Bool) := (F (b, 0)).2
  have h (b : Bool) (z : ℤ) : F (b, z) = (π b, z + t b) := by
    induction z using Int.induction_on with
    | zero => exact Prod.ext rfl (zero_add _).symm
    | succ z hz =>
      rw [step, hz]
      exact Prod.ext rfl (by dsimp; omega)
    | pred z hz =>
      have hs := step b (-(z : ℤ) - 1)
      have he : -(z : ℤ) - 1 + 1 = -(z : ℤ) := by omega
      rw [he, hz] at hs
      exact Prod.ext (congrArg Prod.fst hs).symm (by
        have hn := congrArg Prod.snd hs
        dsimp at hn
        omega)
  have hi : Function.Injective π := by
    intro b c hc
    have H := hF (show F (b, 0) = F (c, t b - t c) from by
      rw [h, h]
      exact Prod.ext hc (by dsimp; omega))
    exact congrArg Prod.fst H
  exact ⟨Equiv.ofBijective π ⟨hi, Finite.surjective_of_injective hi⟩, t, h⟩

/-- A basic projective generator occupies two consecutive positions on a line
whose shift translates by three positions. -/
theorem generator_support_pair (S : Set ℤ)
    (hvan : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, n ≠ 0 → ¬ LineHom a (b + 3 * n))
    (hgen : ∀ y : ℤ, ∃ a ∈ S, ∃ n : ℤ, LineHom (a + 3 * n) y) :
    ∃ a : ℤ, S = {a, a + 1} := by
  have close (a : ℤ) (ha : a ∈ S) (b : ℤ) (hb : b ∈ S) :
      b = a - 1 ∨ b = a ∨ b = a + 1 := by
    let n := (a - b) / 3
    have hr : (a - b) % 3 = 0 ∨ (a - b) % 3 = 1 ∨ (a - b) % 3 = 2 := by omega
    rcases hr with h | h | h
    · have he : b + 3 * n = a := by dsimp [n]; omega
      have hn : n = 0 := by
        by_contra hn
        exact hvan a ha b hb n hn (Or.inl he)
      omega
    · have he : a + 3 * (-n) = b + 1 := by dsimp [n]; omega
      have hn : -n = 0 := by
        by_contra hn
        exact hvan b hb a ha (-n) hn (Or.inr he)
      omega
    · have he : b + 3 * (n + 1) = a + 1 := by dsimp [n]; omega
      have hn : n + 1 = 0 := by
        by_contra hn
        exact hvan a ha b hb (n + 1) hn (Or.inr he)
      omega
  obtain ⟨a, ha, _, _⟩ := hgen 0
  obtain ⟨b, hb, n, hn⟩ := hgen (a + 2)
  have hne : b ≠ a := by
    intro he
    subst b
    unfold LineHom at hn
    omega
  have pair (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) (hxy : y = x + 1) :
      S = {x, x + 1} := by
    ext z
    constructor
    · intro hz
      have h₁ := close x hx z hz
      have h₂ := close y hy z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hx
      · simpa only [hxy] using hy
  rcases close a ha b hb with he | he | he
  · exact ⟨b, pair b a hb ha (by omega)⟩
  · exact (hne he).elim
  · exact ⟨a, pair a b ha hb he⟩

/-- The projective generator rules out unit translation on every
line it detects. -/
theorem generator_forces_three (S : Set ℤ) (d : ℤ)
    (hd : d = 1 ∨ d = 3)
    (hvan : ∀ a ∈ S, ∀ b ∈ S, ∀ n : ℤ, n ≠ 0 → ¬ LineHom a (b + d * n))
    (hgen : ∀ y : ℤ, ∃ a ∈ S, ∃ n : ℤ, LineHom (a + d * n) y) :
    d = 3 ∧ ∃ a : ℤ, S = {a, a + 1} := by
  rcases hd with rfl | rfl
  · obtain ⟨a, ha, _, _⟩ := hgen 0
    exact (hvan a ha a ha 1 one_ne_zero (Or.inr (by simp))).elim
  · exact ⟨rfl, generator_support_pair S hvan hgen⟩

/-- The two Hom sources of a cone summand must be the two sources supplied
by exactness for an arrow and its shifted arrow. -/
theorem shift_positions_of_cone_support {ι : Type*} (c d : ι) (i j : ℤ)
    (target : ι × ℤ)
    (hprev : (d, j - 1) = (c, i + 1) ∨ (d, j - 1) = (target.1, target.2 - 1))
    (hself : (d, j) = (c, i + 1) ∨ (d, j) = (target.1, target.2 - 1)) :
    target.1 = c ∧ (target.2 = i + 1 ∨ target.2 = i + 3) := by
  rcases hprev with hp | hp <;> rcases hself with hs | hs
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    omega
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    exact ⟨(congrArg Prod.fst hs).symm.trans (congrArg Prod.fst hp), Or.inr (by omega)⟩
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    exact ⟨(congrArg Prod.fst hp).symm.trans (congrArg Prod.fst hs), Or.inl (by omega)⟩
  · have hp' := congrArg Prod.snd hp
    have hs' := congrArg Prod.snd hs
    dsimp at hp' hs'
    omega

end MO314570
