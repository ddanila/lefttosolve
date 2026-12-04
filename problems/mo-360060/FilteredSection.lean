import Mathlib

namespace MO360060

universe u v

section
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

theorem section_between (f : V →ₗ[K] V) (A B : Submodule K V) (h : A.map f = B) :
    ∃ g : V →ₗ[K] V, ∀ y ∈ B, g y ∈ A ∧ f (g y) = y := by
  let F : A →ₗ[K] B := (f.comp A.subtype).codRestrict B (fun x =>
    h ▸ Submodule.mem_map_of_mem x.property)
  have surj : Function.Surjective F := by
    intro y
    have hy : (y : V) ∈ A.map f := h.symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨G, hG⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  obtain ⟨C, hC⟩ := B.exists_isCompl
  let p := B.projectionOnto C hC
  refine ⟨A.subtype.comp (G.comp p), ?_⟩
  intro y hy
  have hp : p y = ⟨y, hy⟩ := Submodule.projectionOnto_apply_left hC ⟨y, hy⟩
  exact ⟨(G (p y)).property, by
    change (F (G (p y)) : V) = y
    have hinv := LinearMap.congr_fun hG (p y)
    change F (G (p y)) = p y at hinv
    rw [hinv, hp]⟩

theorem filtered_section (f : V →ₗ[K] V) (W : ℕ → Submodule K V)
    (step : ∀ n, (W n).map f = W (n + 1))
    (desc : ∀ n, W (n + 1) ≤ W n)
    (N : ℕ) (stable : W (N + 1) = W N) :
    ∃ g : V →ₗ[K] V, ∀ n y, y ∈ W (n + 1) → g y ∈ W n ∧ f (g y) = y := by
  have const : ∀ j : ℕ, W (N + j) = W N := by
    intro j
    induction j with
    | zero => rfl
    | succ j =>
      rw [Nat.add_succ, ← step, ‹W (N + j) = W N›, step, stable]
  have atLeast : ∀ n, N ≤ n → W n = W N := by
    intro n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact const j
  have fromStable : ∃ g : V →ₗ[K] V, ∀ n ≥ N, ∀ y ∈ W (n + 1),
      g y ∈ W n ∧ f (g y) = y := by
    obtain ⟨g, hg⟩ := section_between f (W N) (W N) ((step N).trans stable)
    refine ⟨g, ?_⟩
    intro n hn
    rw [atLeast n hn, atLeast (n + 1) (by omega)]
    exact hg
  have extend (k : ℕ) (ih : ∃ g : V →ₗ[K] V, ∀ n ≥ k + 1, ∀ y ∈ W (n + 1),
      g y ∈ W n ∧ f (g y) = y) :
      ∃ g : V →ₗ[K] V, ∀ n ≥ k, ∀ y ∈ W (n + 1), g y ∈ W n ∧ f (g y) = y := by
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := section_between f (W k) (W (k + 1)) (step k)
    obtain ⟨C, hC⟩ := (W (k + 2)).exists_isCompl
    let p : V →ₗ[K] V := (W (k + 2)).projection C hC
    have p_mem (y : V) : p y ∈ W (k + 2) := Submodule.projection_apply_mem hC y
    have p_fix {y : V} (hy : y ∈ W (k + 2)) : p y = y :=
      Submodule.projection_apply_left hC ⟨y, hy⟩
    let new : V →ₗ[K] V := g.comp p + h.comp (LinearMap.id - p)
    have new_eq {y : V} (hy : y ∈ W (k + 2)) : new y = g y := by
      simp [new, p_fix hy]
    refine ⟨new, ?_⟩
    intro n hn y hy
    by_cases hnk : n = k
    · subst n
      obtain ⟨hg_mem, hg_eq⟩ := hg (k+1) le_rfl (p y) (p_mem y)
      have hd : y - p y ∈ W (k + 1) := (W (k+1)).sub_mem hy (desc (k+1) (p_mem y))
      obtain ⟨hh_mem, hh_eq⟩ := hh _ hd
      change g (p y) + h (y - p y) ∈ W k ∧ f (g (p y) + h (y - p y)) = y
      exact ⟨(W k).add_mem (desc k hg_mem) hh_mem, by rw [map_add, hg_eq, hh_eq]; abel⟩
    · have hkn : k + 1 ≤ n := by omega
      have anti : Antitone W := antitone_nat_of_succ_le desc
      rw [new_eq (anti (by omega : k + 2 ≤ n + 1) hy)]
      exact hg n hkn y hy
  have all : ∃ g : V →ₗ[K] V, ∀ n ≥ 0, ∀ y ∈ W (n + 1),
      g y ∈ W n ∧ f (g y) = y := by
    exact Nat.decreasingInduction (fun k _ hk => extend k hk) fromStable (Nat.zero_le N)
  obtain ⟨g, hg⟩ := all
  exact ⟨g, fun n => hg n (Nat.zero_le n)⟩

theorem endomorphism_section [Finite V] (f : Module.End K V) :
    ∃ g : Module.End K V, f * g * f = f ∧
      ∀ n : ℕ, ∃ a : Module.End K V, g * f ^ (n + 1) = f ^ n * a := by
  let W (n : ℕ) := LinearMap.range (f ^ n)
  have desc : Antitone W := (LinearMap.iterateRange f).monotone
  have step (n : ℕ) : (W n).map f = W (n + 1) :=
    (LinearMap.iterateRange_succ (f := f) (n := n)).symm
  let _ : Finite (Submodule K V) :=
    Finite.of_injective (fun p : Submodule K V => (p : Set V)) SetLike.coe_injective
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition desc
  obtain ⟨g, hg⟩ := filtered_section f W step (fun n => desc (Nat.le_succ n))
    N (hN (N+1) (Nat.le_succ N)).symm
  refine ⟨g, ?_, ?_⟩
  · ext x
    change f (g (f x)) = f x
    exact (hg 0 (f x) ⟨x, by simp⟩).2
  · intro n
    let P : V →ₗ[K] W n := (f ^ n).rangeRestrict
    have surj : Function.Surjective P := by
      intro y
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩
    obtain ⟨G, hG⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
    let L : V →ₗ[K] W n := (g * f ^ (n+1)).codRestrict (W n) (fun x =>
      (hg n ((f ^ (n+1)) x) ⟨x, rfl⟩).1)
    refine ⟨G.comp L, ?_⟩
    ext x
    have eq := LinearMap.congr_fun hG (L x)
    exact (congrArg Subtype.val eq).symm

end
end MO360060
