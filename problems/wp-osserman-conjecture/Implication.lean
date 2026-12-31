import OMAStatements.S_wp_osserman_conjecture

/-!
Comparison with the reduced Jacobi operator in Goel, Corollary B and
Remark 1.1. The geometric classification is an explicit hypothesis below.
-/

open OMA.S_wp_osserman_conjecture Manifold Polynomial
open scoped Manifold ContDiff

namespace OssermanComparison

variable {n : ℕ}

theorem alternating (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) :
    curvature G x a i j k = -curvature G x a j i k := by
  unfold curvature
  rw [neg_add, ← Finset.sum_neg_distrib, neg_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem radial (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) : (jacobi G x u).mulVec (fun i => u i) = 0 := by
  funext a
  change (∑ i, (∑ j, ∑ k, u j * u k * curvature G x a i j k) * u i) = 0
  simp only [Finset.sum_mul]
  suffices h : (∑ i, ∑ j, ∑ k, u j * u k * curvature G x a i j k * u i) =
      -(∑ i, ∑ j, ∑ k, u j * u k * curvature G x a i j k * u i) by
    linarith
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [alternating G x a i j k]
  ring

theorem remove_one_zero (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) (hu : (∑ i, ∑ j, u i * u j * G x i j) = 1) :
    X * (jacobi G x u).charpoly.divX = (jacobi G x u).charpoly := by
  have hd : (jacobi G x u).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun i => u i, ?_, radial G x u⟩
    intro hz
    have hu0 : ∀ i, u i = 0 := fun i => congrFun hz i
    simp [hu0] at hu
  rw [Matrix.det_eq_sign_charpoly_coeff] at hd
  have he := (mul_eq_zero.mp hd).resolve_left (by simp)
  simpa only [he, map_zero, add_zero] using X_mul_divX_add (jacobi G x u).charpoly

/-- In a basis beginning with the unit vector, the remaining block gives
the reduced characteristic polynomial, even if it too is singular. -/
theorem reduced_block (B : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) B 0 D).charpoly.divX =
      D.charpoly := by
  rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  ext i
  simp [coeff_divX, mul_comm X]

/-- Split a vector into its radial and transverse parts using a functional
which is one on the distinguished vector. -/
noncomputable def splitOff {V : Type} [AddCommGroup V] [Module ℝ V]
    (l : V →ₗ[ℝ] ℝ) (u : V) (hu : l u = 1) : V ≃ₗ[ℝ] ℝ × LinearMap.ker l where
  toFun x := (l x, ⟨x - l x • u, by simp [LinearMap.mem_ker, hu]⟩)
  invFun y := y.1 • u + (y.2 : V)
  left_inv := by
    intro x
    simp
  right_inv := by
    rintro ⟨c, x, hx⟩
    have hl : l x = 0 := hx
    apply Prod.ext
    · simp [hu, hl]
    · apply Subtype.ext
      simp [hu, hl]
  map_add' := by
    intro x y
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [add_smul]
      abel
  map_smul' := by
    intro c x
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp [smul_sub, smul_smul]

/-- For l = inner(u, -), the kernel is the orthogonal complement. No
assumption that the restricted map has trivial kernel is needed. -/
theorem transverse {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : Module.End ℝ V) (l : V →ₗ[ℝ] ℝ) (u : V) (hu : l u = 1)
    (hfu : f u = 0) (hl : ∀ x, l (f x) = 0) :
    f.charpoly.divX =
      (f.restrict (show ∀ x ∈ LinearMap.ker l, f x ∈ LinearMap.ker l from
        fun x _ => hl x)).charpoly := by
  let e := splitOff l u hu
  let g := f.restrict (show ∀ x ∈ LinearMap.ker l, f x ∈ LinearMap.ker l from
    fun x _ => hl x)
  have he : e.conj f = (0 : Module.End ℝ ℝ).prodMap g := by
    apply LinearMap.ext
    rintro ⟨r, x⟩
    apply Prod.ext
    · change l (f (r • u + (x : V))) = 0
      exact hl _
    · apply Subtype.ext
      change f (r • u + (x : V)) - l (f _) • u = f (x : V)
      simp [hl, hfu]
  change f.charpoly.divX = g.charpoly
  rw [← e.charpoly_conj f, he, LinearMap.charpoly_prodMap, LinearMap.charpoly_zero]
  simp only [Module.finrank_self, pow_one]
  ext i
  simp [coeff_divX, mul_comm X]

/-- Coordinate form of pairing with the radial vector. -/
noncomputable def pairRadial (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i, ∑ j, u i * w j * G x i j
  map_add' := by
    intro w z
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c w
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- The extra hypothesis expresses orthogonality of R(w,u)u to u, a
curvature symmetry of the metric connection. -/
theorem reduced_eq_restriction (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) (hu : (∑ i, ∑ j, u i * u j * G x i j) = 1)
    (ho : ∀ w, pairRadial G x u ((jacobi G x u).mulVec w) = 0) :
    (jacobi G x u).charpoly.divX =
      ((jacobi G x u).toLin'.restrict (show ∀ w ∈ LinearMap.ker (pairRadial G x u),
        (jacobi G x u).toLin' w ∈ LinearMap.ker (pairRadial G x u) from
          fun w _ => ho w)).charpoly := by
  rw [← Matrix.charpoly_toLin']
  have hu' : pairRadial G x u (fun i => u i) = 1 := hu
  have hf : (jacobi G x u).toLin' (fun i => u i) = 0 := by
    rw [Matrix.toLin'_apply]
    exact radial G x u
  have hl : ∀ w, pairRadial G x u ((jacobi G x u).toLin' w) = 0 := by
    intro w
    rw [Matrix.toLin'_apply]
    exact ho w
  exact transverse (jacobi G x u).toLin' (pairRadial G x u) (fun i => u i) hu' hf hl

/-- Flat inputs retain every transverse zero, including the case n = 2. -/
theorem all_zero (hn : 2 ≤ n) :
    (0 : Matrix (Fin n) (Fin n) ℝ).charpoly.divX = X ^ (n - 1) := by
  rw [Matrix.charpoly_zero, Fintype.card_fin, divX_X_pow, if_neg (by omega)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def ReducedAt (g : SmoothMetric n M) (p : M) (x : Model n) (P : Polynomial ℝ) : Prop :=
  ∀ u : Model n, (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
    (jacobi (chartMetric g p) x u).charpoly.divX = P

def Global (g : SmoothMetric n M) : Prop :=
  ∃ P, ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ReducedAt g p x P

def Pointwise (g : SmoothMetric n M) : Prop :=
  ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∃ P, ReducedAt g p x P

theorem global_iff (g : SmoothMetric n M) : IsOsserman g ↔ Global g := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.divX, fun p x hx u hu => congrArg divX (hP p x hx u hu)⟩
  · rintro ⟨P, hP⟩
    refine ⟨X * P, ?_⟩
    intro p x hx u hu
    exact (remove_one_zero (chartMetric g p) x u hu).symm.trans
      (congrArg (X * ·) (hP p x hx u hu))

theorem global_pointwise {g : SmoothMetric n M} (h : Global g) : Pointwise g := by
  obtain ⟨P, hP⟩ := h
  exact fun p x hx => ⟨P, hP p x hx⟩

/-- This assumption uses global constancy even in dimensions 2 and 4. -/
def Earlier : Prop :=
  ∀ (m : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [ChartedSpace (Model m) N] [IsManifold (𝓡 m) ∞ N],
    2 ≤ m → m ≠ 16 → ∀ g : SmoothMetric m N, Global g →
      IsFlat g ∨ LocallyRankOneSymmetric g

/-- Goel, Corollary B(1), in the site's coordinate conventions. -/
def Sixteen : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [ChartedSpace (Model 16) N] [IsManifold (𝓡 16) ∞ N],
    ∀ g : SmoothMetric 16 N, Pointwise g → IsFlat g ∨ LocallyRankOneSymmetric g

theorem transfer (old : Earlier) (last : Sixteen) :
    type_of% @OMA.S_wp_osserman_conjecture.main := by
  intro m N _ _ _ _ _ _ hm g hg
  have h := (global_iff g).mp hg
  by_cases h16 : m = 16
  · subst m
    exact last N g (global_pointwise h)
  · exact old m N hm h16 g h

#print axioms alternating
#print axioms radial
#print axioms remove_one_zero
#print axioms reduced_block
#print axioms transverse
#print axioms reduced_eq_restriction
#print axioms all_zero
#print axioms global_iff
#print axioms global_pointwise
#print axioms transfer

end OssermanComparison
