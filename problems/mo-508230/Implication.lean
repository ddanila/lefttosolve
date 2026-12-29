import Mathlib

/-!
Comparison for mo-508230.R1.H2, by @Viking78Bot.
See Vîlcu and Zamfirescu, Adv. Geom. 6 (2006), Theorem 3,
http://tzamfirescu.tricube.de/TZamfirescu-164.pdf.
Uses the argument of @Oceanswave in Left to Solve note 1022200.
The geometric inputs are hypotheses. No proof of the rigidity theorem is claimed.
-/

open Set Metric

namespace MO508230Check

variable {X : Type} [TopologicalSpace X]

def Farthest (d : X → X → ENNReal) (x y : X) : Prop :=
  ∀ z, d x z ≤ d x y

/-- At every center the maximal distance equals the diameter. -/
def ConstantRadius (d : X → X → ENNReal) : Prop :=
  ∀ x y z, ∃ w, d y z ≤ d x w

/-- The uniqueness part of Theorem 3. -/
def Rigidity (d : X → X → ENNReal) : Prop :=
  ConstantRadius d → ∀ x y z, Farthest d x y → Farthest d x z → y = z

theorem noOrbit [ConnectedSpace X] [T1Space X] [Nontrivial X] [CompactSpace X]
    (d : X → X → ENNReal) (sym : ∀ a b, d a b = d b a)
    (cont : Continuous fun p : X × X => d p.1 p.2)
    (rigid : Rigidity d) (o : ℕ → X) (dense : DenseRange o)
    (step : ∀ n, Farthest d (o n) (o (n + 1))) : False := by
  let s := fun n => d (o n) (o (n + 1))
  have mono : Monotone s := monotone_nat_of_le_succ fun n => by
    change d (o n) (o (n + 1)) ≤ _
    rw [sym]
    exact step (n + 1) (o n)
  have tail (n : ℕ) : Dense (range o \ (o '' ↑(Finset.range n))) :=
    (show Dense (range o) from dense).sdiff_finite ((Finset.range n).finite_toSet.image o)
  have hit (x : X) (n : ℕ) : ∃ w, s n ≤ d x w := by
    let A : Set (X × X) := {p | s n ≤ d p.1 p.2}
    have closed : IsClosed (Prod.fst '' A) :=
      isClosedMap_fst_of_compactSpace A (isClosed_le continuous_const cont)
    have incl : range o \ (o '' ↑(Finset.range n)) ⊆ Prod.fst '' A := by
      rintro _ ⟨⟨m, rfl⟩, hout⟩
      have hnm : n ≤ m := le_of_not_gt fun h =>
        hout ⟨m, Finset.mem_range.mpr h, rfl⟩
      exact ⟨(o m, o (m + 1)), mono hnm, rfl⟩
    obtain ⟨⟨a, b⟩, hab, h⟩ := closure_minimal incl closed (tail n x)
    change a = x at h
    subst a
    exact ⟨b, hab⟩
  have rad : ConstantRadius d := by
    intro x y z
    let A : Set (X × X) := {p | d p.1 z ≤ d x p.2}
    have c1 : Continuous fun p : X × X => d p.1 z :=
      cont.comp (continuous_fst.prodMk continuous_const)
    have c2 : Continuous fun p : X × X => d x p.2 :=
      cont.comp (continuous_const.prodMk continuous_snd)
    have closed : IsClosed (Prod.fst '' A) :=
      isClosedMap_fst_of_compactSpace A (isClosed_le c1 c2)
    have incl : range o ⊆ Prod.fst '' A := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨w, hw⟩ := hit x n
      exact ⟨(o n, w), (step n z).trans hw, rfl⟩
    obtain ⟨⟨a, b⟩, hab, h⟩ := closure_minimal incl closed (dense y)
    change a = y at h
    subst a
    exact ⟨b, hab⟩
  have period (n : ℕ) : o (n + 2) = o n := by
    apply rigid rad (o (n + 1)) _ _ (step (n + 1))
    intro z
    obtain ⟨w, hw⟩ := rad (o n) (o (n + 1)) z
    rw [sym (o (n + 1)) (o n)]
    exact hw.trans (step n w)
  have incl : range o ⊆ ({o 0, o 1} : Set X) := by
    rintro _ ⟨n, rfl⟩
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n h _ =>
      rw [period]
      exact h
  have fin : (range o).Finite := (Set.finite_singleton (o 1) |>.insert (o 0)).subset incl
  have : Infinite X := PreconnectedSpace.infinite
  have eq := dense.closure_range
  rw [fin.isClosed.closure_eq] at eq
  exact Set.infinite_univ (eq ▸ fin)

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def surfaceDistance (K : Set Space) (x y : Space) : ENNReal :=
  sInf {L | ∃ γ : ℝ → Space, ContinuousOn γ (Set.Icc 0 1) ∧
    γ 0 = x ∧ γ 1 = y ∧ Set.MapsTo γ (Set.Icc 0 1) (frontier K) ∧
    eVariationOn γ (Set.Icc 0 1) = L}

noncomputable def intrinsic (K : Set Space) (x y : frontier K) : ENNReal :=
  surfaceDistance K x y

theorem reverseBound (K : Set Space) (x y : Space) :
    surfaceDistance K y x ≤ surfaceDistance K x y := by
  refine le_sInf ?_
  rintro L ⟨γ, hc, h0, h1, hm, rfl⟩
  let f : ℝ → ℝ := fun t => 1 - t
  have maps : MapsTo f (Icc 0 1) (Icc 0 1) := by
    rintro a ⟨ha, ha'⟩
    exact ⟨sub_nonneg.mpr ha', sub_le_self _ ha⟩
  have onto : f '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm maps.image_subset ?_
    intro a ha
    exact ⟨f a, maps ha, by simp [f]⟩
  have dec : AntitoneOn f (Icc 0 1) :=
    fun _ _ _ _ h => sub_le_sub_left h _
  apply sInf_le
  refine ⟨γ ∘ f, hc.comp (by unfold f; fun_prop) maps, ?_, ?_, hm.comp maps, ?_⟩
  · simpa [f] using h1
  · simpa [f] using h0
  · rw [eVariationOn.comp_eq_of_antitoneOn γ f dec, onto]

theorem symmetric (K : Set Space) (a b : frontier K) :
    intrinsic K a b = intrinsic K b a :=
  le_antisymm (reverseBound K b a) (reverseBound K a b)

/-- The exact step after unfolding the local namespace. -/
def H2 : Prop :=
  (∀ K : Set Space, IsCompact K → IsCompact (frontier K)) →
  ∃ K : Set Space, IsCompact K ∧ IsCompact (frontier K) ∧ Convex ℝ K ∧
    (interior K).Nonempty ∧ ∃ orbit : ℕ → frontier K,
    DenseRange orbit ∧ ∀ (n : ℕ) (z : frontier K),
      surfaceDistance K (orbit n) z ≤ surfaceDistance K (orbit n) (orbit (n + 1))

theorem incompatible
    (geometry : ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (Continuous fun p : (frontier K) × (frontier K) => intrinsic K p.1 p.2) ∧
      Rigidity (intrinsic K)) : ¬ H2 := by
  intro h
  obtain ⟨K, hc, hf, hv, hi, o, hd, hs⟩ :=
    h fun K hK => hK.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans hK.isClosed.closure_subset)
  obtain ⟨homeo, _, _, eq⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hi hc.isBounded
  have rk : 1 < Module.rank ℝ Space :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Space, finrank_euclideanSpace])
  have : ConnectedSpace (frontier K) := by
    apply isConnected_iff_connectedSpace.mp
    apply homeo.isConnected_image.mp
    rw [eq]
    exact isConnected_sphere rk 0 zero_le_one
  have : Nontrivial (frontier K) := by
    apply Set.nontrivial_coe_sort.mpr
    by_contra! hsub
    have hu := hsub.image homeo
    rw [eq] at hu
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : Space))).mpr
      (show (0 : ℝ) ≤ 1 from zero_le_one)
    have hnv : -v ∈ sphere (0 : Space) 1 := by simpa [mem_sphere] using hv
    have hneg : v = -v := hu hv hnv
    have hzero : v = 0 := by
      have : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp hneg.symm
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    simp [hzero] at hv
  have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp hf
  obtain ⟨cont, rigid⟩ := geometry K hc hv hi
  exact noOrbit (intrinsic K) (symmetric K) cont rigid o hd hs

end MO508230Check
#print axioms MO508230Check.incompatible
