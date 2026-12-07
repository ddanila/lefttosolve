import SharedCentralLayerComparison

namespace LeftToSolve.MO242299

open scoped commutatorElement

/-- A noncentral minimal normal subgroup is killed by every homomorphism
to an abelian group. A nonidentity commutator lies in the kernel intersection. -/
theorem minimal_normal_subgroup_le_ker_of_noncentral {G A : Type*}
    [Group G] [Finite G] [CommGroup A] (N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N)
    (hN : ¬ N ≤ Subgroup.center G) (f : G →* A) : N ≤ f.ker := by
  classical
  have hn : ∃ x ∈ N, x ∉ Subgroup.center G := by
    by_contra! h
    exact hN h
  obtain ⟨x, hx, hxc⟩ := hn
  have hg : ∃ g : G, g * x ≠ x * g := by
    by_contra! h
    exact hxc (Subgroup.mem_center_iff.mpr h)
  obtain ⟨g, hg⟩ := hg
  let z := ⁅g, x⁆
  have hz : z ∈ N := by
    change g * x * g⁻¹ * x⁻¹ ∈ N
    exact N.mul_mem ((inferInstance : N.Normal).conj_mem x hx g) (N.inv_mem hx)
  have hzne : z ≠ 1 := fun h => hg (commutatorElement_eq_one_iff_mul_comm.mp h)
  have hzker : z ∈ f.ker := by
    change f ⁅g, x⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hEq : N ⊓ f.ker = N := by
    apply (hmin (N ⊓ f.ker) inferInstance inf_le_left).resolve_left
    intro he
    exact hzne (Subgroup.mem_bot.mp (he ▸ (show z ∈ N ⊓ f.ker from ⟨hz, hzker⟩)))
  exact hEq ▸ inf_le_right

/-- A noncentral minimal normal subgroup makes no contribution to relative
homomorphisms into a finite abelian group. -/
theorem relative_hom_card_eq_quotient_of_minimal_noncentral {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] (H N : Subgroup G) [N.Normal]
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) (hN : ¬ N ≤ Subgroup.center G) :
    Nat.card {f : G →* A // ∀ g ∈ H, f g = 1} =
      Nat.card {f : G ⧸ N →* A // ∀ g ∈ H.map (QuotientGroup.mk' N), f g = 1} := by
  exact relative_hom_card_eq_of_maps_kill_kernel H _ (QuotientGroup.mk'_surjective N)
    (fun f _ => (QuotientGroup.ker_mk' N).symm ▸ minimal_normal_subgroup_le_ker_of_noncentral N hmin hN f)

/-- The noncentral order-prime layer is a minimal normal layer. -/
theorem relative_hom_card_eq_quotient_of_noncentral_prime {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] (H N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) (hN : ¬ N ≤ Subgroup.center G) :
    Nat.card {f : G →* A // ∀ g ∈ H, f g = 1} =
      Nat.card {f : G ⧸ N →* A // ∀ g ∈ H.map (QuotientGroup.mk' N), f g = 1} := by
  apply relative_hom_card_eq_quotient_of_minimal_noncentral H N _ hN
  intro M _ hMN
  have hd := Subgroup.card_dvd_of_le hMN
  rw [hcard] at hd
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact Or.inl (Subgroup.card_eq_one.mp h)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hMN (hcard.trans h.symm).le)

open Classical in
/-- A normal prime layer contributes a homomorphism factor only when
the projected action on it is trivial. -/
theorem relative_hom_card_le_quotient_mul_central_prime_factor {G A : Type*}
    [Group G] [Finite G] [CommGroup A] [Finite A] (H N : Subgroup G) [N.Normal]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card N = p) :
    Nat.card {f : G →* A // ∀ g ∈ H, f g = 1} ≤
      Nat.card {f : G ⧸ N →* A // ∀ g ∈ H.map (QuotientGroup.mk' N), f g = 1} *
        (if N ≤ Subgroup.center G then Nat.card (N →* A) else 1) := by
  by_cases hN : N ≤ Subgroup.center G
  · have hh := relative_hom_card_le_quotient_mul_kernel (A := A) H _ (QuotientGroup.mk'_surjective N)
    rw [QuotientGroup.ker_mk', mul_comm] at hh
    simpa only [if_pos hN] using hh
  · rw [if_neg hN, mul_one]
    exact (relative_hom_card_eq_quotient_of_noncentral_prime H N hp hcard hN).le

end LeftToSolve.MO242299
