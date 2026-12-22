import ModularCost

/-! Local uniqueness and a limitation of fixed moduli. -/
namespace PinnedCost263
open Finset Joint263 ModularCost263

theorem cancel {M a d x y : ℕ} (cp : x.Coprime y) (le : a ≤ d)
    (u : a*x ≡ d*x [MOD M]) (v : a*y ≡ d*y [MOD M]) : M ∣ d-a := by
  have div (t : ℕ) (e : a*t ≡ d*t [MOD M]) : M ∣ (d-a)*t := by
    rw [Nat.sub_mul]
    exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right _ le)).mp e
  have h := Nat.dvd_gcd (div x u) (div y v)
  rwa [Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at h

theorem pinned {b u v g U : ℕ → ℕ} (h : Orbit b u v g U) {M m n : ℕ}
    {f z : ℕ → ℕ} (p : path b u v (fun _ => True) M m n f z)
    (i : ℕ) (hi : i ∈ Ico m n) (large : g i ≤ M) : g i ≤ f i := by
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  have here := (p.1 i (mem_Icc.mpr ⟨l,r.le⟩)).2 trivial
  have next := (p.1 (i+1) (mem_Icc.mpr (by omega))).2 trivial
  obtain ⟨pos,num,den⟩ := p.2 i hi
  by_contra! low
  rw [(h.move i).2.1] at num
  have d := (next.mul_left (f i)).symm.trans (den.symm.trans (here.mul_left (b i)))
  rw [(h.move i).2.2] at d
  have e := cancel (h.data (i+1)).1 low.le (here.add_left_cancel num.symm) d
  have := Nat.le_of_dvd (show 0 < g i-f i by omega) e
  omega

theorem exactPrice {b u v g U : ℕ → ℕ} (h : Orbit b u v g U) {M m n : ℕ}
    (large : ∀ i ∈ Ico m n, g i ≤ M) :
    price b u v (fun _ => True) M m n = ∏ i ∈ Ico m n, g i := by
  obtain ⟨⟨f,z,p,w⟩,_,le⟩ := minimum (actual h (a := u) (d := v) (m := m) (n := n)
    (pin := fun _ => True) (M := M) (fun _ _ => ⟨rfl,rfl⟩))
  exact le_antisymm le ((prod_le_prod' fun i hi => pinned h p i hi (large i hi)).trans w.le)

/-- Exact numerator equations and reduced local steps do not suffice.
If all proposed denominators vanish modulo M the second equation is invisible. -/
theorem blind {b u v : ℕ → ℕ} (M m n : ℕ) (pin : ℕ → Prop)
    (cop : ∀ i ∈ Icc m n, (u i).Coprime (v i))
    (zero : ∀ i ∈ Icc m n, M ∣ v i)
    (step : ∀ i ∈ Ico m n, b i*u i = v i + u (i+1)) :
    price b u v pin M m n = 1 := by
  have a : feasible b u v pin M m n 1 := by
    refine ⟨fun _ => 1,v,⟨?_,?_⟩,by simp⟩
    · exact fun i hi => ⟨(cop i hi).coprime_dvd_right (Nat.gcd_dvd_left _ _),
        fun _ => Nat.ModEq.refl _⟩
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    rw [one_mul,one_mul,step i hi]
    refine ⟨one_pos,Nat.ModEq.refl _,?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (zero i (mem_Icc.mpr ⟨l,r.le⟩)) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (zero (i+1) (mem_Icc.mpr (by omega)))).symm
  exact le_antisymm (minimum a).2.2 (minimum a).2.1

#print axioms cancel
#print axioms pinned
#print axioms exactPrice
#print axioms blind
end PinnedCost263
