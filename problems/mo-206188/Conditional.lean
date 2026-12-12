import Branches

/-!
A conditional proof of the exact MO 206188 root. The sole mathematical
input is the coset-generation assertion reported by Fulman, Garzoni and
Guralnick, arXiv:2403.17291, p. 2, immediately before Corollary 1.2.
Only containment of the inner automorphisms is needed.
-/

open Subgroup
namespace RelativeGeneration

def CosetGeneration : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ¬ (∀ a b : S, a*b = b*a) →
    ∀ x y : MulAut S, x ≠ 1 →
      ∃ s : S, ∀ t : S, MulAut.conj t ∈ zpowers x ⊔ zpowers (MulAut.conj s * y)

private lemma transfer (input : CosetGeneration) {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal]
    (simple : ∀ D : Subgroup G, D ≤ A → A ≤ normalizer D → D = ⊥ ∨ D = A)
    (na : ¬ (∀ x ∈ A, ∀ y ∈ A, x * y = y * x))
    (least : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → A ≤ N)
    (h g : G) (ne : h ≠ 1) :
    ∃ a ∈ A, A ≤ zpowers h ⊔ zpowers (g*a) := by
  have nc : ¬ (∀ a b : A, a*b = b*a) := by
    intro ab
    exact na fun x hx y hy => congrArg Subtype.val (ab ⟨x,hx⟩ ⟨y,hy⟩)
  let _ : Nontrivial A := by
    by_contra! e
    exact nc fun a b => Subsingleton.elim _ _
  let _ : IsSimpleGroup A := by
    refine { eq_bot_or_eq_top_of_normal := ?_ }
    intro D dn
    have e : (D.map A.subtype).subgroupOf A = D :=
      comap_map_eq_self (by rw [(MonoidHom.ker_eq_bot_iff A.subtype).mpr A.subtype_injective]; exact bot_le)
    have n : A ≤ normalizer (D.map A.subtype) :=
      (normal_subgroupOf_iff_le_normalizer (map_subtype_le D)).mp (by rwa [e])
    rcases simple _ (map_subtype_le D) n with b|t
    · left
      apply map_injective A.subtype_injective
      rw [b, Subgroup.map_bot]
    · right
      rw [← e,t,subgroupOf_self]
  let f : G →* MulAut A := MulAut.conjNormal
  have inj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    by_contra bad
    have ak := least _ (inferInstance : f.ker.Normal) bad
    apply na
    intro x hx y hy
    have fixed : f x = 1 := MonoidHom.mem_ker.mp (ak hx)
    have eq : x*y*x⁻¹ = y := congrArg (fun u : MulAut A => (u ⟨y,hy⟩ : G)) fixed
    exact mul_inv_eq_iff_eq_mul.mp eq
  obtain ⟨s,hs⟩ := input A nc (f h) (f g) (fun e => ne (inj (e.trans (map_one f).symm)))
  refine ⟨g⁻¹*(s:G)*(g⁻¹)⁻¹,Normal.conj_mem inferInstance _ s.property _,?_⟩
  apply (map_le_map_iff_of_injective inj).mp
  rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers,
    show g*(g⁻¹*(s:G)*(g⁻¹)⁻¹) = (s:G)*g by group,map_mul]
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have val (v : A) : f v = MulAut.conj v := MulAut.conjNormal_val
  rw [val s, show f x = MulAut.conj (⟨x,hx⟩ : A) from val ⟨x,hx⟩]
  exact hs ⟨x,hx⟩

open OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1 in
private theorem first (input : CosetGeneration) : H1 := by
  intro G _ _ A an simple na least g h hh ne
  obtain ⟨a,ha,sub⟩ := transfer input A simple na least h g ne
  let L := zpowers h ⊔ zpowers (g*a)
  have gl : g ∈ L := by
    have x : g*a ∈ L := (show zpowers (g*a) ≤ L from le_sup_right) (mem_zpowers _)
    simpa using L.mul_mem x (L.inv_mem (sub ha))
  exact ⟨g*a,le_antisymm (sup_le (zpowers_le.mpr hh)
    (zpowers_le.mpr (by rw [sup_comm]; exact mul_mem_sup (mem_zpowers _) ha)))
    (sup_le sub (zpowers_le.mpr gl))⟩

open OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1 in
private theorem second (input : CosetGeneration) : H2 := by
  intro G _ _ H A _ an simple na least nt _ _ _ g gen
  obtain ⟨h,hh,ne⟩ : ∃ h ∈ H, h ≠ 1 := by
    by_contra! e
    exact nt (eq_bot_iff.mpr fun x hx => mem_bot.mpr (e x hx))
  obtain ⟨a,ha,sub⟩ := transfer input A simple na least h g ne
  let L := H ⊔ zpowers (g*a)
  have al : A ≤ L := sub.trans (sup_le_sup_right (zpowers_le.mpr hh) _)
  have gl : g ∈ L := by
    have x : g*a ∈ L := (show zpowers (g*a) ≤ L from le_sup_right) (mem_zpowers _)
    simpa using L.mul_mem x (L.inv_mem (al ha))
  exact ⟨a,ha,top_le_iff.mp (gen.ge.trans (sup_le (sup_le le_sup_left al) (zpowers_le.mpr gl)))⟩

theorem conditional (input : CosetGeneration) : type_of% @OMA.S_mo_206188.main :=
  OMA.R_mo_206188_R2.main OMA.normalCase
    (OMA.R_mo_206188_R2_H2_R1.main OMA.abelianCase
      (OMA.R_mo_206188_R2_H2_R1_H2_R1.main OMA.indexCase
        (OMA.R_mo_206188_R2_H2_R1_H2_R1_H2_R1.main (first input) (second input))))

#print axioms conditional
end RelativeGeneration
