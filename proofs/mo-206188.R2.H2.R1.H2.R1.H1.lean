import OMAReductions.R_mo_206188_R2_H2_R1_H2_R1

/-!
Use the conjugates C of a maximal proper A-normal subgroup above B.
If the intersection K of a supplement with A maps onto each A/C, the
successive kernels give powers of the simple order. Otherwise maximality
forces K to be the intersection of its lifted projections K ⊔ C.
-/

open Subgroup
open scoped Classical commutatorElement Pointwise

namespace ChiefIndex

variable {G : Type} [Group G] {A B C X Y K : Subgroup G}

private lemma indexSup (h : X ≤ normalizer C) :
    C.relIndex (X ⊔ C) = C.relIndex X := by
  let L := X ⊔ C
  have x : X ≤ L := le_sup_left
  have c : C ≤ L := le_sup_right
  let _ : (C.subgroupOf L).Normal := normal_subgroupOf_of_le_normalizer (sup_le h le_normalizer)
  rw [← relIndex_subgroupOf (L := L) (le_refl (X ⊔ C)), subgroupOf_sup x c,
    relIndex_sup_right, relIndex_subgroupOf x]

private lemma genComm (xc : X ⊔ C = A) (cn : A ≤ normalizer C)
    (ya : Y ≤ A) (cb : C ≤ B) (bn : A ≤ normalizer B)
    (xy : ⁅X, Y⁆ ≤ B) : ⁅A, Y⁆ ≤ B := by
  have xa : X ≤ A := xc ▸ (le_sup_left : X ≤ X ⊔ C)
  have ca : C ≤ A := xc ▸ (le_sup_right : C ≤ X ⊔ C)
  let _ : (C.subgroupOf A).Normal := normal_subgroupOf_of_le_normalizer cn
  apply commutator_le.mpr
  intro a ha y hy
  have h : (⟨a,ha⟩ : A) ∈ X.subgroupOf A ⊔ C.subgroupOf A := by
    rw [← subgroupOf_sup xa ca, xc, subgroupOf_self]
    trivial
  obtain ⟨x,hx,c,hc,e⟩ := mem_sup_of_normal_right.mp h
  have ee : (x:G) * c = a := congrArg Subtype.val e
  rw [← ee, commutatorElement_mul_left_eq_conj_mul]
  have cy := le_normalizer_iff_commutator_le_left.mp (ya.trans cn)
  exact B.mul_mem (le_normalizer_iff.mp bn _ x.property _
    (cb (commutator_le.mp cy _ hc _ hy))) (commutator_le.mp xy _ hx _ hy)

private lemma independent (cn : A ≤ normalizer C) (xn : A ≤ normalizer X)
    (yn : A ≤ normalizer Y) (xc : X ⊔ C = A) (yc : Y ⊔ C = A)
    (perfect : A ≤ ⁅A, A⁆ ⊔ C) : (X ⊓ Y) ⊔ C = A := by
  have xa : X ≤ A := xc ▸ (le_sup_left : X ≤ X ⊔ C)
  have ya : Y ≤ A := yc ▸ (le_sup_left : Y ≤ Y ⊔ C)
  have ca : C ≤ A := xc ▸ (le_sup_right : C ≤ X ⊔ C)
  have bn : A ≤ normalizer ((X ⊓ Y) ⊔ C : Subgroup G) :=
    (le_inf ((le_inf xn yn).trans inf_normalizer_le_normalizer_inf) cn).trans
      (normalizer_inf_normalizer_le_normalizer_sup _ _)
  refine le_antisymm (sup_le (inf_le_left.trans xa) ca)
    (perfect.trans (sup_le ?_ le_sup_right))
  apply genComm xc cn le_rfl le_sup_right bn
  rw [commutator_comm]
  apply genComm yc cn xa le_sup_right bn
  exact (le_inf (le_normalizer_iff_commutator_le_right.mp (ya.trans xn))
    (le_normalizer_iff_commutator_le_left.mp (xa.trans yn))).trans le_sup_left

private lemma big [Finite G] (cn : A ≤ normalizer C) (ca : C < A)
    (perfect : A ≤ ⁅A, A⁆ ⊔ C) : 5 ≤ C.relIndex A := by
  let _ : (C.subgroupOf A).Normal := normal_subgroupOf_of_le_normalizer cn
  let Q := A ⧸ C.subgroupOf A
  have e : Nat.card Q = C.relIndex A := (index_eq_card _).symm
  have hn : C.relIndex A ≠ 1 := mt relIndex_eq_one.mp ca.not_ge
  have hz : C.relIndex A ≠ 0 := by rw [← e]; exact Nat.card_pos.ne'
  by_contra! h
  have cm : IsMulCommutative Q := by
    rcases (show Nat.card Q = 2 ∨ Nat.card Q = 3 ∨ Nat.card Q = 2^2 by omega) with h2|h3|h4
    · let _ := isCyclic_of_prime_card h2
      infer_instance
    · let _ := isCyclic_of_prime_card h3
      infer_instance
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq h4
  apply ca.not_ge
  refine perfect.trans (sup_le (commutator_le.mpr ?_) le_rfl)
  intro x hx y hy
  let f := QuotientGroup.mk' (C.subgroupOf A)
  change ⁅(⟨x,hx⟩ : A), (⟨y,hy⟩ : A)⁆ ∈ C.subgroupOf A
  apply (QuotientGroup.eq_one_iff _).mp
  change f ⁅(⟨x,hx⟩ : A), (⟨y,hy⟩ : A)⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact cm.is_comm.comm _ _

private lemma flipIndex [Finite G] (xn : Y ≤ normalizer X) :
    Y.relIndex (Y ⊔ X) = Y.relIndex X := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < X.relIndex Y by
    rw [relIndex, index_eq_card]; exact Nat.card_pos)
  conv_lhs => lhs; rw [← inf_relIndex_right]
  conv_rhs => rhs; rw [← inf_relIndex_left]
  rw [relIndex_mul_relIndex _ _ _ inf_le_right le_sup_left,
      ← indexSup xn, mul_comm, relIndex_mul_relIndex _ _ _ inf_le_left le_sup_right]

private lemma shiftIndex [Finite G] (xn : A ≤ normalizer X)
    (xa : X ≤ A) (ka : K ≤ A) (xc : X ⊔ C = A) (xk : X ≤ K) :
    C.relIndex K = C.relIndex A := by
  have ca : C ≤ A := xc ▸ (le_sup_right : C ≤ X ⊔ C)
  have e : (K ⊓ C) ⊔ X = K := by
    apply le_antisymm (sup_le inf_le_left xk)
    intro k hk
    let _ : (X.subgroupOf A).Normal := normal_subgroupOf_of_le_normalizer xn
    have h : (⟨k,ka hk⟩ : A) ∈ C.subgroupOf A ⊔ X.subgroupOf A := by
      rw [← subgroupOf_sup ca xa, sup_comm, xc, subgroupOf_self]
      trivial
    obtain ⟨c,hc,x,hx,h⟩ := mem_sup_of_normal_right.mp h
    have eq : (c:G) * x = k := congrArg Subtype.val h
    have xmem : (x:G) ∈ X := hx
    have ck : (c:G) ∈ K := (K.mul_mem_cancel_right (xk xmem)).mp (by rwa [eq])
    rw [← eq]
    exact mul_mem_sup (show (c:G) ∈ K ⊓ C from ⟨ck,hc⟩) xmem
  have t := flipIndex (X := X) (Y := K ⊓ C) ((inf_le_left.trans ka).trans xn)
  rw [e, inf_relIndex_left, ← inf_relIndex_right (K ⊓ C) X, inf_right_comm,
    inf_of_le_right xk, inf_relIndex_left] at t
  exact t.trans ((flipIndex (ca.trans xn)).symm.trans (by rw [sup_comm, xc]))

private def maximalSection (A B C : Subgroup G) : Prop :=
  B ≤ C ∧ C < A ∧ A ≤ normalizer C ∧
  ∀ D : Subgroup G, C ≤ D → D ≤ A → A ≤ normalizer D → D = C ∨ D = A

private lemma joinOthers (p : A ≤ ⁅A,A⁆ ⊔ B) (c : maximalSection A B C)
    (s : Finset (Subgroup G)) (cs : C ∉ s) (hs : ∀ D ∈ s, maximalSection A B D) :
    A ≤ normalizer (A ⊓ s.inf id : Subgroup G) ∧ (A ⊓ s.inf id) ⊔ C = A := by
  induction s using Finset.induction_on with
  | empty => simpa [sup_eq_left.mpr c.2.1.le] using (le_normalizer (H := A))
  | @insert D s ds ih =>
    obtain ⟨ne,cs⟩ := not_or.mp (mt Finset.mem_insert.mpr cs)
    have d := hs D (Finset.mem_insert_self _ _)
    obtain ⟨xn,xc⟩ := ih cs (fun E h => hs E (Finset.mem_insert_of_mem h))
    have dc : D ⊔ C = A := by
      have n := (le_inf d.2.2.1 c.2.2.1).trans (normalizer_inf_normalizer_le_normalizer_sup D C)
      rcases c.2.2.2 _ le_sup_right (sup_le d.2.1.le c.2.1.le) n with e|e
      · have dc : D ≤ C := le_sup_left.trans e.le
        exact (ne ((d.2.2.2 _ dc c.2.1.le c.2.2.1).resolve_right c.2.1.ne)).elim
      · exact e
    rw [Finset.inf_insert, id_eq, inf_left_comm A D]
    exact ⟨(le_inf d.2.2.1 xn).trans inf_normalizer_le_normalizer_inf,
      independent c.2.2.1 d.2.2.1 xn dc xc (p.trans (sup_le_sup_left c.1 _))⟩

private lemma productIndex [Finite G] (p : A ≤ ⁅A,A⁆ ⊔ B) (ka : K ≤ A)
    (s : Finset (Subgroup G)) (hs : ∀ D ∈ s, maximalSection A B D)
    {d : ℕ} (hd : ∀ D ∈ s, (K ⊔ D).relIndex A = d) :
    (A ⊓ s.inf (fun D => K ⊔ D)).relIndex A = d^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert C s cs ih =>
    have c := hs C (Finset.mem_insert_self _ _)
    have h := fun D (m : D ∈ s) => hs D (Finset.mem_insert_of_mem m)
    have e := ih h (fun D m => hd D (Finset.mem_insert_of_mem m))
    obtain ⟨xn,xc⟩ := joinOthers p c s cs h
    let P := A ⊓ s.inf (fun D => K ⊔ D)
    have xp : A ⊓ s.inf id ≤ P :=
      inf_le_inf_left _ (Finset.le_inf fun D m => (Finset.inf_le (f := id) m).trans le_sup_right)
    have eq : (A ⊓ s.inf id) ⊔ (K ⊔ C) = A :=
      le_antisymm (sup_le inf_le_left (sup_le ka c.2.1.le))
        (xc.ge.trans (sup_le_sup_left le_sup_right _))
    have t := shiftIndex xn inf_le_left (show P ≤ A from inf_le_left) eq xp
    rw [Finset.inf_insert, Finset.card_insert_of_notMem cs, inf_left_comm, pow_succ, mul_comm,
        ← relIndex_inf_mul_relIndex, inf_of_le_left (show P ≤ A from inf_le_left), ← e, ← hd C (Finset.mem_insert_self _ _)]
    exact congrArg (· * P.relIndex A) t

private lemma subdirect [Finite G] (ka : K ≤ A)
    (s : Finset (Subgroup G)) (hs : ∀ D ∈ s, maximalSection A B D)
    {t : ℕ} (ht : ∀ D ∈ s, D.relIndex A = t) (onto : ∀ D ∈ s, K ⊔ D = A) :
    K ≤ normalizer (K ⊓ s.inf id : Subgroup G) ∧
    ∃ r : ℕ, (K ⊓ s.inf id).relIndex K = t^r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using (le_normalizer (H := K)), 0, by simp⟩
  | @insert C s cs ih =>
    have c := hs C (Finset.mem_insert_self _ _)
    obtain ⟨kn,r,hr⟩ := ih (fun D m => hs D (Finset.mem_insert_of_mem m))
      (fun D m => ht D (Finset.mem_insert_of_mem m))
      (fun D m => onto D (Finset.mem_insert_of_mem m))
    let L := K ⊓ s.inf id
    have la : L ≤ A := inf_le_left.trans ka
    have ln : A ≤ normalizer (L ⊔ C : Subgroup G) :=
      (onto C (Finset.mem_insert_self _ _)).ge.trans (sup_le
        ((le_inf kn (ka.trans c.2.2.1)).trans (normalizer_inf_normalizer_le_normalizer_sup L C))
        (le_sup_right.trans le_normalizer))
    rw [Finset.inf_insert, id_eq, inf_left_comm, ← relIndex_inf_mul_relIndex,
        inf_of_le_left (show L ≤ K from inf_le_left), ← indexSup (la.trans c.2.2.1), hr]
    refine ⟨(le_inf (ka.trans c.2.2.1) kn).trans inf_normalizer_le_normalizer_inf, ?_⟩
    change ∃ j, C.relIndex (L ⊔ C) * t^r = t^j
    rcases c.2.2.2 _ le_sup_right (sup_le la c.2.1.le) ln with eq|eq
    · exact ⟨r, by rw [eq, relIndex_self, one_mul]⟩
    · exact ⟨r+1, by rw [eq, ht C (Finset.mem_insert_self _ _), pow_succ, mul_comm]⟩

private lemma fixed {g : G} : MulAut.conj g • C = C ↔ g ∈ normalizer C :=
  conjAct_pointwise_smul_iff

private lemma translate [A.Normal] (g : G) (cn : A ≤ normalizer C) :
    A ≤ normalizer (MulAut.conj g • C : Subgroup G) := by
  intro x hx
  have e := fixed.mpr (cn (A.inv_mem_iff.mp
    (show (g⁻¹ * x * (g⁻¹)⁻¹)⁻¹ ∈ A from A.inv_mem (Normal.conj_mem inferInstance x hx g⁻¹))))
  apply fixed.mp
  rw [← mul_smul, ← map_mul, show x*g = g*(g⁻¹*x*(g⁻¹)⁻¹) by group,
    map_mul, mul_smul, e]

private lemma maximalTranslate [A.Normal] [B.Normal] (g : G)
    (c : maximalSection A B C) : maximalSection A B (MulAut.conj g • C) := by
  have le : MulAut.conj g • C ≤ A := pointwise_smul_subset_iff.mpr (by
    rw [← map_inv, Normal.conj_smul_eq_self]; exact c.2.1.le)
  refine ⟨subset_pointwise_smul_iff.mpr (by rw [← map_inv, Normal.conj_smul_eq_self]; exact c.1),
    lt_of_le_not_ge le (fun h => c.2.1.not_ge ?_), translate g c.2.2.1, ?_⟩
  · simpa only [← map_inv, Normal.conj_smul_eq_self] using subset_pointwise_smul_iff.mp h
  intro D cd da dn
  have e : C ≤ MulAut.conj g⁻¹ • D := by
    rw [map_inv]; exact pointwise_smul_subset_iff.mp cd
  have f : MulAut.conj g⁻¹ • D ≤ A := pointwise_smul_subset_iff.mpr (by
    rw [← map_inv, Normal.conj_smul_eq_self]; exact da)
  have he : MulAut.conj g • (MulAut.conj g⁻¹ • D) = D := by rw [map_inv, smul_inv_smul]
  rcases c.2.2.2 _ e f (translate g⁻¹ dn) with h|h
  · left; exact he.symm.trans (congrArg (MulAut.conj g • ·) h)
  · right; rw [h, Normal.conj_smul_eq_self] at he; exact he.symm

private lemma moveIndex [A.Normal] (g : G) :
    (MulAut.conj g • C : Subgroup G).relIndex A = C.relIndex A := by
  have h : (MulAut.conj g • C : Subgroup G).relIndex (MulAut.conj g • A) = C.relIndex A :=
    relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) C A (MulAut.conj g).injective
  rwa [Normal.conj_smul_eq_self g A] at h

private lemma stable [A.Normal] (s : Finset (Subgroup G)) (hn : X ≤ normalizer K)
    (orbit : ∀ D ∈ s, ∀ g : G, MulAut.conj g • D ∈ s) :
    X ≤ normalizer (A ⊓ s.inf (fun D => K ⊔ D) : Subgroup G) := by
  apply le_normalizer_iff.mpr
  intro x hx y hy
  have e := fixed.mpr (hn hx)
  refine ⟨Normal.conj_mem inferInstance _ hy.1 _, ?_⟩
  have h : MulAut.conj x • s.inf (fun D => K ⊔ D) ≤ s.inf (fun D => K ⊔ D) := by
    apply Finset.le_inf
    intro D hd
    apply pointwise_smul_subset_iff.mpr
    rw [Subgroup.smul_sup, inv_smul_eq_iff.mpr e.symm, ← map_inv]
    exact Finset.inf_le (f := fun D => K ⊔ D) (orbit D hd x⁻¹)
  exact h (smul_mem_pointwise_smul y (MulAut.conj x) _ hy.2)

variable [Finite G]

private lemma maximalMeet {M P : Subgroup G} [A.Normal] (mc : IsCoatom M)
    (am : ¬ A ≤ M) (pn : M ≤ normalizer P) (pa : P < A) (kp : A ⊓ M ≤ P) :
    P = A ⊓ M := by
  refine le_antisymm (le_inf pa.le ?_) kp
  by_contra pm
  have mp := mc.2 (M ⊔ P) (lt_of_le_not_ge le_sup_left (fun h => pm (le_sup_right.trans h)))
  have ma := mc.2 (M ⊔ A) (lt_of_le_not_ge le_sup_left (fun h => am (le_sup_right.trans h)))
  have e := flipIndex pn
  have f := flipIndex (show M ≤ normalizer A by rw [normalizer_eq_top]; exact le_top)
  rw [mp, relIndex_top_right] at e
  rw [ma, relIndex_top_right] at f
  have h := relIndex_mul_relIndex _ _ _ kp pa.le
  rw [inf_relIndex_left] at h
  have eq : A ⊓ M = M ⊓ P :=
    le_antisymm (le_inf inf_le_right kp) (le_inf (inf_le_right.trans pa.le) inf_le_left)
  rw [eq, inf_relIndex_right, ← e, ← f] at h
  exact pa.not_ge (relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_left
    (show 0 < M.index by rw [index_eq_card]; exact Nat.card_pos) (h.trans (mul_one _).symm)))

private lemma ratio {t k r u : ℕ} (ht : 5 ≤ t) (hu : 1 < u) (h : t^r * u = t^k) :
    ∃ j : ℕ, 1 ≤ j ∧ u = t^j := by
  have pos : 0 < t^r := pow_pos (by omega) _
  have lt : r < k := by
    by_contra! e
    have l := Nat.pow_le_pow_right (show 0 < t by omega) e
    rw [← h] at l
    exact (lt_mul_of_one_lt_right pos hu).not_ge l
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le lt.le
  rw [e, pow_add] at h
  exact ⟨j, by omega, Nat.eq_of_mul_eq_mul_left pos h⟩

private lemma gtOne (ca : C < A) : 1 < C.relIndex A := by
  have h : 0 < C.relIndex A := by rw [relIndex, index_eq_card]; exact Nat.card_pos
  exact lt_of_le_of_ne h (Ne.symm (mt relIndex_eq_one.mp ca.not_ge))

private lemma sectionExists (split : ∃ D : Subgroup G,
    B < D ∧ D < A ∧ ∀ x ∈ A, ∀ y ∈ D, x * y * x⁻¹ ∈ D) :
    ∃ C, maximalSection A B C ∧ B < C := by
  obtain ⟨D,bd,da,dn⟩ := split
  let S := {C : Subgroup G | B < C ∧ C < A ∧ A ≤ normalizer C}
  obtain ⟨C,⟨bc,ca,cn⟩,max⟩ := (Set.toFinite S).exists_maximal
    ⟨D, bd, da, le_normalizer_iff.mpr dn⟩
  refine ⟨C,⟨bc.le,ca,cn,?_⟩,bc⟩
  intro E ce ea en
  rcases ea.eq_or_lt with h|h
  · exact Or.inr h
  · exact Or.inl (le_antisymm (max ⟨bc.trans_le ce,h,en⟩ ce) ce)

omit [Finite G] in
private lemma orbitIndex [A.Normal] {M : Subgroup G} (ma : M ⊔ A = ⊤)
    (cn : A ≤ normalizer C) (kn : M ≤ normalizer K) (g : G) :
    (K ⊔ MulAut.conj g • C).relIndex A = (K ⊔ C).relIndex A := by
  obtain ⟨m,hm,a,ha,rfl⟩ := mem_sup_of_normal_right.mp (show g ∈ M ⊔ A by rw [ma]; trivial)
  have e := moveIndex (A := A) (C := K ⊔ C) m
  rw [Subgroup.smul_sup, fixed.mpr (kn hm)] at e
  rw [map_mul, mul_smul, fixed.mpr (cn ha)]
  exact e

set_option maxHeartbeats 800000 in
private theorem solve : OMA.R_mo_206188_R2_H2_R1_H2_R1.H1 := by
  intro G _ _ B A bn an ba chief nonab split
  obtain ⟨C,c,bc⟩ := sectionExists split
  have p : A ≤ ⁅A,A⁆ ⊔ B := by
    rcases chief (⁅A,A⁆ ⊔ B) (by infer_instance) le_sup_right
        (sup_le (commutator_le_self A) ba.le) with h|h
    · exact (nonab (commutator_le.mp (le_sup_left.trans h.le))).elim
    · exact h.ge
  let _ : Fintype G := Fintype.ofFinite G
  let s := Finset.univ.image (fun g : G => MulAut.conj g • C)
  have hc : C ∈ s := Finset.mem_image.mpr ⟨1,Finset.mem_univ _,by simp⟩
  have orbit : ∀ D ∈ s, ∀ g : G, MulAut.conj g • D ∈ s := by
    intro D hd g
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨g*x,Finset.mem_univ _,by rw [map_mul,mul_smul]⟩
  have hs : ∀ D ∈ s, maximalSection A B D := by
    intro D hd
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    exact maximalTranslate x c
  have ht : ∀ D ∈ s, D.relIndex A = C.relIndex A := by
    intro D hd
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    exact moveIndex x
  have core : A ⊓ s.inf id = B := by
    have sn := stable (A := A) (K := ⊥) s (show (⊤ : Subgroup G) ≤ normalizer (⊥ : Subgroup G) by rw [normalizer_eq_top (⊥ : Subgroup G)]) orbit
    have zz : (fun D : Subgroup G => ⊥ ⊔ D) = id := funext fun _ => sup_eq_right.mpr bot_le
    rw [zz] at sn
    have n : (A ⊓ s.inf id : Subgroup G).Normal :=
      normalizer_eq_top_iff.mp (top_le_iff.mp sn)
    refine (chief _ n (le_inf ba.le (Finset.le_inf fun D hd => (hs D hd).1))
      inf_le_left).resolve_right fun h => c.2.1.not_ge ?_
    exact h.ge.trans (inf_le_right.trans (Finset.inf_le (f := id) hc))
  have k : 2 ≤ s.card := by
    by_contra! h
    apply bc.not_ge
    rw [← core]
    exact le_inf c.2.1.le (Finset.le_inf fun D hd =>
      (Finset.card_le_one.mp (by omega : s.card ≤ 1) C hc D hd).le)
  have t := big c.2.2.1 c.2.1 (p.trans (sup_le_sup_left c.1 _))
  refine ⟨s.card,C.relIndex A,k,t,?_⟩
  intro M mc bm am
  let K := A ⊓ M
  have ka : K ≤ A := inf_le_left
  have bk : B ≤ K := le_inf ba.le bm
  have kn : M ≤ normalizer K := (le_inf
    (show M ≤ normalizer A by rw [normalizer_eq_top]; exact le_top)
    le_normalizer).trans inf_normalizer_le_normalizer_inf
  have ma := mc.2 (M ⊔ A) (lt_of_le_not_ge le_sup_left (fun h => am (le_sup_right.trans h)))
  have ix : K.relIndex A = M.index := by
    have e := flipIndex (show M ≤ normalizer A by rw [normalizer_eq_top]; exact le_top)
    rw [ma, relIndex_top_right] at e
    exact (inf_relIndex_left A M).trans e.symm
  have eq : ∀ D ∈ s, (K ⊔ D).relIndex A = (K ⊔ C).relIndex A := by
    intro D hd
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hd
    exact orbitIndex ma c.2.2.1 kn x
  rcases (show K ⊔ C ≤ A from sup_le ka c.2.1.le).eq_or_lt with full|proper
  · right
    have onto : ∀ D ∈ s, K ⊔ D = A := by
      intro D hd
      refine le_antisymm (sup_le ka (hs D hd).2.1.le) (relIndex_eq_one.mp ?_)
      rw [eq D hd, full, relIndex_self]
    obtain ⟨r,hr⟩ := (subdirect ka s hs ht onto).2
    have kb : K ⊓ s.inf id = B := by
      exact le_antisymm (by rw [← core]; exact inf_le_inf_right _ ka)
        (le_inf (le_inf ba.le bm) (core.ge.trans inf_le_right))
    rw [kb] at hr
    have whole := productIndex p ba.le s hs (d := C.relIndex A) (by
      intro D hd
      rw [sup_eq_right.mpr (hs D hd).1, ht D hd])
    have e : s.inf (fun D => B ⊔ D) = s.inf id :=
      Finset.inf_congr rfl fun D hd => sup_eq_right.mpr (hs D hd).1
    rw [e,core] at whole
    have tower := relIndex_mul_relIndex _ _ _ bk ka
    rw [whole, hr, ix] at tower
    exact ratio t (ix ▸ gtOne (lt_of_le_not_ge ka (fun h => am (h.trans inf_le_right)))) tower
  · left
    let P := A ⊓ s.inf (fun D => K ⊔ D)
    have pa : P < A := lt_of_le_of_lt (inf_le_right.trans
      (Finset.inf_le (f := fun D => K ⊔ D) hc)) proper
    have kp : K ≤ P := le_inf ka (Finset.le_inf fun _ _ => le_sup_left)
    have h := maximalMeet mc am (stable s kn orbit) pa kp
    refine ⟨_,gtOne proper,?_⟩
    exact ix.symm.trans ((congrArg (fun D : Subgroup G => D.relIndex A) h.symm).trans
      (productIndex p ka s hs eq))

end ChiefIndex

theorem OMA.solution : OMA.R_mo_206188_R2_H2_R1_H2_R1.H1 := ChiefIndex.solve
