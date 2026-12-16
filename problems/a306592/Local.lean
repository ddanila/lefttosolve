import Mathlib

namespace PentLocal
open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

def F (x : ZMod p) := (x^2-1)^2

def values (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.image F

def regular (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (univ.filter fun x : ZMod p => x * (x^2 - 1) ≠ 0).image F

lemma lost : (values p).card ≤ (regular p).card + 2 := by
  have sub : values p ⊆ insert 0 (insert 1 (regular p)) := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    by_cases h : y * (y^2 - 1) = 0
    · rcases mul_eq_zero.mp h with e|e
      · simp [e,F]
      · simp [F,e]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
  exact (card_le_card sub).trans (by
    have := card_insert_le (1 : ZMod p) (regular p)
    have := card_insert_le (0 : ZMod p) (insert 1 (regular p))
    omega)

lemma scale (u : ZMod p) (hu : u ≠ 0) :
    ((values p).image (u * ·)).card = (values p).card :=
  card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hu h)

def Covers (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ t : ZMod p, ∃ x y z : ZMod p, x*(x^2-1) ≠ 0 ∧ F x + 2*F y + 3*F z = t

lemma cover_of_size (hp : 5 ≤ p) (size : p + 4 ≤ 3*(values p).card) : Covers p := by
  let A := regular p
  let B := (values p).image (2 * ·)
  let C := (values p).image (3 * ·)
  have he : Nat.Prime p := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
    norm_num at this
    intro h
    simp [h] at this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := ZMod.val_natCast_of_lt (n := p) (a := 3) (by omega)
    norm_num at this
    intro h
    simp [h] at this
  have hb : B.card = (values p).card := scale _ h2
  have hc : C.card = (values p).card := scale _ h3
  have ha : (values p).card ≤ A.card + 2 := lost
  have ab := ZMod.cauchy_davenport he (s := A) (t := B)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have abc := ZMod.cauchy_davenport he (s := A+B) (t := C)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have cap := card_le_univ (A+B+C)
  rw [ZMod.card] at cap
  rw [min_def] at ab abc

  have hall : A+B+C = univ := eq_univ_of_card _ (by rw [ZMod.card]; split_ifs at ab abc <;> omega)
  intro t
  have ht : t ∈ A+B+C := hall.symm ▸ mem_univ t
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  obtain ⟨y',_,rfl⟩ := mem_image.mp ‹y ∈ values p›
  obtain ⟨z',_,rfl⟩ := mem_image.mp ‹z ∈ values p›
  exact ⟨x,y',z',(mem_filter.mp hx).2,rfl⟩


def D (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).erase 0

def fiber (t : ZMod p) := (D p).filter (fun x => F x = t)

lemma two_ne (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have := ZMod.val_natCast_of_lt (n := p) (a := 2) (by omega)
  norm_num at this
  intro h
  simp [h] at this

lemma fiber_bound (hp : 5 ≤ p) (t : ZMod p) :
    6 * (fiber t).card ≤ (fiber t).card ^ 2 + 8 := by
  have ne : (fiber t).card ≠ 3 := by
    intro h
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := card_eq_three.mp h
    have neg : ∀ a ∈ ({x,y,z} : Finset (ZMod p)), -a ∈ ({x,y,z} : Finset (ZMod p)) ∧ -a ≠ a := by
      rw [← e]
      simp only [fiber,D,mem_filter,mem_erase,mem_univ,and_true]
      rintro a ⟨ha,ht⟩
      refine ⟨⟨neg_ne_zero.mpr ha,by simpa [F] using ht⟩,?_⟩
      intro he
      apply mul_ne_zero (two_ne hp) ha
      linear_combination -he
    have nx := neg x (by simp)
    have ny := neg y (by simp)
    have nz := neg z (by simp)
    simp only [mem_insert, mem_singleton] at nx ny nz
    grind
  rcases lt_or_gt_of_ne ne with h|h
  · have := Nat.sub_add_cancel (show (fiber t).card ≤ 2 by omega)
    nlinarith
  · nlinarith

def collisions (p : ℕ) [Fact p.Prime] :=
  (D p ×ˢ D p).filter fun z => F z.1 = F z.2

def offDiag (p : ℕ) [Fact p.Prime] :=
  (collisions p).filter fun z => z.1^2 ≠ z.2^2

lemma circle {z : ZMod p × ZMod p} (hz : z ∈ offDiag p) :
    z.1^2 + z.2^2 = 2 ∧ z.1 ≠ 1 := by
  obtain ⟨h,ne⟩ := mem_filter.mp hz
  have eq := (mem_filter.mp h).2
  unfold F at eq
  have hsum : z.1^2 + z.2^2 = 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact (ne (sub_left_inj.mp e)).elim
    · linear_combination e
  refine ⟨hsum, fun e => ne ?_⟩
  rw [e] at hsum ⊢
  linear_combination -hsum

lemma off_bound (hp : 5 ≤ p) : (offDiag p).card ≤ p := by
  let slope := fun z : ZMod p × ZMod p => (z.2-1)/(z.1-1)
  have root (z : ZMod p × ZMod p) (hz : z ∈ offDiag p) (m : ZMod p) (hm : slope z = m) :
      z.2 - 1 = m*(z.1-1) ∧ (1+m^2)*(z.1-1) = -2*(1+m) := by
    obtain ⟨eq, ne⟩ := circle hz
    have hs := (div_eq_iff (sub_ne_zero.mpr ne)).mp hm
    refine ⟨hs,mul_left_cancel₀ (sub_ne_zero.mpr ne) ?_⟩
    linear_combination eq - (z.2 + 1 + m*(z.1-1))*hs
  have inj : Set.InjOn slope (offDiag p) := by
    intro u hu v hv e
    obtain ⟨a,b⟩ := root u hu _ e
    obtain ⟨c,d⟩ := root v hv _ rfl
    have ne : 1 + slope v ^ 2 ≠ 0 := by
      intro h
      rw [h,zero_mul,eq_comm] at d
      have hh := (mul_eq_zero.mp d).resolve_left (neg_ne_zero.mpr (two_ne hp))
      apply two_ne hp
      linear_combination h + (1-slope v)*hh
    have he := mul_left_cancel₀ ne (b.trans d.symm)
    exact Prod.ext (sub_left_inj.mp he) (sub_left_inj.mp (a.trans (by rw [he,c])))
  simpa [ZMod.card] using card_le_card_of_injOn (t := univ) slope (by simp [Set.MapsTo]) inj

lemma collision_bound (hp : 5 ≤ p) : (collisions p).card ≤ 2*(D p).card + p := by
  let A := (D p).image fun x => (x,x)
  let B := (D p).image fun x => (x,-x)
  have sub : collisions p ⊆ (A ∪ B) ∪ offDiag p := by
    intro z hz
    by_cases h : z.1^2 = z.2^2
    · have h1 := (mem_product.mp (mem_filter.mp hz).1).1
      apply mem_union_left
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
      · exact mem_union_left _ (mem_image.mpr ⟨_,h1,Prod.ext rfl e⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,h1,Prod.ext rfl (by simp [e])⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have ha : A.card ≤ (D p).card := card_image_le
  have hb : B.card ≤ (D p).card := card_image_le
  have := card_le_card sub
  have := card_union_le (A ∪ B) (offDiag p)
  have := card_union_le A B
  have := off_bound hp
  omega

lemma image_bound (hp : 5 ≤ p) : 3*p ≤ 8*(values p).card + 4 := by
  have hD : (D p).card = p-1 := by simp [D,ZMod.card]
  have e : (D p).card = ∑ t ∈ values p, (fiber t).card :=
    card_eq_sum_card_fiberwise (f := F) (fun x _ => mem_image.mpr ⟨x,mem_univ _,rfl⟩)
  have e2 : (collisions p).card = ∑ t ∈ values p, (fiber t).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun z => F z.1) (t := values p)
      (fun z _ => mem_image.mpr ⟨z.1,mem_univ _,rfl⟩)]
    apply sum_congr rfl
    intro t _
    rw [sq, ← card_product]
    congr 1
    ext z
    simp only [collisions,fiber,mem_filter,mem_product]
    grind
  have h := sum_le_sum (s := values p) (fun t _ => fiber_bound hp t)
  rw [← mul_sum, ← e, sum_add_distrib, ← e2, sum_const, smul_eq_mul] at h
  have := collision_bound hp
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
private lemma seven : @Covers 7 ⟨by decide⟩ := by
  unfold Covers
  decide +kernel

private lemma size5 : 5+4 ≤ 3*(@values 5 ⟨by decide⟩).card := by decide +kernel
private lemma size11 : 11+4 ≤ 3*(@values 11 ⟨by decide⟩).card := by decide +kernel
private lemma size13 : 13+4 ≤ 3*(@values 13 ⟨by decide⟩).card := by decide +kernel
private lemma size17 : 17+4 ≤ 3*(@values 17 ⟨by decide⟩).card := by decide +kernel
private lemma size19 : 19+4 ≤ 3*(@values 19 ⟨by decide⟩).card := by decide +kernel
private lemma size23 : 23+4 ≤ 3*(@values 23 ⟨by decide⟩).card := by decide +kernel
private lemma size29 : 29+4 ≤ 3*(@values 29 ⟨by decide⟩).card := by decide +kernel
private lemma size31 : 31+4 ≤ 3*(@values 31 ⟨by decide⟩).card := by decide +kernel
private lemma size37 : 37+4 ≤ 3*(@values 37 ⟨by decide⟩).card := by decide +kernel
private lemma size41 : 41+4 ≤ 3*(@values 41 ⟨by decide⟩).card := by decide +kernel
private lemma size43 : 43+4 ≤ 3*(@values 43 ⟨by decide⟩).card := by decide +kernel

theorem prime_cover (hp : 5 ≤ p) : Covers p := by
  by_cases h : 44 ≤ p
  · exact cover_of_size hp (by have := image_bound hp; omega)
  have he : Nat.Prime p := Fact.out
  by_cases h7 : p = 7
  · subst p
    exact seven
  apply cover_of_size hp
  have h' : p ≤ 43 := by omega
  interval_cases p <;> first
    | contradiction
    | exact size5
    | exact size11
    | exact size13
    | exact size17
    | exact size19
    | exact size23
    | exact size29
    | exact size31
    | exact size37
    | exact size41
    | exact size43

#print axioms prime_cover
end PentLocal
