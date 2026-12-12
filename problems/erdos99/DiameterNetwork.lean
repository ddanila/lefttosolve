import Normals
import ConnectedNetwork

namespace Erdos99Local.Diameter
open Finset Network Indexed Connected
noncomputable section

variable {V T : Type*} [Fintype V] [Fintype T]

/-- Each matching endpoint is counted once. Both the terminal order
and connectivity are consequences of the hypotheses. -/
theorem comparison [Nonempty T] (w : V → V → ℝ)
    (a : T → V) (inj : Function.Injective a) (mate : T → T)
    (inv : ∀ i, mate (mate i) = i) (r : T → ℝ) (p : V → ℂ)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (active : ∀ i, (∃ j, 0 < w i j) ∨ ∃ k, a k = i)
    (D : ℝ) (big : 0 < D) (bound : ∀ i j, dist (p i) (p j) ≤ D)
    (diam : ∀ i, dist (p (a i)) (p (a (mate i))) = D)
    (wt : ∀ i, r (mate i) = r i) (rp : ∀ i, 0 < r i)
    (eq : ∀ (c : ℂ → ℝ), (c = Complex.re ∨ c = Complex.im) →
      ∀ g, form w g (c ∘ p) = ∑ i, r i * (c (p (a i)) - c (p (a (mate i)))) * g (a i))
    (f : V → ℝ) :
    ∑ i, r i * (f (a i) - f (a (mate i)))^2 ≤
      ∑ i, ∑ j, w i j * (f i - f j)^2 := by
  have pi : Function.Injective (p ∘ a) := by
    intro i j h
    by_contra ne
    change p (a i) = p (a j) at h
    have := sep _ _ (inj.ne ne)
    norm_num [h] at this
  obtain ⟨m,hm,e,flip,order⟩ := Normals.diam_order mate inv (p ∘ a) pi D big diam
    (fun i j => bound _ _)
  let A := a ∘ e
  have allv (i) : (∃ j, 0 < w i j) ∨ ∃ k, A k = i := by
    rcases active i with h|⟨t,ht⟩
    · exact .inl h
    exact .inr ⟨e.symm t,by simp [A,ht]⟩
  have length (i) : dist (p (A i)) (p (A (opp i))) = D := by simp [A,flip,diam]
  have term (i) : ∃ t, ∀ v, dist (p v) (p t) ≤ dist (p (A i)) (p t) :=
    ⟨A (opp i),fun v => (bound v _).trans_eq (length i).symm⟩
  have diff (i) : p (A i) ≠ p (A (opp i)) := dist_pos.mp (by rw [length]; exact big)
  have weight (i) : (r ∘ e) (opp i) = (r ∘ e) i := by simp [flip,wt]
  have equ : Equilibrium w A (r ∘ e) p := by
    intro c hc g
    rw [eq c hc,← Equiv.sum_comp e (fun i => r i * (c (p (a i)) - c (p (a (mate i)))) * g (a i))]
    simp [A,flip]
  have conn := connected w A (r ∘ e) p sep unit sym pos allv term diff order weight
    (fun i => rp _) equ
  have h := stress_bound w A (r ∘ e) p sep unit sym pos conn term diff order weight
    (fun i => rp _) equ f
  rw [← Equiv.sum_comp e (fun i => r i * (f (a i) - f (a (mate i)))^2)]
  simpa only [A,Function.comp_apply,flip] using h

theorem active_bound (w d : V → V → ℝ) (p : V → ℂ)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (ds : ∀ i j, d i j = d j i) (dp : ∀ i j, 0 ≤ d i j)
    (active : ∀ i, (∃ j, 0 < w i j) ∨ ∃ j, 0 < d i j)
    (D : ℝ) (big : 0 < D) (bound : ∀ i j, dist (p i) (p j) ≤ D)
    (diam : ∀ i j, 0 < d i j → dist (p i) (p j) = D)
    (unique : ∀ i j k, 0 < d i j → 0 < d i k → j = k)
    (eq : ∀ (c : ℂ → ℝ), (c = Complex.re ∨ c = Complex.im) →
      ∀ g, form w g (c ∘ p) = form d g (c ∘ p)) (f : V → ℝ) :
    form d f f ≤ form w f f := by
  classical
  let S := univ.filter (fun i => ∃ j, 0 < d i j)
  have mem (i) : i ∈ S ↔ ∃ j, 0 < d i j := by simp [S]
  have pick (i : S) : ∃ j : S, 0 < d i.val j.val := by
    obtain ⟨j,hj⟩ := (mem i).mp i.property
    exact ⟨⟨j,(mem j).mpr ⟨i.val,by rw [ds]; exact hj⟩⟩,hj⟩
  choose b hb using pick
  let r := fun i : S => d i.val (b i).val
  have inv (i) : b (b i) = i := Subtype.ext (unique _ _ _ (hb (b i)) (by rw [ds]; exact hb i))
  have wt (i) : r (b i) = r i := by unfold r; rw [inv,ds]
  have collapse (g : V → V → ℝ) :
      ∑ i, ∑ j, d i j * g i j = ∑ i : S, r i * g i.val (b i).val := by
    have reduce : ∑ i ∈ S, ∑ j, d i j * g i j = ∑ i, ∑ j, d i j * g i j := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      apply sum_eq_zero
      intro j _
      rw [le_antisymm (not_lt.mp (fun h => hi ((mem _).mpr ⟨j,h⟩))) (dp i j),zero_mul]
    rw [← reduce,← sum_attach]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (b i).val (mem_univ _)]
    intro j _ ne
    rw [le_antisymm (not_lt.mp (fun h => ne (unique _ _ _ h (hb i)))) (dp i j),zero_mul]
  have ener (c : V → V → ℝ) (cs : ∀ i j, c i j = c j i) :
      2 * form c f f = ∑ i, ∑ j, c i j * (f i-f j)^2 := by
    rw [green c cs]
    simp only [mul_assoc,← sq]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [ener d ds,ener w sym,collapse (fun i j => (f i-f j)^2)]
  by_cases ne : S.Nonempty
  · let inst : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    refine comparison w Subtype.val Subtype.val_injective b inv r p sep unit sym pos
      ?_ D big bound (fun i => diam _ _ (hb i)) wt hb ?_ f
    · intro i
      exact (active i).imp_right fun h => ⟨⟨i,(mem i).mpr h⟩,rfl⟩
    · intro c hc g
      rw [eq c hc]
      simp only [mul_assoc]
      refine Eq.trans ?_ (collapse (fun i j => (c (p i)-c (p j))*g i))
      simp only [form,lap,mul_sum,Function.comp_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · have empty : IsEmpty S := ⟨fun i => ne ⟨_,i.property⟩⟩
    rw [sum_of_isEmpty]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (pos i j) (sq_nonneg _)

theorem restrict_form (c : V → V → ℝ) (S : Finset V)
    (supp : ∀ i j, c i j ≠ 0 → i ∈ S ∧ j ∈ S) (f g : V → ℝ) :
    form c f g = form (fun i j : S => c i j) (fun i => f i) (fun i => g i) := by
  classical
  have cut (F : V → ℝ) (z : ∀ i, i ∉ S → F i = 0) : ∑ i, F i = ∑ i : S, F i := by
    have e := sum_subset (f := F) (subset_univ S) (fun i _ h => z i h)
    rw [← e,← sum_attach]
    rfl
  have row (i) : lap c g i = ∑ j : S, c i j * (g i - g j) := by
    apply cut
    intro j hj
    rw [show c i j = 0 by by_contra h; exact hj (supp i j h).2,zero_mul]
  unfold form
  rw [cut (fun i => f i * lap c g i)]
  · exact sum_congr rfl fun i _ => by rw [row]; rfl
  intro i hi
  apply mul_eq_zero_of_right
  exact sum_eq_zero fun j _ => by rw [show c i j = 0 by by_contra h; exact hi (supp i j h).1,zero_mul]

theorem bound (w d : V → V → ℝ) (p : V → ℂ)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (ds : ∀ i j, d i j = d j i) (dp : ∀ i j, 0 ≤ d i j)
    (D : ℝ) (big : 0 < D) (upper : ∀ i j, dist (p i) (p j) ≤ D)
    (diam : ∀ i j, 0 < d i j → dist (p i) (p j) = D)
    (unique : ∀ i j k, 0 < d i j → 0 < d i k → j = k)
    (eq : ∀ (c : ℂ → ℝ), (c = Complex.re ∨ c = Complex.im) →
      ∀ g, form w g (c ∘ p) = form d g (c ∘ p)) (f : V → ℝ) :
    form d f f ≤ form w f f := by
  classical
  let S := univ.filter (fun i => (∃ j, 0 < w i j) ∨ ∃ j, 0 < d i j)
  have sw (i j) (ne : w i j ≠ 0) : i ∈ S ∧ j ∈ S := by
    have h := (pos i j).lt_of_ne (Ne.symm ne)
    exact ⟨mem_filter.mpr ⟨mem_univ _,.inl ⟨j,h⟩⟩,
      mem_filter.mpr ⟨mem_univ _,.inl ⟨i,by rw [sym]; exact h⟩⟩⟩
  have sd (i j) (ne : d i j ≠ 0) : i ∈ S ∧ j ∈ S := by
    have h := (dp i j).lt_of_ne (Ne.symm ne)
    exact ⟨mem_filter.mpr ⟨mem_univ _,.inr ⟨j,h⟩⟩,
      mem_filter.mpr ⟨mem_univ _,.inr ⟨i,by rw [ds]; exact h⟩⟩⟩
  rw [restrict_form w S sw,restrict_form d S sd]
  refine active_bound _ _ (fun i : S => p i)
    (fun i j ne => sep _ _ (fun h => ne (Subtype.ext h))) (fun _ _ => unit _ _)
    (fun _ _ => sym _ _) (fun _ _ => pos _ _) (fun _ _ => ds _ _) (fun _ _ => dp _ _) ?_
    D big (fun _ _ => upper _ _) (fun _ _ => diam _ _)
    (fun _ _ _ a b => Subtype.ext (unique _ _ _ a b)) ?_ _
  · intro i
    rcases (mem_filter.mp i.property).2 with ⟨j,h⟩|⟨j,h⟩
    · exact .inl ⟨⟨j,(sw _ _ h.ne').2⟩,h⟩
    · exact .inr ⟨⟨j,(sd _ _ h.ne').2⟩,h⟩
  · intro c hc g
    let G := fun i => if h : i ∈ S then g ⟨i,h⟩ else 0
    have ext : (fun i : S => G i) = g := by funext i; simp [G,i.property]
    have h := eq c hc G
    rw [restrict_form w S sw,restrict_form d S sd,ext] at h
    exact h

#print axioms bound
end
end Erdos99Local.Diameter
