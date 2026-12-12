import Mathlib

namespace Erdos99Local.Polygon

open Finset
variable {V : Type*} [Fintype V]

noncomputable def load (M : V → V → ℝ) (h : V → ℝ) (i : V) :=
  ∑ j, M i j * h j

noncomputable def energy (M : V → V → ℝ) (f g : V → ℝ) :=
  ∑ i, f i * load M g i

theorem swap (M : V → V → ℝ) (sym : ∀ i j, M i j = M j i)
    (f g : V → ℝ) : energy M f g = energy M g f := by
  simp only [energy, load, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym i j]; ring

theorem subtract (M : V → V → ℝ) (f g h : V → ℝ) (c : ℝ) :
    energy M f (g - c • h) = energy M f g - c * energy M f h := by
  simp only [energy, load, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    mul_sum, sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Only the old and new heights against the load of the removed fold
are needed. There is no need to store a triangulation. -/
theorem peel_step (M : V → V → ℝ) (sym : ∀ i j, M i j = M j i)
    (f h : V → ℝ) (c : ℝ) :
    energy M f f = energy M (f - c • h) (f - c • h) +
      c * (energy M f h + energy M (f - c • h) h) := by
  rw [subtract, swap M sym (f - c • h) f, subtract]
  ring

theorem shift (M : V → V → ℝ) (sym : ∀ i j, M i j = M j i)
    (f h : V → ℝ) (c : ℝ) (null : ∀ i, load M h i = 0) :
    energy M f f = energy M (f - c • h) (f - c • h) := by
  rw [peel_step M sym f h c]
  simp [energy, null]

variable [LinearOrder V]

/-- With zero heights at the ends, a positive vertex lies in a positive
run bounded by two zero vertices. -/
theorem positive_run [OrderBot V] [OrderTop V] (f : V → ℝ)
    (pos : ∀ i, 0 ≤ f i) (lo : f ⊥ = 0) (hi : f ⊤ = 0)
    (x : V) (hx : 0 < f x) :
    ∃ a b, a < x ∧ x < b ∧ f a = 0 ∧ f b = 0 ∧
      ∀ i, a < i → i < b → 0 < f i := by
  classical
  let L := univ.filter (fun i => i ≤ x ∧ f i = 0)
  let R := univ.filter (fun i => x ≤ i ∧ f i = 0)
  obtain ⟨a, ha, left⟩ := exists_max_image L id ⟨⊥, by simp [L,lo]⟩
  obtain ⟨b, hb, right⟩ := exists_min_image R id ⟨⊤, by simp [R,hi]⟩
  obtain ⟨ax, za⟩ := (mem_filter.mp ha).2
  obtain ⟨xb, zb⟩ := (mem_filter.mp hb).2
  refine ⟨a,b,ax.lt_of_ne ?_,xb.lt_of_ne ?_,za,zb,?_⟩
  · exact fun e => hx.ne' (e ▸ za)
  · exact fun e => hx.ne' (e.symm ▸ zb)
  · intro i ai ib
    apply (pos i).lt_of_ne
    intro z
    rcases le_total i x with h|h
    · exact ai.not_ge (left i (mem_filter.mpr ⟨mem_univ _, h, z.symm⟩))
    · exact ib.not_ge (right i (mem_filter.mpr ⟨mem_univ _, h, z.symm⟩))

/-- For a cut from a to b, only a and b may be adjacent to an
interior vertex from the other side. -/
def Across (M : V → V → ℝ) : Prop :=
  ∀ a b i j, a < i → i < b → (j < a ∨ b < j) → 0 ≤ M i j

/-- An affine function vanishing on a chord, positive on the open
interval and nonpositive everywhere else. -/
structure Cut (M : V → V → ℝ) (a b : V) (d : V → ℝ) : Prop where
  null : ∀ i, load M d i = 0
  left : d a = 0
  right : d b = 0
  inside : ∀ i, a < i → i < b → 0 < d i
  outside : ∀ i, (i < a ∨ b < i) → d i ≤ 0

noncomputable def fold (d : V → ℝ) (i : V) := max (d i) 0

theorem fold_pos {M : V → V → ℝ} {a b : V} {d : V → ℝ}
    (cut : Cut M a b d) (i : V) :
    0 < fold d i ↔ a < i ∧ i < b := by
  simp only [fold, lt_max_iff, lt_self_iff_false, or_false]
  constructor
  · intro h
    have ne : i ≠ a := fun e => h.ne' (e.symm ▸ cut.left)
    have ne' : i ≠ b := fun e => h.ne' (e.symm ▸ cut.right)
    exact ⟨lt_of_not_ge fun l => h.not_ge (cut.outside i (.inl (l.lt_of_ne ne))),
      lt_of_not_ge fun l => h.not_ge (cut.outside i (.inr (l.lt_of_ne ne'.symm)))⟩
  · rintro ⟨ai,ib⟩
    exact cut.inside i ai ib

theorem fold_load {M : V → V → ℝ} (sym : ∀ i j, M i j = M j i)
    (across : Across M) {a b : V} {d : V → ℝ} (cut : Cut M a b d)
    (i : V) (ia : i ≠ a) (ib : i ≠ b) : 0 ≤ load M (fold d) i := by
  by_cases mid : a < i ∧ i < b
  · rw [← cut.null i]
    apply sum_le_sum
    intro j _
    rcases lt_trichotomy j a with ja | ja | ja
    · exact mul_le_mul_of_nonneg_left (le_max_left ..) (across a b i j mid.1 mid.2 (.inl ja))
    · simp [ja, fold, cut.left]
    rcases lt_trichotomy j b with jb | jb | jb
    · rw [fold, max_eq_left (cut.inside j ja jb).le]
    · simp [jb, fold, cut.right]
    · exact mul_le_mul_of_nonneg_left (le_max_left ..) (across a b i j mid.1 mid.2 (.inr jb))
  · have side : i < a ∨ b < i := by
      by_contra! h
      exact mid ⟨h.1.lt_of_ne ia.symm,h.2.lt_of_ne ib⟩
    apply sum_nonneg
    intro j _
    rcases (le_max_right (d j) 0).eq_or_lt with hz | hp
    · simp [fold, ← hz]
    · obtain ⟨aj,jb⟩ := (fold_pos cut j).mp hp
      exact mul_nonneg (by rw [sym]; exact across a b j i aj jb side) hp.le

theorem fold_work {M : V → V → ℝ} (sym : ∀ i j, M i j = M j i)
    (across : Across M) {a b : V} {d : V → ℝ} (cut : Cut M a b d)
    (f : V → ℝ) (pos : ∀ i, 0 ≤ f i) (ha : f a = 0) (hb : f b = 0) :
    0 ≤ energy M f (fold d) := by
  apply sum_nonneg
  intro i _
  by_cases ia : i = a
  · simp [ia,ha]
  by_cases ib : i = b
  · simp [ib,hb]
  exact mul_nonneg (pos i) (fold_load sym across cut i ia ib)

variable [OrderBot V] [OrderTop V]

/-- Peel a fold on a positive run at the minimum height ratio.
The residual heights are nonnegative and have smaller support. -/
theorem anchored_energy (M : V → V → ℝ) (sym : ∀ i j, M i j = M j i)
    (across : Across M) (cuts : ∀ a b, a < b → ∃ d, Cut M a b d)
    (f : V → ℝ) (pos : ∀ i, 0 ≤ f i) (lo : f ⊥ = 0) (hi : f ⊤ = 0) :
    0 ≤ energy M f f := by
  classical
  let supp (v : V → ℝ) := univ.filter (fun i => 0 < v i)
  have mem (v : V → ℝ) (i : V) : i ∈ supp v ↔ 0 < v i := by simp [supp]
  induction f using WellFounded.induction (measure (fun v => (supp v).card)).wf with
  | h f ih =>
    by_cases nonempty : ∃ i, 0 < f i
    · obtain ⟨x,hx⟩ := nonempty
      obtain ⟨a,b,ax,xb,ha,hb,run⟩ := positive_run f pos lo hi x hx
      obtain ⟨d,hd⟩ := cuts a b (ax.trans xb)
      have good (i : V) (hp : 0 < fold d i) : 0 < f i :=
        (fold_pos hd i).mp hp |>.elim (run i)
      have ex : (supp (fold d)).Nonempty :=
        ⟨x,(mem _ x).mpr ((fold_pos hd x).mpr ⟨ax,xb⟩)⟩
      obtain ⟨k,hk,hmin⟩ := exists_min_image (supp (fold d)) (fun i => f i / fold d i) ex
      have pk := (mem _ k).mp hk
      let c := f k / fold d k
      let g := f - c • fold d
      have cp : 0 ≤ c := div_nonneg (pos k) pk.le
      have val (i : V) : g i = f i - c * fold d i := rfl
      have le (i : V) : g i ≤ f i := by
        rw [val]
        exact sub_le_self _ (mul_nonneg cp (le_max_right ..))
      have gp (i : V) : 0 ≤ g i := by
        rw [val]
        rcases (le_max_right (d i) 0).eq_or_lt with hz | hp
        · simpa [fold, ← hz] using pos i
        · exact sub_nonneg.mpr ((le_div_iff₀ hp).mp (hmin i ((mem _ i).mpr hp)))
      have gz (i : V) (h : f i = 0) : g i = 0 :=
        le_antisymm ((le i).trans_eq h) (gp i)
      have gk : g k = 0 := by rw [val]; simp [c, div_mul_cancel₀ _ pk.ne']
      have small : supp g ⊂ supp f := by
        constructor
        · intro i h
          exact (mem f i).mpr (((mem g i).mp h).trans_le (le i))
        · intro h
          exact ((mem g k).mp (h ((mem f k).mpr (good k pk)))).ne' gk
      have lower := ih g (card_lt_card small) gp (gz _ lo) (gz _ hi)
      rw [peel_step M sym f (fold d) c]
      exact add_nonneg lower (mul_nonneg cp (add_nonneg
        (fold_work sym across hd f pos ha hb)
        (fold_work sym across hd g gp (gz _ ha) (gz _ hb))))
    · push Not at nonempty
      have hz : f = 0 := funext fun i => le_antisymm (nonempty i) (pos i)
      simp [hz, energy]

/-- After subtracting an affine interpolant at the first and last
vertices, an affine tilt about that edge makes all heights nonnegative. -/
theorem polygon_energy (M : V → V → ℝ) (sym : ∀ i j, M i j = M j i)
    (across : Across M) (cuts : ∀ a b, a < b → ∃ d, Cut M a b d)
    (endpoints : (⊥ : V) < ⊤)
    (interp : ∀ x y : ℝ, ∃ l : V → ℝ, l ⊥ = x ∧ l ⊤ = y ∧ ∀ i, load M l i = 0)
    (f : V → ℝ) : 0 ≤ energy M f f := by
  obtain ⟨l,lo,hi,hl⟩ := interp (f ⊥) (f ⊤)
  obtain ⟨d,hd⟩ := cuts ⊥ ⊤ endpoints
  let g := f - (1:ℝ) • l
  let c := ∑ i, |g i| / d i
  have gl : g ⊥ = 0 := by simp [g,lo]
  have gh : g ⊤ = 0 := by simp [g,hi]
  rw [shift M sym f l 1 hl, shift M sym g d (-c) hd.null]
  apply anchored_energy M sym across cuts
  · intro i
    by_cases bot : i = ⊥
    · simp [bot, gl, hd.left]
    by_cases top : i = ⊤
    · simp [top, gh, hd.right]
    have dp := hd.inside i (bot_lt_iff_ne_bot.mpr bot) (lt_top_iff_ne_top.mpr top)
    have nn (j : V) : 0 ≤ d j := by
      rcases eq_or_ne j ⊥ with rfl'|h
      · simp [rfl',hd.left]
      rcases eq_or_ne j ⊤ with rfl'|h'
      · simp [rfl',hd.right]
      exact (hd.inside j (bot_lt_iff_ne_bot.mpr h) (lt_top_iff_ne_top.mpr h')).le
    have le : |g i| / d i ≤ c :=
      single_le_sum (f := fun j => |g j| / d j)
        (fun j _ => div_nonneg (abs_nonneg _) (nn j)) (mem_univ i)
    change 0 ≤ g i - -c * d i
    linarith [(div_le_iff₀ dp).mp le, neg_le_abs (g i)]
  · simp [gl, hd.left]
  · simp [gh, hd.right]

noncomputable def turn (x y : V → ℝ) (a i b : V) :=
  (x i - x a) * (y b - y a) - (y i - y a) * (x b - x a)

omit [LinearOrder V] [OrderBot V] [OrderTop V] in
theorem affine_load (M : V → V → ℝ) (x y : V → ℝ)
    (row : ∀ i, ∑ j, M i j = 0)
    (hx : ∀ i, load M x i = 0) (hy : ∀ i, load M y i = 0)
    (a b c : ℝ) (i : V) :
    load M (fun j => a*x j + b*y j + c) i = 0 := by
  calc
    _ = a * load M x i + b * load M y i + c * ∑ j, M i j := by
      simp only [load, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = 0 := by simp [hx,hy,row]

/-- A symmetric stress matrix of a strictly convex polygon is positive
semidefinite when its off-diagonal entries on diagonals are nonnegative.
The vertex order starts at an arbitrary boundary edge. -/
theorem convex_stress (M : V → V → ℝ) (sym : ∀ i j, M i j = M j i)
    (across : Across M) (x y : V → ℝ)
    (strict : ∀ a i b, a < i → i < b → 0 < turn x y a i b)
    (ends : (⊥ : V) < ⊤) (different : x ⊥ ≠ x ⊤ ∨ y ⊥ ≠ y ⊤)
    (row : ∀ i, ∑ j, M i j = 0)
    (hx : ∀ i, load M x i = 0) (hy : ∀ i, load M y i = 0)
    (f : V → ℝ) : 0 ≤ energy M f f := by
  refine polygon_energy M sym across ?_ ends ?_ f
  · intro a b ab
    refine ⟨fun i => turn x y a i b, ?_, ?_, ?_, fun i ai ib => strict a i b ai ib, ?_⟩
    · intro i
      convert affine_load M x y row hx hy (y b - y a) (x a - x b)
        (y a * x b - x a * y b) i using 2
      funext j
      unfold turn
      ring
    · simp [turn]
    · unfold turn
      ring
    · intro i outside
      rcases outside with ia|bi
      · have ht := strict i a b ia ab
        unfold turn at *
        linarith
      · have ht := strict a b i ab bi
        unfold turn at *
        linarith
  · intro u v
    rcases different with ne|ne
    · let c := (v-u)/(x ⊤ - x ⊥)
      refine ⟨fun j => c*x j + 0*y j + (u-c*x ⊥), by ring, ?_,
        affine_load M x y row hx hy c 0 (u-c*x ⊥)⟩
      have eq : c * (x ⊤ - x ⊥) = v-u := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
      linarith
    · let c := (v-u)/(y ⊤ - y ⊥)
      refine ⟨fun j => 0*x j + c*y j + (u-c*y ⊥), by ring, ?_,
        affine_load M x y row hx hy 0 c (u-c*y ⊥)⟩
      have eq : c * (y ⊤ - y ⊥) = v-u := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
      linarith

#print axioms convex_stress
end Erdos99Local.Polygon
