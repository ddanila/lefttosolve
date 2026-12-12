import Mathlib

namespace Erdos99Local.Crossing
open Complex Relation
open scoped Real
noncomputable section

def view (z a b : ℂ) : ℝ := arg ((b-z)/(a-z))

theorem acute {z a b : ℂ} (ha : 1 ≤ dist a z) (hb : 1 ≤ dist b z) (edge : dist a b = 1) :
    |view z a b| < π / 2 := by
  apply abs_arg_lt_pi_div_two_iff.mpr
  left
  rw [div_re, ← add_div]
  have low (x : ℂ) (h : 1 ≤ dist x z) : 1 ≤ normSq (x-z) := by
    rw [normSq_eq_norm_sq, ← dist_eq_norm]
    nlinarith
  refine div_pos ?_ (by linarith [low a ha])
  have high := normSq_sub (b-z) (a-z)
  rw [sub_sub_sub_cancel_right, normSq_eq_norm_sq (b-a), ← dist_eq_norm,
      dist_comm,edge,mul_re,conj_re,conj_im] at high
  linarith [low a ha, low b hb]

theorem add_arg {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    arg (v/u) = arg v - arg u := by
  have lu := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  have lv := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv))
  have un : u ≠ 0 := by rintro rfl; simp at hu
  have vn : v ≠ 0 := by rintro rfl; simp at hv
  rw [← arg_coe_angle_toReal_eq_arg (v/u),arg_div_coe_angle vn un,← Real.Angle.coe_sub]
  exact Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith, by linarith⟩

/-- Two directions lie strictly inside the same open half-plane. -/
theorem phase {z a b n : ℂ}
    (ha : 0 < ((a-z)/n).re) (hb : 0 < ((b-z)/n).re) :
    view z a b = arg ((b-z)/n) - arg ((a-z)/n) := by
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  rw [← add_arg ha hb,div_div_div_cancel_right₀ hn]
  rfl

/-- Around a cell of the product of two disjoint contact paths, no
multiple of a full turn can be lost when taking principal arguments. -/
theorem cell {a b c d : ℂ}
    (ac : 1 ≤ dist a c) (ad : 1 ≤ dist a d)
    (bc : 1 ≤ dist b c) (bd : 1 ≤ dist b d)
    (ab : dist a b = 1) (cd : dist c d = 1) :
    view d a b - view c a b = view b c d - view a c d := by
  have ne {x y : ℂ} (h : 1 ≤ dist x y) : x - y ≠ 0 :=
    sub_ne_zero.mpr (dist_pos.mp (by linarith))
  have double {x y z u v w : ℂ}
      (xz : 1 ≤ dist x z) (yz : 1 ≤ dist y z) (xy : dist x y = 1)
      (uw : 1 ≤ dist u w) (vw : 1 ≤ dist v w) (uv : dist u v = 1) :
      view z x y + view w u v = arg (((y-z)/(x-z))*((v-w)/(u-w))) := by
    have h := abs_lt.mp (acute xz yz xy)
    have k := abs_lt.mp (acute uw vw uv)
    apply Eq.symm
    apply Complex.arg_mul (div_ne_zero (ne yz) (ne xz)) (div_ne_zero (ne vw) (ne uw))
    change view z x y + view w u v ∈ Set.Ioc (-π) π
    constructor <;> linarith
  have ca : 1 ≤ dist c a := by rw [dist_comm]; exact ac
  have da : 1 ≤ dist d a := by rw [dist_comm]; exact ad
  have cb : 1 ≤ dist c b := by rw [dist_comm]; exact bc
  have db : 1 ≤ dist d b := by rw [dist_comm]; exact bd
  rw [sub_eq_sub_iff_add_eq_add, double ad bd ab ca da cd, double cb db cd ac bc ab]
  congr 1
  rw [show d-a = -(a-d) by ring, show c-a = -(a-c) by ring,
      show d-b = -(b-d) by ring, show c-b = -(b-c) by ring]
  field_simp [ne ad,ne ac,ne bc]

variable {V : Type*} (p : V → ℂ) (w : V → V → ℝ)

def Exposed (U : Set V) (z : V) : Prop :=
  ∃ n : ℂ, ∀ i ∈ U, 0 < ((p i - p z)/n).re

theorem telescope {U : Set V} {z x a b : V} (hz : Exposed p U z)
    (hx : x ∈ U) (ha : a ∈ U) (hb : b ∈ U) :
    view (p z) (p x) (p b) = view (p z) (p x) (p a) + view (p z) (p a) (p b) := by
  obtain ⟨n,h⟩ := hz
  rw [phase (h x hx) (h b hb),phase (h x hx) (h a ha),phase (h a ha) (h b hb)]
  ring

/-- Add one column at a time. F measures the accumulated turn along
the second path as viewed from each vertex of the first set. -/
theorem sweep {U W : Set V} {x s y d : V}
    (unit : ∀ a b, 0 < w a b → dist (p a) (p b) = 1)
    (apart : ∀ a ∈ U, ∀ c ∈ W, 1 ≤ dist (p a) (p c))
    (hy : y ∈ W)
    (ex : Exposed p W x) (es : Exposed p W s)
    (path : ReflTransGen (fun a b => 0 < w a b ∧ b ∈ W) y d) :
    d ∈ W ∧ ∃ F : V → ℝ,
      F x = view (p x) (p y) (p d) ∧ F s = view (p s) (p y) (p d) ∧
      ∀ a ∈ U, ∀ b ∈ U, 0 < w a b →
        view (p d) (p a) (p b) - view (p y) (p a) (p b) = F b - F a := by
  induction path with
  | refl => exact ⟨hy,fun _ => 0,by simp [view],by simp [view],by simp⟩
  | @tail c d _ h ih =>
    obtain ⟨hc,F,hxF,hsF,H⟩ := ih
    refine ⟨h.2,fun i => F i + view (p i) (p c) (p d),?_,?_,?_⟩
    · dsimp only; rw [hxF, telescope p ex hy hc h.2]
    · dsimp only; rw [hsF, telescope p es hy hc h.2]
    · intro a ha b hb ab
      linarith [H a ha b hb ab, cell (apart a ha c hc) (apart a ha d h.2)
        (apart b hb c hc) (apart b hb d h.2) (unit a b ab) (unit c d h.1)]

theorem path_sum {U : Set V} {x s y d : V} (F : V → ℝ)
    (ey : Exposed p U y) (ed : Exposed p U d) (hx : x ∈ U)
    (H : ∀ a ∈ U, ∀ b ∈ U, 0 < w a b →
      view (p d) (p a) (p b) - view (p y) (p a) (p b) = F b - F a)
    (path : ReflTransGen (fun a b => 0 < w a b ∧ b ∈ U) x s) :
    s ∈ U ∧ view (p d) (p x) (p s) - view (p y) (p x) (p s) = F s - F x := by
  induction path with
  | refl => exact ⟨hx,by simp [view]⟩
  | @tail a b _ h ih =>
    refine ⟨h.2,?_⟩
    rw [telescope p ed hx ih.1 h.2, telescope p ey hx ih.1 h.2]
    linarith [ih.2,H a ih.1 b h.2 h.1]

def leftOf (a b c : ℂ) : Prop := 0 < ((b-a).re * (c-a).im - (b-a).im * (c-a).re)

theorem nonneg {z a b : ℂ} (h : leftOf z a b) : 0 ≤ view z a b := by
  apply arg_nonneg_iff.mpr
  rw [div_im, ← sub_div]
  unfold leftOf at h
  exact div_nonneg (by linarith) (normSq_nonneg _)

theorem neg {z a b : ℂ} (h : leftOf z b a) : view z a b < 0 := by
  apply arg_neg_iff.mpr
  rw [div_im, ← sub_div]
  unfold leftOf at h
  have ne : a-z ≠ 0 := by
    intro he
    rw [he] at h
    simp at h
  exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.mpr ne)

/-- Four exposed vertices in cyclic order x, y, s, d cannot be joined
by two disjoint contact paths from x to s and from y to d. -/
theorem intersect {x y s d : V}
    (sep : ∀ a b, a ≠ b → 1 ≤ dist (p a) (p b))
    (unit : ∀ a b, 0 < w a b → dist (p a) (p b) = 1)
    (exposed : ∀ z ∈ ({x,y,s,d} : Set V), Exposed p {i | i ≠ z} z)
    (ox : leftOf (p x) (p y) (p d)) (oy : leftOf (p y) (p s) (p x))
    (os : leftOf (p s) (p d) (p y)) (od : leftOf (p d) (p x) (p s))
    (U W : Set V)
    (first : x ∈ U ∧ ReflTransGen (fun a b => 0 < w a b ∧ b ∈ U) x s)
    (second : y ∈ W ∧ ReflTransGen (fun a b => 0 < w a b ∧ b ∈ W) y d) :
    ¬ Disjoint U W := by
  intro dis
  have hs : s ∈ U := by
    cases first.2 with
    | refl => exact first.1
    | tail _ h => exact h.2
  have sub (A B : Set V) (hab : Disjoint A B) (z : V)
      (hz : z ∈ ({x,y,s,d} : Set V)) (hzA : z ∈ A) : Exposed p B z := by
    obtain ⟨n,h⟩ := exposed z hz
    exact ⟨n, fun i hi => h i (show i ≠ z from fun e => Set.disjoint_left.mp hab hzA (e ▸ hi))⟩
  have apart (a) (ha : a ∈ U) (b) (hb : b ∈ W) :=
    sep a b (fun e => Set.disjoint_left.mp dis ha (e.symm ▸ hb))
  obtain ⟨hd,F,fx,fs,H⟩ := sweep p w unit apart second.1
    (sub U W dis x (by simp) first.1) (sub U W dis s (by simp) hs) second.2
  have eq := (path_sum p w F (sub W U dis.symm y (by simp) second.1)
    (sub W U dis.symm d (by simp) hd) first.1 H first.2).2
  rw [fx,fs] at eq
  linarith [nonneg ox,neg oy,neg os,nonneg od]

/-- A diametrical partner supplies the common direction for every
other vertex as seen from an endpoint. -/
theorem diameter_exposed (sep : ∀ a b, a ≠ b → 1 ≤ dist (p a) (p b))
    (z t : V) (big : ∀ i, dist (p i) (p t) ≤ dist (p z) (p t)) :
    Exposed p {i | i ≠ z} z := by
  refine ⟨p t - p z,?_⟩
  intro i hi
  have far := sep i z hi
  have pos : 0 < normSq (p i - p z) := by
    rw [normSq_eq_norm_sq, ← dist_eq_norm]
    nlinarith
  have ub : normSq (p i-p t) ≤ normSq (p t-p z) := by
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq,← dist_eq_norm,← dist_eq_norm,dist_comm (p t)]
    exact pow_le_pow_left₀ dist_nonneg (big i) _
  have eq := normSq_sub (p i-p z) (p t-p z)
  rw [sub_sub_sub_cancel_right,mul_re,conj_re,conj_im] at eq
  have dot : 0 < (p i-p z).re * (p t-p z).re + (p i-p z).im * (p t-p z).im := by
    linarith
  have nt : p t-p z ≠ 0 := by intro h; simp [h] at dot
  rw [div_re,← add_div]
  exact div_pos dot (normSq_pos.mpr nt)

#print axioms intersect
#print axioms diameter_exposed
end
end Erdos99Local.Crossing
