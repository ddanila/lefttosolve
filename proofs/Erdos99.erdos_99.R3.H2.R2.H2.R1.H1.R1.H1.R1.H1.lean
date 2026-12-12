import OMAReductions.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib
/-
# Nonnegative equilibrium stresses for contact and diameter constraints

Compare the two network energies using transfer currents on consecutive
boundary terminals. Telescoping complex arguments forces intersection
of alternating paths. The cyclic energy comparison uses a convex
polygon of weighted diameter vectors and induction on positive heights.
-/

namespace Erdos99Local

open Finset Relation

variable {V : Type*} [Fintype V]

/-- Paths that stay in a specified side of a cut. -/
def InsidePath (w : V → V → ℝ) (U : Set V) (x y : V) : Prop :=
  x ∈ U ∧ ReflTransGen (fun a b => 0 < w a b ∧ b ∈ U) x y

omit [Fintype V] in
theorem InsidePath.last {w : V → V → ℝ} {U : Set V} {x y : V}
    (p : InsidePath w U x y) : y ∈ U := by
  obtain ⟨hx, path⟩ := p
  cases path with
  | refl => exact hx
  | tail _ h => exact h.2

/-- At every level below its value, a vertex can reach the source
without dropping to the level. This allows flat regions of the potential. -/
theorem high_path (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (h : V → ℝ) (s : V)
    (sub : ∀ i, i ≠ s → ∑ j, w i j * (h i - h j) ≤ 0)
    (t : ℝ) (x : V) (hx : t < h x) :
    InsidePath w {i | t < h i} x s := by
  classical
  let U := {i | t < h i}
  let A := univ.filter (InsidePath w U x)
  have mem (i : V) : i ∈ A ↔ InsidePath w U x i := by simp [A]
  have base : x ∈ A := (mem x).mpr ⟨hx, .refl⟩
  obtain ⟨a, ha, maxa⟩ := exists_max_image A h ⟨x, base⟩
  have above : t < h a := hx.trans_le (maxa x base)
  by_contra bad
  have forward (i j : V) (hi : i ∈ A) (eq : h i = h a) (edge : 0 < w i j) :
      j ∈ A ∧ h j = h a := by
    have ne : i ≠ s := fun e => bad ((mem s).mp (e ▸ hi))
    have step (k : V) (hk : 0 < w i k) (gt : t < h k) : k ∈ A :=
      (mem k).mpr ⟨hx, ((mem i).mp hi).2.tail ⟨hk, gt⟩⟩
    have ub (k : V) (hk : 0 < w i k) : h k ≤ h a := by
      by_cases gt : t < h k
      · exact maxa k (step k hk gt)
      · linarith
    have lb : h a ≤ h j := by
      by_contra! less
      have pos : 0 < ∑ k, w i k * (h i - h k) := by
        apply sum_pos'
        · intro k _
          rcases (hw i k).eq_or_lt with he | hp
          · rw [← he, zero_mul]
          · exact mul_nonneg hp.le (sub_nonneg.mpr (eq.symm ▸ ub k hp))
        · exact ⟨j, mem_univ _, mul_pos edge (sub_pos.mpr (by linarith))⟩
      exact pos.not_ge (sub i ne)
    exact ⟨step j edge (above.trans_le lb), le_antisymm (ub j edge) lb⟩
  have reach (i : V) (p : ReflTransGen (fun a b => 0 < w a b) a i) :
      i ∈ A ∧ h i = h a := by
    induction p with
    | refl => exact ⟨ha,rfl⟩
    | tail _ he ih => exact forward _ _ ih.1 ih.2 he
  exact bad ((mem s).mp (reach s (conn a s)).1)

/-- The topological hypothesis says paths joining alternating pairs of
terminals meet. It also covers pairs that share an endpoint. -/
theorem boundary_current_sign (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (h : V → ℝ) (s d x y : V)
    (source : ∀ i, i ≠ s → ∑ j, w i j * (h i - h j) ≤ 0)
    (sink : ∀ i, i ≠ d → 0 ≤ ∑ j, w i j * (h i - h j))
    (crossing : ∀ U W, InsidePath w U x s → InsidePath w W y d → ¬ Disjoint U W) :
    h x - h y ≤ 0 := by
  by_contra! bad
  let t := (h x + h y) / 2
  have pos := high_path w hw conn h s source t x (by dsimp [t]; linarith)
  have neg := high_path w hw conn (fun i => -h i) d (by
    intro i hi
    simp_rw [neg_sub_neg, ← neg_sub (h i), mul_neg, sum_neg_distrib]
    exact neg_nonpos.mpr (sink i hi)) (-t) y (by dsimp [t]; linarith)
  apply crossing _ _ pos neg
  exact Set.disjoint_left.mpr fun i hi hj =>
    (show t < h i from hi).asymm (neg_lt_neg_iff.mp hj)

/-- If the transfer energy for matched currents is bounded by the
diagonal resistance energy, the signed stress is positive semidefinite.
The test potential h solves the network equation for the current
w i * (f (a i) - f (b i)). The mixed term is its weak formulation. -/
theorem matched_energy {I : Type*} [Fintype I] (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (a b : I → V) (w : I → ℝ)
    (f h : V → ℝ)
    (weak : (∑ i, ∑ j, c i j * (f i - f j) * (h i - h j)) =
      ∑ i, w i * (f (a i) - f (b i)) ^ 2)
    (transfer : (∑ i, ∑ j, c i j * (h i - h j) ^ 2) ≤
      ∑ i, w i * (f (a i) - f (b i)) ^ 2) :
    (∑ i, w i * (f (a i) - f (b i)) ^ 2) ≤
      ∑ i, ∑ j, c i j * (f i - f j) ^ 2 := by
  have sq : 0 ≤ ∑ i, ∑ j, (c i j * (f i - f j) ^ 2 +
      c i j * (h i - h j) ^ 2 - 2 * (c i j * (f i - f j) * (h i - h j))) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    nlinarith [mul_nonneg (hc i j) (sq_nonneg ((f i - f j) - (h i - h j)))]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at sq
  linarith

/-- Symmetrization preserves the boundary energy for an odd potential
on the boundary. The half-turn J is expressed by a permutation. -/
theorem odd_transfer (K : V → V → ℝ) (J : Equiv.Perm V)
    (z : V → ℝ) (odd : ∀ i, z (J i) = -z i) :
    (∑ i, ∑ j, z i * ((K i j + K (J i) (J j)) / 2) * z j) =
      ∑ i, ∑ j, z i * K i j * z j := by
  have reindex : (∑ i, ∑ j, z i * K (J i) (J j) * z j) =
      ∑ i, ∑ j, z i * K i j * z j := by
    calc
      _ = ∑ i, ∑ j, z (J i) * K (J i) (J j) * z (J j) := by
        simp_rw [odd]
        simp
      _ = ∑ i, ∑ j, z i * K i j * z j := by
        calc
          _ = ∑ i, ∑ j, z (J i) * K (J i) j * z j := by
            exact sum_congr rfl fun i _ => Equiv.sum_comp J (fun j => z (J i) * K (J i) j * z j)
          _ = _ := Equiv.sum_comp J (fun i => ∑ j, z i * K i j * z j)
  calc
    _ = ∑ i, ∑ j, (z i * K i j * z j + z i * K (J i) (J j) * z j) / 2 := by
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [← sum_div, sum_add_distrib, reindex]
      ring

end Erdos99Local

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

end
end Erdos99Local.Crossing

namespace Erdos99Local

open Crossing Relation

/-- Nonpositive transfer between two different directed boundary edges.
The cyclic order of the four terminals is x,y,s,d. The edges x→y
and s→d may also touch at either end. -/
theorem planar_current_sign {V : Type*} [Fintype V] (p : V → ℂ) (w : V → V → ℝ)
    (sep : ∀ a b, a ≠ b → 1 ≤ dist (p a) (p b))
    (unit : ∀ a b, 0 < w a b → dist (p a) (p b) = 1)
    (hw : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (h : V → ℝ) (s d x y : V)
    (source : ∀ i, i ≠ s → ∑ j, w i j * (h i - h j) ≤ 0)
    (sink : ∀ i, i ≠ d → 0 ≤ ∑ j, w i j * (h i - h j))
    (terminal : ∀ z ∈ ({x,y,s,d} : Set V), ∃ t, ∀ i, dist (p i) (p t) ≤ dist (p z) (p t))
    (order : x ≠ d → y ≠ s →
      leftOf (p x) (p y) (p d) ∧ leftOf (p y) (p s) (p x) ∧
      leftOf (p s) (p d) (p y) ∧ leftOf (p d) (p x) (p s)) :
    h x - h y ≤ 0 := by
  apply boundary_current_sign w hw conn h s d x y source sink
  intro U W first second
  by_cases touch : x = d
  · exact fun dis => Set.disjoint_left.mp dis first.1 (touch.symm ▸ second.last)
  by_cases other : y = s
  · exact fun dis => Set.disjoint_left.mp dis first.last (other ▸ second.1)
  obtain ⟨ox,oy,os,od⟩ := order touch other
  refine intersect p w sep unit ?_ ox oy os od U W first second
  intro z hz
  obtain ⟨t,ht⟩ := terminal z hz
  exact diameter_exposed p sep z t ht

end Erdos99Local

namespace Erdos99Local.Network

open Finset Relation
noncomputable section

variable {V : Type*} [Fintype V] (w : V → V → ℝ)

def lap (f : V → ℝ) (i : V) := ∑ j, w i j * (f i - f j)

def form (f g : V → ℝ) := ∑ i, f i * lap w g i

theorem green (sym : ∀ i j, w i j = w j i) (f g : V → ℝ) :
    2 * form w f g = ∑ i, ∑ j, w i j * (f i - f j) * (g i - g j) := by
  have swap : form w f g = ∑ i, ∑ j, f j * (w i j * (g j - g i)) := by
    rw [sum_comm]
    unfold form lap
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [sym i j]
  rw [two_mul]
  conv_lhs => rhs; rw [swap]
  simp only [form,lap,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem symmetric (sym : ∀ i j, w i j = w j i) (f g : V → ℝ) :
    form w f g = form w g f := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [green w sym,green w sym]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem balanced (sym : ∀ i j, w i j = w j i) (f : V → ℝ) : ∑ i, lap w f i = 0 := by
  have h := symmetric w sym (fun _ => 1) f
  simpa [form,lap] using h

theorem constant (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (f : V → ℝ) (hf : ∀ i, lap w f i = 0) : ∀ i j, f i = f j := by
  have z := (green w sym f f).symm
  simp only [form,hf,mul_zero,sum_const_zero, mul_assoc,← sq] at z
  have nn (i j : V) : 0 ≤ w i j * (f i - f j)^2 := mul_nonneg (pos i j) (sq_nonneg _)
  have row := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg (fun j _ => nn i j))).mp z
  intro i j
  induction conn i j with
  | refl => rfl
  | @tail a b _ hab ih =>
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => nn a j)).mp (row a (mem_univ _)) b (mem_univ _)
    exact ih.trans (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hab.ne')))

def pinned (s : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f i := lap w f i + f s
  map_add' f g := by
    ext i
    simp only [lap,Pi.add_apply,add_sub_add_comm (f i) (g i) (f _) (g _),mul_add,sum_add_distrib]
    ring
  map_smul' t f := by
    ext i
    simp only [lap,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_sub,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring

theorem pin_zero (sym : ∀ i j, w i j = w j i) (s : V) (f : V → ℝ)
    (h : ∑ i, pinned w s f i = 0) : f s = 0 := by
  let : Nonempty V := ⟨s⟩
  have e : ∑ i, (lap w f i + f s) = 0 := h
  rw [sum_add_distrib,balanced w sym,zero_add,sum_const,card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

/-- Every zero-sum injection admits a potential, normalized at s. -/
theorem solve (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j)
    (s : V) (b : V → ℝ) (hb : ∑ i, b i = 0) :
    ∃ f : V → ℝ, f s = 0 ∧ ∀ i, lap w f i = b i := by
  have inj : Function.Injective (pinned w s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f h
    have hz := pin_zero w sym s f (by simp [h])
    have harmonic (i) : lap w f i = 0 := by
      have eq : lap w f i + f s = 0 := congrFun h i
      simpa [hz] using eq
    funext i
    exact (constant w sym pos conn f harmonic i s).trans hz
  obtain ⟨f,h⟩ := (LinearMap.injective_iff_surjective.mp inj) b
  have hz := pin_zero w sym s f (by rw [h]; exact hb)
  refine ⟨f,hz,fun i => ?_⟩
  have eq : lap w f i + f s = b i := congrFun h i
  simpa [hz] using eq

def PairSource (s d : V) (f : V → ℝ) : Prop :=
  ∀ g, form w g f = g s - g d

theorem pair_exists (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun a b => 0 < w a b) i j) (s d : V) :
    ∃ f, PairSource w s d f := by
  classical
  let b := fun i => (if s = i then (1:ℝ) else 0) - (if d = i then 1 else 0)
  obtain ⟨f,_,h⟩ := solve w sym pos conn s b (by simp [b,sum_sub_distrib])
  refine ⟨f,fun g => ?_⟩
  simp [form,h,b,mul_sub,sum_sub_distrib]

theorem pair_sign {s d : V} {f : V → ℝ} (h : PairSource w s d f) :
    (∀ i, i ≠ s → lap w f i ≤ 0) ∧ (∀ i, i ≠ d → 0 ≤ lap w f i) := by
  classical
  have eq (i : V) : lap w f i = (if i = s then 1 else 0) - (if i = d then 1 else 0) := by
    simpa [form] using h (fun j => if i = j then 1 else 0)
  constructor
  · intro i hi
    rw [eq,if_neg hi]
    split <;> norm_num
  · intro i hi
    rw [eq,if_neg hi]
    split <;> norm_num

variable {I : Type*} (a b : I → V) (F : I → V → ℝ)

def transfer (i j : I) := F j (a i) - F j (b i)

theorem reciprocity (sym : ∀ i j, w i j = w j i)
    (h : ∀ i, PairSource w (a i) (b i) (F i)) (i j : I) :
    transfer a b F i j = transfer a b F j i := by
  exact ((h i (F j)).symm.trans (symmetric w sym _ _)).trans (h j (F i))

variable [Fintype I]

def potential (z : I → ℝ) (i : V) := ∑ k, z k * F k i

theorem superpose (h : ∀ i, PairSource w (a i) (b i) (F i)) (z : I → ℝ) (g : V → ℝ) :
    form w g (potential F z) = ∑ i, z i * (g (a i) - g (b i)) := by
  have eq (i : V) : lap w (potential F z) i = ∑ k, z k * lap w (F k) i := by
    simp only [lap,potential,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  calc
    _ = ∑ k, z k * form w g (F k) := by
      simp only [form,eq,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    _ = _ := sum_congr rfl fun k _ => by rw [h k]

theorem transfer_energy (h : ∀ i, PairSource w (a i) (b i) (F i)) (z : I → ℝ) :
    form w (potential F z) (potential F z) =
    ∑ i, ∑ j, z i * transfer a b F i j * z j := by
  rw [superpose w a b F h]
  simp only [potential,transfer,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Apply reciprocity to either coordinate of an equilibrium embedding.
This computes the action of the transfer matrix without choosing a
normalization for the coordinate potential. -/
theorem transfer_load (sym : ∀ i j, w i j = w j i)
    (h : ∀ i, PairSource w (a i) (b i) (F i)) (z : I → ℝ) (p : V → ℝ)
    (equilibrium : ∀ g, form w g p = ∑ j, z j * (g (a j) - g (b j))) (i : I) :
    ∑ j, transfer a b F i j * z j = p (a i) - p (b i) := by
  rw [← h i p, symmetric w sym, equilibrium]
  exact sum_congr rfl fun j _ => by rw [reciprocity w a b F sym h i j, mul_comm]; rfl

end
end Erdos99Local.Network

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

end Erdos99Local.Polygon

namespace Erdos99Local.Cyclic
open Finset Erdos99Local.Polygon
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N J : Equiv.Perm I) (w : I → ℝ) (K : I → I → ℝ)

/-- Twice the signed boundary matrix. N steps forward by one edge
and J exchanges diametrically paired terminals. -/
def resistance (i j : I) : ℝ :=
  ((if i = j then 1 else 0) - (if N.symm i = j then 1 else 0)) / w i +
  ((if i = j then 1 else 0) - (if N i = j then 1 else 0)) / w (N i)

def stress (i j : I) := resistance N w i j - (K i j + K (J i) (J j))

omit [Fintype I] in
theorem resistance_symm (i j : I) : resistance N w i j = resistance N w j i := by
  by_cases e : i = j
  · rw [e]
  have rev : N.symm i = j ↔ N j = i := by rw [N.symm_apply_eq,eq_comm]
  have fwd : N.symm j = i ↔ N i = j := by rw [N.symm_apply_eq,eq_comm]
  simp only [resistance,if_neg e, if_neg (Ne.symm e), rev, fwd]
  by_cases h : N j = i <;> by_cases k : N i = j <;> simp [h,k]
  ring

theorem action (z : I → ℝ) (i : I) :
    load (resistance N w) z i =
    (z i - z (N.symm i)) / w i - (z (N i) - z i) / w (N i) := by
  simp [load,resistance,add_mul,div_mul_eq_mul_div,sub_mul,sum_add_distrib,
    ← sum_div,sum_sub_distrib]
  ring

theorem signed_action (z : I → ℝ) (odd : ∀ i, z (J i) = -z i) (i : I) :
    load (stress N J w K) z i =
      load (resistance N w) z i - (load K z i - load K z (J i)) := by
  have shift : ∑ j, K (J i) (J j) * z j = -load K z (J i) := by
    unfold load
    rw [← Equiv.sum_comp J (fun j => K (J i) j * z j)]
    simp_rw [odd,mul_neg,sum_neg_distrib,neg_neg]
  simp only [load,stress,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [shift,sub_eq_add_neg (∑ j, K i j * z j)]
  rfl

theorem null_coordinate (z p : I → ℝ) (odd : ∀ i, z (J i) = -z i)
    (commute : ∀ i, J (N i) = N (J i))
    (inc : ∀ i, z i - z (N.symm i) = w i * (p i - p (J i)))
    (pos : ∀ i, 0 < w i) (eq : ∀ i, load K z i = p i - p (N i)) :
    ∀ i, load (stress N J w K) z i = 0 := by
  intro i
  rw [signed_action N J w K z odd,action,eq,eq,inc,
    show z (N i) - z i = w (N i) * (p (N i) - p (J (N i))) by
      simpa using inc (N i),commute,mul_div_cancel_left₀ _ (pos i).ne',
    mul_div_cancel_left₀ _ (pos (N i)).ne']
  ring

theorem null_constant (rows : ∀ i, ∑ j, K i j = 0) : ∀ i, ∑ j, stress N J w K i j = 0 := by
  intro i
  have hz := action N w (fun _ => 1) i
  simp [load] at hz
  simp only [stress,sum_sub_distrib,sum_add_distrib,hz,rows]
  rw [Equiv.sum_comp J (K (J i)),rows]
  ring

theorem resistance_energy (z : I → ℝ) :
    energy (resistance N w) z z = ∑ i, (z i - z (N.symm i))^2 / w i := by
  let f := fun i => (z i - z (N.symm i)) / w i
  have shift : ∑ i, z i * ((z (N i) - z i) / w (N i)) =
      ∑ i, z (N.symm i) * f i := by
    rw [← Equiv.sum_comp N (fun i => z (N.symm i) * f i)]
    simp [f]
  simp only [energy,action,mul_sub,sum_sub_distrib]
  rw [shift,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold f
  ring

theorem bound (z : I → ℝ) (odd : ∀ i, z (J i) = -z i)
    (psd : 0 ≤ energy (stress N J w K) z z) :
    2 * energy K z z ≤ ∑ i, (z i - z (N.symm i))^2 / w i := by
  have shift : ∑ i, z i * load K z (J i) = -energy K z z := by
    unfold energy
    rw [← Equiv.sum_comp J (fun i => z i * load K z i)]
    simp_rw [odd,neg_mul,sum_neg_distrib,neg_neg]
  rw [← resistance_energy]
  simp only [energy,signed_action N J w K z odd,mul_sub,sum_sub_distrib] at psd
  rw [shift] at psd
  unfold energy at *
  linarith

variable [LinearOrder I] [OrderBot I] [OrderTop I]

/-- Pass from equilibrium of the two placement coordinates to a
bound for all odd boundary data. Only cyclic neighbors may contribute
negative off-diagonal entries to the resistance matrix. -/
theorem transfer_bound
    (commute : ∀ i, J (N i) = N (J i))
    (cycle : ∀ a b i j, a < i → i < b → (j < a ∨ b < j) → N i ≠ j ∧ N j ≠ i)
    (pos : ∀ i, 0 < w i)
    (sym : ∀ i j, K i j = K j i)
    (rows : ∀ i, ∑ j, K i j = 0)
    (sign : ∀ i j, i ≠ j → K i j ≤ 0)
    (x y px py : I → ℝ)
    (ox : ∀ i, x (J i) = -x i) (oy : ∀ i, y (J i) = -y i)
    (ix : ∀ i, x i - x (N.symm i) = w i * (px i - px (J i)))
    (iy : ∀ i, y i - y (N.symm i) = w i * (py i - py (J i)))
    (ex : ∀ i, load K x i = px i - px (N i))
    (ey : ∀ i, load K y i = py i - py (N i))
    (strict : ∀ a i b, a < i → i < b → 0 < turn x y a i b)
    (ends : (⊥ : I) < ⊤) (different : x ⊥ ≠ x ⊤ ∨ y ⊥ ≠ y ⊤)
    (z : I → ℝ) (odd : ∀ i, z (J i) = -z i) :
    2 * energy K z z ≤ ∑ i, (z i - z (N.symm i))^2 / w i := by
  have sm (i j) : stress N J w K i j = stress N J w K j i := by
    unfold stress
    rw [resistance_symm N w i j,sym i j,sym (J i) (J j)]
  have cut : Across (stress N J w K) := by
    intro a b i j ai ib outside
    have ne : i ≠ j := by rcases outside with h|h <;> order
    obtain ⟨fwd,back⟩ := cycle a b i j ai ib outside
    have rev : N.symm i ≠ j := fun e => back (N.symm_apply_eq.mp e).symm
    have neg := add_nonpos (sign i j ne) (sign (J i) (J j) (J.injective.ne ne))
    simp [stress,resistance,ne,rev,fwd]
    linarith
  exact bound N J w K z odd (convex_stress _ sm cut x y strict ends different
    (null_constant N J w K rows) (null_coordinate N J w K x px ox commute ix pos ex)
    (null_coordinate N J w K y py oy commute iy pos ey) z)

end
end Erdos99Local.Cyclic

namespace Erdos99Local.Network

open Finset Relation Crossing Erdos99Local.Polygon
noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] (w : V → V → ℝ)
    (a : I → V) (N J : Equiv.Perm I) (r : I → ℝ)

theorem parts (z f : I → ℝ) :
    ∑ i, z i * (f i - f (N i)) = ∑ i, (z i - z (N.symm i)) * f i := by
  simp only [mul_sub,sub_mul,sum_sub_distrib]
  rw [← Equiv.sum_comp N (fun i => z (N.symm i) * f i)]
  simp

theorem half_sum (inv : ∀ i, J (J i) = i) (wt : ∀ i, r (J i) = r i) (f : I → ℝ) :
    2 * ∑ i, r i * (f i - f (J i)) * f i = ∑ i, r i * (f i - f (J i))^2 := by
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp J (fun i => r i * (f i - f (J i)) * f i)]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [wt, inv]; ring

theorem scalar_comparison (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (inv : ∀ i, J (J i) = i) (wt : ∀ i, r (J i) = r i) (rp : ∀ i, 0 < r i)
    (F : I → V → ℝ) (pairs : ∀ i, PairSource w (a i) (a (N i)) (F i))
    (f : V → ℝ) (z : I → ℝ)
    (inc : ∀ i, z i - z (N.symm i) = r i * (f (a i) - f (a (J i))))
    (estimate : 2 * energy (transfer a (a ∘ N) F) z z ≤
      ∑ i, (z i - z (N.symm i))^2 / r i) :
    ∑ i, r i * (f (a i) - f (a (J i)))^2 ≤
      ∑ i, ∑ j, w i j * (f i - f j)^2 := by
  let h := potential F z
  have mixed : 2 * form w f h = ∑ i, r i * (f (a i) - f (a (J i)))^2 := by
    unfold h
    rw [superpose w a (a ∘ N) F pairs]
    change 2 * ∑ i, z i * ((f ∘ a) i - (f ∘ a) (N i)) = _
    rw [parts]
    simp_rw [inc]
    exact half_sum J r inv wt (f ∘ a)
  have link : form w h h = energy (transfer a (a ∘ N) F) z z := by
    rw [show h = potential F z from rfl,transfer_energy w a (a ∘ N) F pairs]
    simp only [energy,load,mul_sum,mul_assoc]
  have cost : ∑ i, (z i - z (N.symm i))^2 / r i =
      ∑ i, r i * (f (a i) - f (a (J i)))^2 := by
    apply sum_congr rfl
    intro i _
    rw [inc,mul_pow]
    field_simp [(rp i).ne']
  rw [← link,cost] at estimate
  rw [green w sym] at mixed estimate
  simp only [mul_assoc,← sq] at estimate
  exact matched_energy w pos a (a ∘ J) r f h mixed estimate

variable [LinearOrder I] [OrderBot I] [OrderTop I]

/-- Integrate a current that changes sign at the half-turn.
The order cut formula also handles the wraparound edge. -/
theorem primitive
    (first : N.symm ⊥ = ⊤)
    (prev : ∀ i, i ≠ ⊥ → ∀ j, j ≤ N.symm i ↔ j < i)
    (inv : ∀ i, J (J i) = i) (commute : ∀ i, J (N i) = N (J i))
    (t : I → ℝ) (odd : ∀ i, t (J i) = -t i) :
    ∃ z : I → ℝ, (∀ i, z (J i) = -z i) ∧ ∀ i, z i - z (N.symm i) = t i := by
  have total : ∑ i, t i = 0 := by
    have eq := Equiv.sum_comp J t
    simp_rw [odd,sum_neg_distrib] at eq
    linarith
  let u := fun i => ∑ j, if j ≤ i then t j else 0
  have step (i : I) : u i - u (N.symm i) = t i := by
    by_cases h : i = ⊥
    · subst i
      simp [first,u,total]
    unfold u
    rw [← sum_sub_distrib]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [prev i h]
    intro j _ ne
    rcases lt_or_gt_of_ne ne with ht|ht
    · simp [prev i h,ht,ht.le]
    · simp [prev i h,ht.not_ge,ht.not_gt]
  refine ⟨fun i => (u i - u (J i))/2, fun i => by dsimp only; rw [inv]; ring,?_⟩
  intro i
  have eq : J (N.symm i) = N.symm (J i) := by
    apply N.injective
    rw [← commute, N.apply_symm_apply,N.apply_symm_apply]
  dsimp only
  rw [eq]
  linarith [step i,step (J i),odd i]

omit [LinearOrder I] [OrderBot I] [OrderTop I] in
theorem coordinate_load (sym : ∀ i j, w i j = w j i)
    (F : I → V → ℝ) (pairs : ∀ i, PairSource w (a i) (a (N i)) (F i))
    (p : V → ℝ) (z : I → ℝ)
    (inc : ∀ i, z i - z (N.symm i) = r i * (p (a i) - p (a (J i))))
    (eq : ∀ g, form w g p = ∑ i, r i * (p (a i) - p (a (J i))) * g (a i)) :
    ∀ i, load (transfer a (a ∘ N) F) z i = p (a i) - p (a (N i)) := by
  apply transfer_load w a (a ∘ N) F sym pairs z p
  intro g
  rw [eq]
  change _ = ∑ i, z i * ((g ∘ a) i - (g ∘ a) (N i))
  rw [parts]
  simp [inc]

/-- The equilibrium network inequality. The hypotheses on x,y describe
the polygon obtained by summing weighted diameter vectors. The indexing
counts each contact and each matched pair in both directions. -/
theorem network_bound
    (p : V → ℂ) (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun u v => 0 < w u v) i j)
    (terminal : ∀ i, ∃ t, ∀ v, dist (p v) (p t) ≤ dist (p (a i)) (p t))
    (order : ∀ i j, i ≠ j → a i ≠ a (N j) → a (N i) ≠ a j →
      leftOf (p (a i)) (p (a (N i))) (p (a (N j))) ∧
      leftOf (p (a (N i))) (p (a j)) (p (a i)) ∧
      leftOf (p (a j)) (p (a (N j))) (p (a (N i))) ∧
      leftOf (p (a (N j))) (p (a i)) (p (a j)))
    (first : N.symm ⊥ = ⊤)
    (prev : ∀ i, i ≠ ⊥ → ∀ j, j ≤ N.symm i ↔ j < i)
    (cycle : ∀ u v i j, u < i → i < v → (j < u ∨ v < j) → N i ≠ j ∧ N j ≠ i)
    (inv : ∀ i, J (J i) = i) (commute : ∀ i, J (N i) = N (J i))
    (wt : ∀ i, r (J i) = r i) (rp : ∀ i, 0 < r i)
    (x y : I → ℝ) (ox : ∀ i, x (J i) = -x i) (oy : ∀ i, y (J i) = -y i)
    (ix : ∀ i, x i - x (N.symm i) = r i * ((p (a i)).re - (p (a (J i))).re))
    (iy : ∀ i, y i - y (N.symm i) = r i * ((p (a i)).im - (p (a (J i))).im))
    (strict : ∀ u i v, u < i → i < v → 0 < turn x y u i v)
    (ends : (⊥ : I) < ⊤) (different : x ⊥ ≠ x ⊤ ∨ y ⊥ ≠ y ⊤)
    (eq : ∀ (c : ℂ → ℝ), (c = Complex.re ∨ c = Complex.im) →
      ∀ g, form w g (c ∘ p) = ∑ i, r i * (c (p (a i)) - c (p (a (J i)))) * g (a i))
    (f : V → ℝ) :
    ∑ i, r i * (f (a i) - f (a (J i)))^2 ≤
      ∑ i, ∑ j, w i j * (f i - f j)^2 := by
  classical
  choose F pairs using fun i => pair_exists w sym pos conn (a i) (a (N i))
  let K := transfer a (a ∘ N) F
  have sign (i j) (ne : i ≠ j) : K i j ≤ 0 := by
    obtain ⟨src,snk⟩ := pair_sign w (pairs j)
    apply planar_current_sign p w sep unit pos conn (F j) (a j) (a (N j)) (a i) (a (N i))
      src snk _ (order i j ne)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact terminal _
    · exact terminal _
    · exact terminal _
    · exact terminal _
  have ks : ∀ i j, K i j = K j i := reciprocity w a (a ∘ N) F sym pairs
  have rows (i) : ∑ j, K i j = 0 := by
    simp_rw [ks i]
    change ∑ j, (F i (a j) - F i (a (N j))) = 0
    rw [sum_sub_distrib,Equiv.sum_comp N (fun j => F i (a j)),sub_self]
  let t := fun i => r i * (f (a i) - f (a (J i)))
  obtain ⟨z,odd,inc⟩ := primitive N J first prev inv commute t (by
    intro i
    unfold t
    rw [wt,inv]
    ring)
  have ex := coordinate_load w a N J r sym F pairs (Complex.re ∘ p) x ix (eq _ (.inl rfl))
  have ey := coordinate_load w a N J r sym F pairs (Complex.im ∘ p) y iy (eq _ (.inr rfl))
  apply scalar_comparison w a N J r sym pos inv wt rp F pairs f z inc
  exact Cyclic.transfer_bound N J r K commute cycle rp ks rows sign x y
    (Complex.re ∘ p ∘ a) (Complex.im ∘ p ∘ a) ox oy ix iy ex ey strict ends different z odd

end
end Erdos99Local.Network

namespace Erdos99Local.HalfTurn
open Finset
noncomputable section

def det (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

def area (x y z : ℂ) : ℝ := det (y-x) (z-x)

theorem swap (x y : ℂ) : det x y = -det y x := by unfold det; ring

theorem distribute {A B : Finset ℕ} (u : ℕ → ℂ) :
    det (∑ i ∈ A, u i) (∑ j ∈ B, u j) = ∑ i ∈ A, ∑ j ∈ B, det (u i) (u j) := by
  simp only [det, Complex.re_sum,Complex.im_sum,sum_mul,mul_sum,sum_sub_distrib]
  congr 1 <;> exact sum_comm

variable (q : ℕ → ℂ) (m : ℕ)

def Ordered : Prop := ∀ i j, i < j → j < m →
  0 < det (q (i+1)-q i) (q (j+1)-q j)

theorem chords (h : Ordered q m) {a b c d : ℕ}
    (ab : a < b) (bc : b ≤ c) (cd : c < d) (dm : d ≤ m) :
    0 < det (q b - q a) (q d - q c) := by
  rw [← sum_Ico_sub q ab.le,← sum_Ico_sub q cd.le,distribute]
  apply sum_pos _ (nonempty_Ico.mpr ab)
  intro i hi
  apply sum_pos _ (nonempty_Ico.mpr cd)
  intro j hj
  rw [mem_Ico] at hi hj
  exact h i j (by omega) (by omega)

theorem first_half (h : Ordered q m) {a b c : ℕ}
    (ab : a < b) (bc : b < c) (cm : c ≤ m) : 0 < area (q a) (q b) (q c) := by
  have eq : area (q a) (q b) (q c) = det (q b-q a) (q c-q b) := by
    simp only [area,det,Complex.sub_re,Complex.sub_im]
    ring
  rw [eq]
  exact chords q m h ab le_rfl bc cm

/-- Two vertices on the first half and the antipode of any vertex
on that half form a positive triple in the displayed order. -/
theorem mixed (h : Ordered q m) (close : q m = -q 0) {a b k : ℕ}
    (ab : a < b) (bm : b < m) (km : k < m) :
    0 < area (q a) (q b) (-q k) := by
  have last := first_half q m h ab bm le_rfl
  by_cases ka : k ≤ a
  · have eq : area (q a) (q b) (-q k) = area (q a) (q b) (q m) +
        det (q k-q 0) (q b-q a) := by
      simp only [close,area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [eq]
    apply add_pos_of_pos_of_nonneg last
    by_cases zero : k = 0
    · simp [zero,det]
    exact (chords q m h (by omega : 0 < k) ka ab bm.le).le
  have start : 0 ≤ area (q a) (q b) (q 0) := by
    by_cases zero : a = 0
    · simp [zero,area,det]
    have eq : area (q a) (q b) (q 0) = area (q 0) (q a) (q b) := by
      simp only [area,det,Complex.sub_re,Complex.sub_im]
      ring
    rw [eq]
    exact (first_half q m h (by omega : 0 < a) ab bm.le).le
  by_cases bk : b ≤ k
  · have eq : area (q a) (q b) (-q k) = area (q a) (q b) (q 0) +
        det (q b-q a) (q m-q k) := by
      simp only [close,area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [eq]
    exact add_pos_of_nonneg_of_pos start (chords q m h ab bk km le_rfl)
  have eq : area (q a) (q b) (-q k) = area (q a) (q b) (q 0) +
      area (q a) (q b) (q m) + area (q a) (q k) (q b) := by
    simp only [close,area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [eq]
  exact add_pos (add_pos_of_nonneg_of_pos start last)
    (first_half q m h (by omega : a < k) (by omega : k < b) bm.le)

theorem strict (h : Ordered q m) (anti : ∀ i < m, q (i+m) = -q i)
    {a b c : ℕ} (ab : a < b) (bc : b < c) (cm : c < 2*m) :
    0 < area (q a) (q b) (q c) := by
  have close : q m = -q 0 := by simpa using anti 0 (by omega)
  have back (i : ℕ) (lo : m ≤ i) (hi : i < 2*m) : q i = -q (i-m) := by
    simpa [Nat.sub_add_cancel lo] using anti (i-m) (by omega)
  by_cases low : c < m
  · exact first_half q m h ab bc low.le
  rw [back c (by omega) cm]
  by_cases mid : b < m
  · exact mixed q m h close ab mid (by omega)
  rw [back b (by omega) (by omega)]
  by_cases early : a < m
  · have eq : area (q a) (-q (b-m)) (-q (c-m)) = area (q (b-m)) (q (c-m)) (-q a) := by
      simp only [area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
      ring
    rw [eq]
    exact mixed q m h close (by omega) (by omega) early
  rw [back a (by omega) (by omega)]
  have eq (x y z : ℂ) : area (-x) (-y) (-z) = area x y z := by
    simp only [area,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [eq]
  exact first_half q m h (by omega) (by omega) (by omega)

theorem from_crossing (a b : ℕ → ℂ) (w : ℕ → ℝ)
    (pos : ∀ i < m, 0 < w i)
    (edge : ∀ i < m, q (i+1)-q i = (w i : ℂ) * (a i-b i))
    (cross : ∀ i j, i < j → j < m →
      0 < area (a i) (a j) (b i) ∧ 0 < area (b i) (b j) (a i)) :
    Ordered q m := by
  intro i j ij jm
  have im := ij.trans jm
  obtain ⟨left,right⟩ := cross i j ij jm
  rw [edge i im,edge j jm]
  have id : det ((w i : ℂ) * (a i-b i)) ((w j : ℂ) * (a j-b j)) =
      w i * w j * (area (a i) (a j) (b i) + area (b i) (b j) (a i)) := by
    simp only [area,det,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [id]
  exact mul_pos (mul_pos (pos i im) (pos j jm)) (add_pos left right)

end
end Erdos99Local.HalfTurn

namespace Erdos99Local.Indexed
open Relation Network HalfTurn
noncomputable section

variable {m : ℕ} [NeZero (2*m)]

def next : Equiv.Perm (Fin (2*m)) := Equiv.addRight 1
def opp : Equiv.Perm (Fin (2*m)) := Equiv.addRight (Fin.ofNat (2*m) m)

theorem advance (i : (Fin (2*m))) :
    (next i).val = if i.val+1 < 2*m then i.val+1 else 0 := by
  have hm := NeZero.ne (2*m)
  change (i + 1).val = _
  rw [Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val+1 = 2*m by omega,Nat.mod_self]

theorem opposite (i : (Fin (2*m))) :
    (opp i).val = if i.val < m then i.val+m else i.val-m := by
  have hm := NeZero.ne (2*m)
  change (i + (Fin.ofNat (2*m) m)).val = _
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : m < 2*m)]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem invol (i : (Fin (2*m))) : opp (opp i) = i := by
  apply Fin.ext
  rw [opposite,opposite]
  split_ifs <;> omega

theorem commute (i : (Fin (2*m))) : opp (next i) = next (opp i) := by
  change i + 1 + (Fin.ofNat (2*m) m) = i + (Fin.ofNat (2*m) m) + 1
  abel

theorem first : (next : Equiv.Perm (Fin (2*m))).symm ⊥ = ⊤ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [advance]
  have h : (⊤ : (Fin (2*m))).val + 1 = 2*m := by
    have := NeZero.ne (2*m)
    simp [Fin.val_top]
    omega
  rw [h,if_neg (lt_irrefl _)]
  rfl

theorem prev (i : (Fin (2*m))) (hi : i ≠ ⊥) (j : (Fin (2*m))) : j ≤ next.symm i ↔ j < i := by
  have e := advance (next.symm i)
  rw [Equiv.apply_symm_apply] at e
  have h : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
  change j.val ≤ (next.symm i).val ↔ j.val < i.val
  split at e <;> omega

theorem gap (u v i j : (Fin (2*m))) (ui : u < i) (iv : i < v) (out : j < u ∨ v < j) :
    next i ≠ j ∧ next j ≠ i := by
  have h := advance i
  have k := advance j
  split at h <;> split at k <;> omega

theorem directed (p : (Fin (2*m)) → ℂ)
    (strict : ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k))
    (i j : (Fin (2*m))) (ne : i ≠ j) (other : next i ≠ j) :
    0 < area (p i) (p (next i)) (p j) := by
  have rotate (a b c : ℂ) : area a b c = area b c a := by
    simp only [area,det,Complex.sub_re,Complex.sub_im]
    ring
  have h := advance i
  split at h
  · rcases lt_or_gt_of_ne ne with lt|gt
    · exact strict _ _ _ (by omega) (by omega)
    rw [← rotate (p j)]
    exact strict _ _ _ gt (by omega)
  rw [rotate]
  exact strict _ _ _ (by omega) (by omega)

theorem rotate_area (a b c : ℂ) : area a b c = area b c a := by
  simp only [area,det,Complex.sub_re,Complex.sub_im]
  ring

theorem crossing (p : (Fin (2*m)) → ℂ)
    (strict : ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k))
    (i j : (Fin (2*m))) (ij : i < j) (jm : j.val ≤ m) (ip : 0 < i.val) :
    0 < area (p i) (p j) (p (opp i)) ∧ 0 < area (p (opp i)) (p (opp j)) (p i) := by
  have hi := opposite i
  have hj := opposite j
  split at hi
  · constructor
    · exact strict _ _ _ ij (by omega)
    split at hj
    · rw [rotate_area,rotate_area]
      exact strict _ _ _ (by omega) (by omega)
    · rw [rotate_area]
      exact strict _ _ _ (by omega) (by omega)
  omega

def idx (m : ℕ) [NeZero (2*m)] (i : ℕ) := Fin.ofNat (2*m) i

theorem small (i : ℕ) (h : i < 2*m) : (idx m i).val = i := by
  simp [idx,Nat.mod_eq_of_lt h]

theorem convex (p : (Fin (2*m)) → ℂ)
    (order : ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k))
    (r : (Fin (2*m)) → ℝ) (pos : ∀ i, 0 < r i)
    (q : (Fin (2*m)) → ℂ) (anti : ∀ i, q (opp i) = -q i)
    (edge : ∀ i, q i - q (next.symm i) = (r i : ℂ) * (p i - p (opp i))) :
    ∀ i j k, i < j → j < k → 0 < area (q i) (q j) (q k) := by
  let Q := fun i => q (idx m i)
  have both (i : ℕ) (hi : i < m) : Q (i+m) = -Q i := by
    have e : idx m (i+m) = opp (idx m i) := by
      apply Fin.ext
      rw [opposite,small i (by omega),small (i+m) (by omega),if_pos hi]
    unfold Q
    rw [e,anti]
  let a := fun i => idx m (i+1)
  have val (i : ℕ) (hi : i < m) : (a i).val = i+1 := small _ (by omega)
  have ord : Ordered Q m := by
    apply from_crossing Q m (fun i => p (a i)) (fun i => p (opp (a i))) (fun i => r (a i))
      (fun i _ => pos _)
    · intro i hi
      have e : next.symm (a i) = idx m i := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [advance,small i (by omega),val i hi,if_pos (by omega)]
      simpa only [e] using edge (a i)
    · intro i j ij jm
      have h := val i (by omega)
      have k := val j jm
      exact crossing p order (a i) (a j) (by omega) (by omega) (by omega)
  intro i j k ij jk
  have e (i : (Fin (2*m))) : Q i.val = q i := congrArg q (Fin.ext (small _ i.isLt))
  simpa only [e] using HalfTurn.strict Q m ord both (a := i.val) (b := j.val) (c := k.val) ij jk k.isLt

theorem integrate (p : (Fin (2*m)) → ℝ) (r : (Fin (2*m)) → ℝ) (wt : ∀ i, r (opp i) = r i) :
    ∃ z : (Fin (2*m)) → ℝ, (∀ i, z (opp i) = -z i) ∧
      ∀ i, z i - z (next.symm i) = r i * (p i - p (opp i)) := by
  apply primitive next opp first prev invol commute (fun i => r i * (p i - p (opp i)))
  intro i
  rw [wt,invol]
  ring

/-- Scalar stress positivity for a connected contact network, with
terminals enumerated in cyclic order and matched by the half-turn.
No polygon or matrix data need to be supplied. -/
theorem stress_bound {V : Type*} [Fintype V] (w : V → V → ℝ)
    (a : (Fin (2*m)) → V) (r : (Fin (2*m)) → ℝ) (p : V → ℂ)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (conn : ∀ i j, ReflTransGen (fun u v => 0 < w u v) i j)
    (terminal : ∀ i, ∃ t, ∀ v, dist (p v) (p t) ≤ dist (p (a i)) (p t))
    (distinct : ∀ i, p (a i) ≠ p (a (opp i)))
    (order : ∀ i j k, i < j → j < k → 0 < area (p (a i)) (p (a j)) (p (a k)))
    (wt : ∀ i, r (opp i) = r i) (rp : ∀ i, 0 < r i)
    (eq : ∀ (c : ℂ → ℝ), (c = Complex.re ∨ c = Complex.im) →
      ∀ g, form w g (c ∘ p) = ∑ i, r i * (c (p (a i)) - c (p (a (opp i)))) * g (a i))
    (f : V → ℝ) :
    ∑ i, r i * (f (a i) - f (a (opp i)))^2 ≤
      ∑ i, ∑ j, w i j * (f i - f j)^2 := by
  obtain ⟨x,ox,ix⟩ := integrate (Complex.re ∘ p ∘ a) r wt
  obtain ⟨y,oy,iy⟩ := integrate (Complex.im ∘ p ∘ a) r wt
  let q := fun i => Complex.mk (x i) (y i)
  have anti (i) : q (opp i) = -q i := Complex.ext (ox i) (oy i)
  have edge (i) : q i - q (next.symm i) = (r i : ℂ) * (p (a i) - p (a (opp i))) := by
    apply Complex.ext
    · simpa [q] using ix i
    · simpa [q] using iy i
  have strict := convex (p ∘ a) order r rp q anti edge
  have different : x ⊥ ≠ x ⊤ ∨ y ⊥ ≠ y ⊤ := by
    by_contra! same
    have h := edge ⊥
    rw [first,show q ⊥ = q ⊤ from Complex.ext same.1 same.2,sub_self] at h
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (rp ⊥).ne')
      (sub_ne_zero.mpr (distinct ⊥))) h.symm
  have ends : (⊥ : (Fin (2*m))) < ⊤ := by
    apply lt_of_le_of_ne bot_le
    exact fun h => different.elim (fun ne => ne (congrArg x h)) (fun ne => ne (congrArg y h))
  refine network_bound w a next opp r p sep unit sym pos conn terminal ?_ first prev gap invol
    commute wt rp x y ox oy ix iy ?_ ends different eq f
  · intro i j ne e₁ e₂
    have u : i ≠ next j := fun h => e₁ (congrArg a h)
    have v : next i ≠ j := fun h => e₂ (congrArg a h)
    have fwd := directed (p ∘ a) order i j ne v
    have back := directed (p ∘ a) order j i ne.symm u.symm
    rw [rotate_area] at fwd back
    exact ⟨directed (p ∘ a) order i (next j) u (next.injective.ne ne), fwd,
      directed (p ∘ a) order j (next i) v.symm (next.injective.ne ne.symm), back⟩
  · intro u i v ui iv
    exact strict u i v ui iv

end
end Erdos99Local.Indexed

namespace Erdos99Local.Blocks
open Finset
noncomputable section

variable {m : ℕ} [NeZero (2*m)] {C : Type*}

/-- A color of minimum linear span occupies an entire interval. -/
theorem interval (color : (Fin (2*m)) → C)
    (nc : ∀ i j k l, i < j → j < k → k < l →
      color i = color k → color j = color l → color i = color j) :
    ∃ a b : (Fin (2*m)), a ≤ b ∧ ∀ i, color i = color a ↔ a ≤ i ∧ i ≤ b := by
  classical
  let S := fun i => univ.filter (fun j => color j = color i)
  have mem (i j) : j ∈ S i ↔ color j = color i := by simp [S]
  have ne (i) : (S i).Nonempty := ⟨i,(mem i i).mpr rfl⟩
  let lo := fun i => (S i).min' (ne i)
  let hi := fun i => (S i).max' (ne i)
  have low (i) : color (lo i) = color i := (mem _ _).mp (min'_mem _ _)
  have high (i) : color (hi i) = color i := (mem _ _).mp (max'_mem _ _)
  have bounds (i j) (h : color j = color i) : lo i ≤ j ∧ j ≤ hi i :=
    ⟨min'_le _ _ ((mem i j).mpr h),le_max' _ _ ((mem i j).mpr h)⟩
  obtain ⟨i,_,best⟩ := exists_min_image univ
    (fun j => (hi j).val - (lo j).val) univ_nonempty
  have ab := (bounds i i rfl).1.trans (bounds i i rfl).2
  refine ⟨lo i,hi i,ab,fun j => ?_⟩
  rw [low]
  refine ⟨bounds i j,fun h => ?_⟩
  by_contra bad
  have lj : lo i < j := h.1.lt_of_ne (fun e => bad (e ▸ low i))
  have jh : j < hi i := h.2.lt_of_ne (fun e => bad (e.symm ▸ high i))
  have inner (k) (hk : color k = color j) : lo i < k ∧ k < hi i := by
    have ne₁ : k ≠ lo i := fun e => bad (hk.symm.trans ((congrArg color e).trans (low i)))
    have ne₂ : k ≠ hi i := fun e => bad (hk.symm.trans ((congrArg color e).trans (high i)))
    have eq := (low i).trans (high i).symm
    constructor
    · by_contra! hle
      exact bad (hk.symm.trans ((nc k _ _ _ (hle.lt_of_ne ne₁) lj jh hk eq).trans (low i)))
    · by_contra! hle
      exact bad ((nc _ _ _ _ lj jh (hle.lt_of_ne ne₂.symm) eq hk.symm).symm.trans (low i))
  have l := (inner _ (low j)).1
  have r := (inner _ (high j)).2
  have := best j (mem_univ _)
  omega

/-- A balanced coloring of cyclically ordered half-turn vectors cannot
have two components unless some pair of colors interlaces. The signs
record the determinant of two weighted diameter vectors. -/
theorem one_color [DecidableEq C] (color : (Fin (2*m)) → C) (D : (Fin (2*m)) → (Fin (2*m)) → ℝ)
    (nc : ∀ i j k l, i < j → j < k → k < l →
      color i = color k → color j = color l → color i = color j)
    (not_single : ∀ i, ∃ j, color j = color i ∧ i ≠ j)
    (zero : ∀ i, D i i = 0)
    (pos : ∀ i j, i < j → j.val < i.val + m → 0 < D i j)
    (neg : ∀ i j, i < j → i.val + m < j.val → D i j < 0)
    (rev : ∀ i j, D i j = -D j i)
    (balance : ∀ a i, ∑ j, (if color j = color a then D i j else 0) = 0)
    (total : ∀ i, ∑ j, D i j = 0) :
    ∀ i j, color i = color j := by
  classical
  obtain ⟨a,b,ab,h⟩ := interval color nc
  have long : a.val + m ≤ b.val := by
    by_contra! short
    have hn (i) (hi : color i = color a) (ne : a ≠ i) : 0 < D a i := by
      obtain ⟨lo,up⟩ := (h i).mp hi
      exact pos a i (lo.lt_of_ne ne) (by omega)
    apply (balance a a).not_gt
    apply sum_pos'
    · intro i _
      split
      next hi =>
        by_cases e : a = i
        · rw [e,zero]
        exact (hn i hi e).le
      · exact le_rfl
    · obtain ⟨j,hj,ne⟩ := not_single a
      exact ⟨j,mem_univ _,by rw [if_pos hj]; exact hn j hj ne⟩
  have all (i) : color i = color a := by
    by_contra bad
    have below (j) (hj : color j ≠ color a) : D a j < 0 := by
      have outside := mt (h j).mpr hj
      by_cases lt : j < a
      · rw [rev]
        exact neg_neg_of_pos (pos j a lt (by omega))
      exact neg a j (by omega) (by omega)
    have sum : ∑ j, (D a j - (if color j = color a then D a j else 0)) = 0 := by
      rw [sum_sub_distrib,total,balance,sub_self]
    apply sum.not_lt
    apply sum_neg'
    · intro j _
      split
      · simp
      next hj => simpa using (below j hj).le
    · exact ⟨i,mem_univ _,by rw [if_neg bad,sub_zero]; exact below i bad⟩
  exact fun i j => (all i).trans (all j).symm

theorem balanced_vectors [DecidableEq C] (color : (Fin (2*m)) → C) (v : (Fin (2*m)) → ℂ)
    (nc : ∀ i j k l, i < j → j < k → k < l →
      color i = color k → color j = color l → color i = color j)
    (nz : ∀ i, v i ≠ 0)
    (pos : ∀ i j, i < j → j.val < i.val + m → 0 < (v i).re * (v j).im - (v i).im * (v j).re)
    (neg : ∀ i j, i < j → i.val + m < j.val → (v i).re * (v j).im - (v i).im * (v j).re < 0)
    (balance : ∀ a, ∑ j, (if color j = color a then v j else 0) = 0)
    (total : ∑ i, v i = 0) : ∀ i j, color i = color j := by
  let D := fun i j => (v i).re * (v j).im - (v i).im * (v j).re
  have linear (i) (u : (Fin (2*m)) → ℂ) (hu : ∑ j, u j = 0) :
      ∑ j, ((v i).re * (u j).im - (v i).im * (u j).re) = 0 := by
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← Complex.im_sum,← Complex.re_sum,hu]
    simp
  refine one_color color D nc ?_ (fun i => by unfold D; ring) pos neg
    (fun i j => by unfold D; ring) ?_ (fun i => linear i v total)
  · intro i
    by_contra! h
    have eq := balance i
    rw [sum_eq_single_of_mem i (mem_univ _)] at eq
    · exact nz i (by simpa using eq)
    · intro j _ ne
      rw [if_neg (fun same => ne (h j same).symm)]
  · intro a i
    convert linear i _ (balance a) using 1
    apply sum_congr rfl
    intro j _
    unfold D
    split <;> simp

end
end Erdos99Local.Blocks

namespace Erdos99Local.Connected

open Finset Relation Crossing Network Indexed HalfTurn
noncomputable section

variable {V : Type*} (w : V → V → ℝ)

def reach (u : V) := {v | ReflTransGen (fun i j => 0 < w i j) u v}

theorem self (u : V) : u ∈ reach w u := ReflTransGen.refl

theorem same (sym : ∀ i j, w i j = w j i) {u v : V} (h : v ∈ reach w u) :
    reach w v = reach w u := by
  have back : u ∈ reach w v := by
    change ReflTransGen (fun i j => 0 < w i j) u v at h
    induction h with
    | refl => exact self _ _
    | @tail a b _ e ih =>
      change 0 < w a b at e
      rw [sym] at e
      exact ReflTransGen.head e ih
  exact Set.ext fun _ => ⟨fun e => ReflTransGen.trans h e,fun e => ReflTransGen.trans back e⟩

theorem follow {u v : V} (h : v ∈ reach w u) :
    u ∈ reach w u ∧ ReflTransGen (fun i j => 0 < w i j ∧ j ∈ reach w u) u v := by
  refine ⟨self w u,?_⟩
  change ReflTransGen (fun i j => 0 < w i j) u v at h
  induction h with
  | refl => exact .refl
  | tail h e ih => exact ih.tail ⟨e,h.tail e⟩

variable [Fintype V]

theorem supported_test (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (u : V) (f : V → ℝ) (g : V → ℝ)
    (inside : ∀ i ∈ reach w u, g i = f i) (outside : ∀ i ∉ reach w u, g i = 0)
    (zero : form w g f = 0) (v : V) (hv : 0 < w u v) : f u = f v := by
  have ez := (green w sym g f).symm
  rw [zero,mul_zero] at ez
  have nn (i j) : 0 ≤ w i j * (g i-g j) * (f i-f j) := by
    by_cases h : w i j = 0
    · simp [h]
    have e : j ∈ reach w i := ReflTransGen.single ((pos i j).lt_of_ne (Ne.symm h))
    have iff : j ∈ reach w u ↔ i ∈ reach w u := by
      constructor
      · intro hj
        rw [← same w sym hj,same w sym e]
        exact self w i
      · intro hi
        exact ReflTransGen.trans hi e
    by_cases hi : i ∈ reach w u
    · rw [inside i hi,inside j (iff.mpr hi),mul_assoc,← sq]
      exact mul_nonneg (pos i j) (sq_nonneg _)
    · simp [outside i hi,outside j (mt iff.mp hi)]
  have row := (sum_eq_zero_iff_of_nonneg (fun i _ =>
    sum_nonneg (fun j _ => nn i j))).mp ez u (mem_univ _)
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => nn u j)).mp row v (mem_univ _)
  rw [inside u (self w u),inside v (ReflTransGen.single hv),mul_assoc,← sq] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left hv.ne'))

variable {m : ℕ} [NeZero (2*m)]

def Equilibrium (a : (Fin (2*m)) → V) (r : (Fin (2*m)) → ℝ) (p : V → ℂ) : Prop :=
  ∀ (c : ℂ → ℝ), (c = Complex.re ∨ c = Complex.im) →
    ∀ g, form w g (c ∘ p) = ∑ i, r i * (c (p (a i)) - c (p (a (opp i)))) * g (a i)

theorem touches (a : (Fin (2*m)) → V) (r : (Fin (2*m)) → ℝ) (p : V → ℂ)
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (active : ∀ i, (∃ j, 0 < w i j) ∨ ∃ k, a k = i)
    (eq : Equilibrium w a r p) (u : V) : ∃ k, a k ∈ reach w u := by
  classical
  by_contra! none
  rcases active u with ⟨v,hv⟩|⟨k,hk⟩
  · have same_coord (c) (hc : c = Complex.re ∨ c = Complex.im) : c (p u) = c (p v) := by
      let g := fun i => if i ∈ reach w u then c (p i) else 0
      apply supported_test w sym pos u (c ∘ p) g (fun i hi => if_pos hi)
        (fun i hi => if_neg hi) _ v hv
      rw [eq c hc]
      simp [g,none]
    have e : p u = p v := Complex.ext (same_coord _ (.inl rfl)) (same_coord _ (.inr rfl))
    have := unit u v hv
    simp [e] at this
  · exact none k (hk.symm ▸ self w u)

omit [Fintype V] [NeZero (2*m)] in
theorem no_alternation (a : (Fin (2*m)) → V) (p : V → ℂ)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i)
    (terminal : ∀ i, ∃ t, ∀ v, dist (p v) (p t) ≤ dist (p (a i)) (p t))
    (order : ∀ i j k, i < j → j < k → 0 < area (p (a i)) (p (a j)) (p (a k)))
    (i j k l : (Fin (2*m))) (ij : i < j) (jk : j < k) (kl : k < l)
    (ik : reach w (a i) = reach w (a k)) (jl : reach w (a j) = reach w (a l)) :
    reach w (a i) = reach w (a j) := by
  have exposed (z) (hz : z ∈ ({a i,a j,a k,a l} : Set V)) : Exposed p {u | u ≠ z} z := by
    have e : ∃ t, ∀ v, dist (p v) (p t) ≤ dist (p z) (p t) := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl|rfl <;> exact terminal _
    obtain ⟨t,ht⟩ := e
    exact diameter_exposed p sep z t ht
  have left := order i j k ij jk
  have right := order j k l jk kl
  have endpt := order i k l (ij.trans jk) kl
  rw [rotate_area] at left right
  rw [rotate_area,rotate_area] at endpt
  have hit := intersect p w (x := a i) (y := a j) (s := a k) (d := a l)
    sep unit exposed (order i j l ij (jk.trans kl)) left right endpt
    (reach w (a i)) (reach w (a j))
    (follow w (by rw [ik]; exact self _ _)) (follow w (by rw [jl]; exact self _ _))
  obtain ⟨v,vi,vj⟩ := Set.not_disjoint_iff.mp hit
  exact (same w sym vi).symm.trans (same w sym vj)

theorem angled (P : (Fin (2*m)) → ℂ) (r : (Fin (2*m)) → ℝ) (rp : ∀ i, 0 < r i)
    (order : ∀ i j k, i < j → j < k → 0 < area (P i) (P j) (P k))
    (i j : (Fin (2*m))) (ij : i < j) (short : j.val < i.val + m) :
    0 < det ((r i : ℂ) * (P i - P (opp i))) ((r j : ℂ) * (P j - P (opp j))) := by
  have shape (a b c d : (Fin (2*m))) (ab : a < b) (bc : b < c) (cd : c < d) :
      0 < area (P a) (P b) (P c) ∧ 0 < area (P c) (P d) (P a) := by
    rw [rotate_area (P c),rotate_area (P d)]
    exact ⟨order _ _ _ ab bc,order _ _ _ (ab.trans bc) cd⟩
  have sides : 0 < area (P i) (P j) (P (opp i)) ∧ 0 < area (P (opp i)) (P (opp j)) (P i) := by
    have hi := opposite i
    have hj := opposite j
    split at hi <;> split at hj
    · exact shape _ _ _ _ ij (by omega) (by omega)
    · rw [rotate_area (P (opp i))]
      exact ⟨order _ _ _ ij (by omega),order _ _ _ (by omega) (by omega)⟩
    · omega
    · exact (shape (opp i) (opp j) i j (by omega) (by omega) ij).symm
  have e : det ((r i : ℂ) * (P i - P (opp i))) ((r j : ℂ) * (P j - P (opp j))) =
      r i * r j * (area (P i) (P j) (P (opp i)) + area (P (opp i)) (P (opp j)) (P i)) := by
    simp only [det,area,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [e]
  exact mul_pos (mul_pos (rp i) (rp j)) (add_pos sides.1 sides.2)

open scoped Classical in
theorem balance (a : (Fin (2*m)) → V) (r : (Fin (2*m)) → ℝ) (p : V → ℂ)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (eq : Equilibrium w a r p) (u : V) :
    ∑ i, (if reach w (a i) = reach w u then
      (r i : ℂ) * (p (a i) - p (a (opp i))) else 0) = 0 := by
  let g := fun i => if reach w i = reach w u then (1:ℝ) else 0
  have zero (f : V → ℝ) : form w g f = 0 := by
    rw [symmetric w sym]
    apply sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro j _
    rcases (pos i j).eq_or_lt with h|h
    · rw [← h,zero_mul]
    have e : reach w j = reach w i := same w sym (ReflTransGen.single h)
    simp [g,e]
  have coord (c) (hc : c = Complex.re ∨ c = Complex.im) := (eq c hc g).symm.trans (zero _)
  apply Complex.ext
  · rw [Complex.re_sum]
    simpa [g,apply_ite] using coord _ (.inl rfl)
  · rw [Complex.im_sum]
    simpa [g,apply_ite] using coord _ (.inr rfl)

theorem connected (a : (Fin (2*m)) → V) (r : (Fin (2*m)) → ℝ) (p : V → ℂ)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (unit : ∀ i j, 0 < w i j → dist (p i) (p j) = 1)
    (sym : ∀ i j, w i j = w j i) (pos : ∀ i j, 0 ≤ w i j)
    (active : ∀ i, (∃ j, 0 < w i j) ∨ ∃ k, a k = i)
    (terminal : ∀ i, ∃ t, ∀ v, dist (p v) (p t) ≤ dist (p (a i)) (p t))
    (distinct : ∀ i, p (a i) ≠ p (a (opp i)))
    (order : ∀ i j k, i < j → j < k → 0 < area (p (a i)) (p (a j)) (p (a k)))
    (wt : ∀ i, r (opp i) = r i) (rp : ∀ i, 0 < r i)
    (eq : Equilibrium w a r p) :
    ∀ i j, ReflTransGen (fun u v => 0 < w u v) i j := by
  classical
  let v := fun i => (r i : ℂ) * (p (a i) - p (a (opp i)))
  have anti (i) : v (opp i) = -v i := by
    unfold v
    rw [wt,invol]
    ring
  have total : ∑ i, v i = 0 := by
    have e := Equiv.sum_comp opp v
    simp_rw [anti,sum_neg_distrib] at e
    exact neg_eq_self.mp e
  have plus (i j : (Fin (2*m))) (ij : i < j) (short : j.val < i.val + m) :
      0 < det (v i) (v j) := angled (p ∘ a) r rp order i j ij short
  have minus (i j : (Fin (2*m))) (_ij : i < j) (long : i.val + m < j.val) :
      det (v i) (v j) < 0 := by
    have h := opposite j
    split at h
    · omega
    have t := plus i (opp j) (by omega) (by omega)
    rw [anti] at t
    simp only [det,Complex.neg_re,Complex.neg_im] at *
    linarith
  have common : ∀ i j, reach w (a i) = reach w (a j) :=
    Blocks.balanced_vectors (fun i => reach w (a i)) v
      (no_alternation w a p sep unit sym terminal order)
      (fun i => mul_ne_zero (Complex.ofReal_ne_zero.mpr (rp i).ne')
        (sub_ne_zero.mpr (distinct i))) plus minus
      (fun i => balance w a r p sym pos eq (a i)) total
  intro i j
  obtain ⟨k,hk⟩ := touches w a r p unit sym pos active eq i
  obtain ⟨l,hl⟩ := touches w a r p unit sym pos active eq j
  change j ∈ reach w i
  rw [← same w sym hk,common k l,same w sym hl]
  exact self w j

end
end Erdos99Local.Connected

namespace Erdos99Local.Normals
open Finset HalfTurn Indexed
noncomputable section

def dot (u v : ℂ) := u.re * v.re + u.im * v.im

/-- Two consecutive positive turns of strict support normals force a
positive turn of the three support points. Compare their distances
to the middle supporting line. -/
theorem supported_turn (x y z u v w : ℂ)
    (uv : 0 < det u v) (vw : 0 < det v w)
    (xy : 0 < dot u (x-y)) (xz : 0 < dot u (x-z))
    (yx : 0 < dot v (y-x)) (yz : 0 < dot v (y-z))
    (zx : 0 < dot w (z-x)) (zy : 0 < dot w (z-y)) :
    0 < area x y z := by
  rcases le_total (dot v (y-x)) (dot v (y-z)) with h|h
  · have eq : det u v * area x y z =
        dot u (x-y) * (dot v (y-z) - dot v (y-x)) + dot u (x-z) * dot v (y-x) := by
      simp only [area,det,dot,Complex.sub_re,Complex.sub_im]
      ring
    exact pos_of_mul_pos_right (eq.symm ▸ add_pos_of_nonneg_of_pos
      (mul_nonneg xy.le (sub_nonneg.mpr h)) (mul_pos xz yx)) uv.le
  · have eq : det v w * area x y z =
        dot w (z-y) * (dot v (y-x) - dot v (y-z)) + dot w (z-x) * dot v (y-z) := by
      simp only [area,det,dot,Complex.sub_re,Complex.sub_im]
      ring
    exact pos_of_mul_pos_right (eq.symm ▸ add_pos_of_nonneg_of_pos
      (mul_nonneg zy.le (sub_nonneg.mpr h)) (mul_pos zx yz)) vw.le

def upper (z : ℂ) := 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

theorem flip {z : ℂ} (nz : z ≠ 0) : upper (-z) ↔ ¬ upper z := by
  have h : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    exact nz (Complex.ext h.1 h.2)
  simp only [upper,Complex.neg_re,Complex.neg_im]
  grind

theorem upper_inj {x y : ℂ} (ux : upper x) (uy : upper y)
    (eq : Complex.normSq x = Complex.normSq y) (re : x.re = y.re) : x = y := by
  have e : x.im^2 = y.im^2 := by
    simp only [Complex.normSq_apply,re] at eq
    nlinarith
  have hx : 0 ≤ x.im := by unfold upper at ux; rcases ux with h|h <;> linarith
  have hy : 0 ≤ y.im := by unfold upper at uy; rcases uy with h|h <;> linarith
  exact Complex.ext re ((sq_eq_sq₀ hx hy).mp e)

theorem upper_det {x y : ℂ} (ux : upper x) (uy : upper y)
    (eq : Complex.normSq x = Complex.normSq y) (re : y.re < x.re) : 0 < det x y := by
  have hx : 0 ≤ x.im := by unfold upper at ux; rcases ux with h|h <;> linarith
  have hy : 0 ≤ y.im := by unfold upper at uy; rcases uy with h|h <;> linarith
  have up : 0 < x.im + y.im := by
    by_contra! bad
    unfold upper at ux uy
    have xp : 0 < x.re := by rcases ux with h|h <;> linarith
    have yp : 0 < y.re := by rcases uy with h|h <;> linarith
    rw [Complex.normSq_apply,Complex.normSq_apply,show x.im = 0 by linarith,
      show y.im = 0 by linarith] at eq
    nlinarith
  have id : 2 * det x y * (x.im + y.im) =
      (x.re - y.re) * ((x.re+y.re)^2 + (x.im+y.im)^2) := by
    rw [Complex.normSq_apply,Complex.normSq_apply] at eq
    unfold det
    linear_combination -(x.re+y.re) * eq
  have good : 0 < 2 * det x y * (x.im + y.im) := by
    rw [id]
    exact mul_pos (sub_pos.mpr re) (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity))
  exact pos_of_mul_pos_right (pos_of_mul_pos_left good up.le) (by norm_num)

variable {m : ℕ} [NeZero (2*m)]

theorem cyclic (p u : (Fin (2*m)) → ℂ)
    (support : ∀ i j, i ≠ j → 0 < dot (u i) (p i - p j))
    (anti : ∀ i, u (opp i) = -u i)
    (sorted : ∀ i j, i < j → j.val < m → 0 < det (u i) (u j)) :
    ∀ i j k, i < j → j < k → 0 < area (p i) (p j) (p k) := by
  have pair (i j : (Fin (2*m))) (ij : i < j) (short : j.val < i.val + m) :
      0 < det (u i) (u j) := by
    have a := opposite i
    have b := opposite j
    split at a <;> split at b
    · exact sorted _ _ ij (by omega)
    · have h := sorted (opp j) i (by omega) (by omega)
      rw [anti] at h
      simp only [det, Complex.neg_re,Complex.neg_im] at *
      linarith
    · omega
    · have h := sorted (opp i) (opp j) (by omega) (by omega)
      rw [anti,anti] at h
      simpa [det] using h
  have good (i j k : (Fin (2*m))) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
      (a : 0 < det (u i) (u j)) (b : 0 < det (u j) (u k)) : 0 < area (p i) (p j) (p k) :=
    supported_turn _ _ _ _ _ _ a b (support _ _ ij) (support _ _ ki.symm)
      (support _ _ ij.symm) (support _ _ jk) (support _ _ ki) (support _ _ jk.symm)
  intro i j k ij jk
  have ik := ij.trans jk
  by_cases near : k.val ≤ i.val + m
  · exact good i j k ij.ne jk.ne ik.ne.symm (pair i j ij (by omega)) (pair j k jk (by omega))
  have wrap : 0 < det (u k) (u i) := by
    have hi := opposite i
    split at hi
    · have h := pair (opp i) k (by omega) (by omega)
      rw [anti] at h
      simp only [det,Complex.neg_re,Complex.neg_im] at *
      linarith
    omega
  by_cases close : k.val < j.val + m
  · rw [rotate_area]
    exact good j k i jk.ne ik.ne.symm ij.ne (pair j k jk close) wrap
  rw [rotate_area,rotate_area]
  exact good k i j ik.ne.symm ij.ne jk.ne wrap (pair i j ij (by omega))

variable {T : Type*}

theorem extend (mate : T → T) (inv : ∀ i, mate (mate i) = i)
    (U : T → Prop) (select : ∀ i, U (mate i) ↔ ¬ U i)
    (b : Fin m → T) (inj : Function.Injective b) (hi : ∀ i, U (b i))
    (surj : ∀ t, U t → ∃ i, b i = t) :
    ∃ e : (Fin (2*m)) ≃ T, (∀ i, e (opp i) = mate (e i)) ∧
      ∀ (i : (Fin (2*m))) (h : i.val < m), e i = b ⟨i.val,h⟩ := by
  let f := fun i : (Fin (2*m)) => if h : i.val < m then b ⟨i.val,h⟩ else mate (b ⟨i.val-m,by omega⟩)
  have low (i : (Fin (2*m))) (h : i.val < m) : f i = b ⟨i.val,h⟩ := by simp [f,h]
  have high (i : (Fin (2*m))) (h : ¬ i.val < m) : f i = mate (b ⟨i.val-m,by omega⟩) := by simp [f,h]
  have swap (i : (Fin (2*m))) : f (opp i) = mate (f i) := by
    have e := opposite i
    split at e
    · rw [high _ (by omega),low i (by omega)]
      congr 2
      exact Fin.ext (by simp; omega)
    · rw [low _ (by omega),high i (by omega),inv]
      exact congrArg b (Fin.ext e)
  have cut (i : (Fin (2*m))) : U (f i) ↔ i.val < m := by
    by_cases h : i.val < m
    · simp [low i h,hi,h]
    · simp [high i h,select,hi,h]
  have one : Function.Injective f := by
    intro i j e
    have h : i.val < m ↔ j.val < m := by rw [← cut,← cut,e]
    by_cases li : i.val < m
    · rw [low i li,low j (h.mp li)] at e
      exact Fin.ext (congrArg (@Fin.val m) (inj e))
    rw [high i li,high j (mt h.mpr li)] at e
    have same := congrArg Fin.val (inj (Function.LeftInverse.injective inv e))
    simp only at same
    omega
  have onto : Function.Surjective f := by
    have lift (t) (ht : U t) : ∃ i, f i = t := by
      obtain ⟨i,rfl⟩ := surj t ht
      exact ⟨⟨i.val,by omega⟩,low _ i.isLt⟩
    intro t
    by_cases h : U t
    · exact lift t h
    obtain ⟨i,e⟩ := lift (mate t) ((select _).mpr h)
    exact ⟨opp i,by rw [swap,e,inv]⟩
  exact ⟨Equiv.ofBijective f ⟨one,onto⟩,swap,low⟩

/-- Order a finite antipodally paired family by the real parts of its
upper normals, then append the partners in the same order. -/
theorem enumerate [Fintype T] [Nonempty T] (mate : T → T) (inv : ∀ i, mate (mate i) = i)
    (p u : T → ℂ) (nz : ∀ i, u i ≠ 0) (anti : ∀ i, u (mate i) = -u i)
    (length : ∀ i j, Complex.normSq (u i) = Complex.normSq (u j))
    (support : ∀ i j, i ≠ j → 0 < dot (u i) (p i - p j)) :
    ∃ (n : ℕ) (_ : NeZero (2*n)) (e : Fin (2*n) ≃ T),
      (∀ i, e (opp i) = mate (e i)) ∧
      ∀ i j k, i < j → j < k → 0 < area (p (e i)) (p (e j)) (p (e k)) := by
  classical
  let U := fun t => upper (u t)
  have select (i) : U (mate i) ↔ ¬ U i := by unfold U; rw [anti,flip (nz i)]
  let s := univ.filter U
  let key := fun i => -(u i).re
  let B := s.image key
  have unique (i j) (hi : U i) (hj : U j) (h : key i = key j) : i = j := by
    have e := upper_inj hi hj (length i j) (neg_injective h)
    by_contra ne
    have x := support i j ne
    have y := support j i (Ne.symm ne)
    rw [e] at x
    simp only [dot,Complex.sub_re,Complex.sub_im] at x y
    linarith
  have ne : B.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty T)
    have h : ∃ t, U t := by
      by_cases good : U i
      · exact ⟨i,good⟩
      exact ⟨mate i,(select i).mpr good⟩
    obtain ⟨t,ht⟩ := h
    exact ⟨key t,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩⟩
  have hn := card_pos.mpr ne
  let inst : NeZero (2*B.card) := ⟨by omega⟩
  let k := B.orderEmbOfFin rfl
  have pick (i : Fin B.card) : ∃ t, U t ∧ key t = k i := by
    obtain ⟨t,h,e⟩ := mem_image.mp (B.orderEmbOfFin_mem rfl i)
    exact ⟨t,(mem_filter.mp h).2,e⟩
  choose b hb hkey using pick
  have inj : Function.Injective b := by
    intro i j h
    exact k.injective (by rw [← hkey,← hkey,h])
  have surj (t) (ht : U t) : ∃ i, b i = t := by
    have mem : key t ∈ Set.range k := by
      unfold k
      rw [range_orderEmbOfFin]
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem
    exact ⟨i,unique _ _ (hb i) ht ((hkey i).trans hi)⟩
  obtain ⟨e,em,lo⟩ := extend mate inv U select b inj hb surj
  refine ⟨B.card,inst,e,em,cyclic (p ∘ e) (u ∘ e)
    (fun i j ne => support _ _ (e.injective.ne ne)) ?_ ?_⟩
  · intro i
    simp [em,anti]
  · intro i j ij jm
    have im : i.val < B.card := by omega
    simp only [Function.comp_apply,lo i im,lo j jm]
    apply upper_det (hb _) (hb _) (length _ _)
    apply neg_lt_neg_iff.mp
    change key (b _) < key (b _)
    rw [hkey,hkey]
    exact k.strictMono ij

theorem diam_order [Fintype T] [Nonempty T] (mate : T → T) (inv : ∀ i, mate (mate i) = i)
    (p : T → ℂ) (inj : Function.Injective p)
    (D : ℝ) (pos : 0 < D) (diam : ∀ i, dist (p i) (p (mate i)) = D)
    (bound : ∀ i j, dist (p i) (p j) ≤ D) :
    ∃ (n : ℕ) (_ : NeZero (2*n)) (e : Fin (2*n) ≃ T),
      (∀ i, e (opp i) = mate (e i)) ∧
      ∀ i j k, i < j → j < k → 0 < area (p (e i)) (p (e j)) (p (e k)) := by
  let u := fun i => p i - p (mate i)
  have size (i) : Complex.normSq (u i) = D^2 := by
    rw [Complex.normSq_eq_norm_sq,← diam i,dist_eq_norm]
  have nz (i) : u i ≠ 0 := by
    intro h
    have e := size i
    rw [h,Complex.normSq_zero] at e
    nlinarith
  refine enumerate mate inv p u nz (fun i => by simp [u,inv]) (fun i j => by rw [size,size]) ?_
  intro i j ne
  have far := Complex.normSq_pos.mpr (sub_ne_zero.mpr (inj.ne ne))
  have small : Complex.normSq (u i - (p i-p j)) ≤ D^2 := by
    rw [show u i - (p i-p j) = p j-p (mate i) by unfold u; ring,
      Complex.normSq_eq_norm_sq,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (bound _ _) _
  rw [Complex.normSq_sub,size,Complex.mul_re,Complex.conj_re,Complex.conj_im] at small
  unfold dot
  linarith

end
end Erdos99Local.Normals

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

end
end Erdos99Local.Diameter

namespace Erdos99Local.Signed
open Finset Network
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (a b : E → V) (w : E → ℝ)

def directed (i j : V) := ∑ e, if a e = i then (if b e = j then w e else 0) else 0

def matrix (i j : V) := directed a b w i j + directed a b w j i

theorem directed_sum (g : V → V → ℝ) :
    ∑ i, ∑ j, directed a b w i j * g i j = ∑ e, w e * g (a e) (b e) := by
  simp only [directed,sum_mul]
  simp_rw [show ∀ i, ∑ j, ∑ e, (if a e = i then (if b e = j then w e else 0) else 0) * g i j =
      ∑ e, ∑ j, (if a e = i then (if b e = j then w e else 0) else 0) * g i j from
      fun _ => sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_eq_single_of_mem (a e) (mem_univ _)]
  · simp
  intro i _ ne
  simp [Ne.symm ne]

theorem matrix_form (f g : V → ℝ) :
    form (matrix a b w) f g = ∑ e, w e * ((f (a e) - f (b e)) * (g (a e) - g (b e))) := by
  let h := fun i j => (f i-f j)*(g i-g j)
  have rev : ∑ i, ∑ j, directed a b w j i * h i j = ∑ e, w e * h (a e) (b e) := by
    rw [sum_comm,← directed_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold h; ring
  have sm (i j) : matrix a b w i j = matrix a b w j i := add_comm _ _
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [green _ sm]
  change _ = 2 * ∑ e, w e * h (a e) (b e)
  simp only [mul_assoc]
  change ∑ i, ∑ j, (directed a b w i j + directed a b w j i) * h i j = _
  simp only [add_mul,sum_add_distrib]
  rw [rev,directed_sum,two_mul]

omit [Fintype V] in
theorem matrix_pos (pos : ∀ e, 0 ≤ w e) (i j) : 0 ≤ matrix a b w i j := by
  have nn (u v) : 0 ≤ directed a b w u v := by
    apply sum_nonneg
    intro e _
    split_ifs <;> first | exact pos _ | exact le_rfl
  exact add_nonneg (nn i j) (nn j i)

omit [Fintype V] in
theorem support (p : V → ℂ) (d : ℝ)
    (len : ∀ e, w e ≠ 0 → dist (p (a e)) (p (b e)) = d) (i j)
    (h : 0 < matrix a b w i j) : dist (p i) (p j) = d := by
  have vanish (x y) (ne : dist (p x) (p y) ≠ d) : directed a b w x y = 0 := by
    apply sum_eq_zero
    intro e _
    split_ifs with h k
    · exact by_contra fun nz => ne (by rw [← h,← k]; exact len e nz)
    · rfl
    · rfl
  by_contra ne
  rw [matrix,vanish i j ne,vanish j i (by rw [dist_comm]; exact ne)] at h
  linarith

def signed (s : E → ℝ) (f g : V → ℝ) :=
  ∑ e, w e * (s e * ((f (a e)-f (b e))*(g (a e)-g (b e))))

theorem scalar (p : V → ℂ) (D : ℝ) (big : 2 ≤ D)
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (upper : ∀ i j, dist (p i) (p j) ≤ D)
    (matchD : ∀ i j k, dist (p i) (p j) = D → dist (p i) (p k) = D → j = k)
    (active : ∀ e, dist (p (a e)) (p (b e)) = 1 ∨ dist (p (a e)) (p (b e)) = D)
    (pos : ∀ e, 0 ≤ w e)
    (s : E → ℝ) (hs : ∀ e, s e = if dist (p (a e)) (p (b e)) = 1 then 1 else -1)
    (eq : ∀ c : ℂ → ℝ, (c = Complex.re ∨ c = Complex.im) →
       ∀ g, signed a b w s g (c ∘ p) = 0) (f : V → ℝ) :
    0 ≤ signed a b w s f f := by
  let W := fun d e => if dist (p (a e)) (p (b e)) = d then w e else 0
  let M := fun d => matrix a b (W d)
  have len (d) (i j) : 0 < M d i j → dist (p i) (p j) = d := by
    apply support
    intro e ne
    by_contra h
    exact ne (if_neg h)
  have sm (d) (i j) : M d i j = M d j i := add_comm _ _
  have nn (d) : ∀ i j, 0 ≤ M d i j :=
    matrix_pos a b _ (fun e => by unfold W; split <;> simp [pos])
  have splitForm (u v) : signed a b w s u v = form (M 1) u v - form (M D) u v := by
    unfold M signed
    rw [matrix_form,matrix_form,← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    rw [hs]
    unfold W
    rcases active e with h|h
    · simp [h,show (1:ℝ) ≠ D by linarith]
    · simp [h,show D ≠ 1 by linarith]
  rw [splitForm]
  apply sub_nonneg.mpr
  apply Diameter.bound _ _ p sep (len 1) (sm 1) (nn 1) (sm D) (nn D)
    D (by linarith) upper (len D) (fun i j k h g => matchD i j k (len D i j h) (len D i k g))
  intro c hc g
  exact sub_eq_zero.mp ((splitForm g _).symm.trans (eq c hc g))

open scoped RealInnerProductSpace
theorem inner_complex (x y : ℂ) : ⟪x,y⟫ = x.re*y.re + x.im*y.im := by
  have h := norm_add_sq_real x y
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,Complex.add_re,Complex.add_im] at h
  nlinarith
end
end Erdos99Local.Signed
open Erdos99Local.Signed Metric Finset
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro A sep _ D big matching S active V d σ B R stress T w hw x
  let L := Complex.orthonormalBasisOneI.repr.symm
  let p := fun i : A => L i.val
  let a := fun e : S => e.val.1
  let b := fun e : S => e.val.2
  have distP (i j : A) : dist (p i) (p j) = dist i.val j.val := L.dist_map _ _
  have apart (i j : A) (ne : i ≠ j) : 1 ≤ dist (p i) (p j) := by
    rw [distP]
    exact sep _ i.property _ j.property (fun e => ne (Subtype.ext e))
  have upper (i j : A) : dist (p i) (p j) ≤ D := by
    rw [distP]
    exact dist_le_diam_of_mem A.finite_toSet.isBounded i.property j.property
  have unique (i j k : A) (h : dist (p i) (p j) = D) (g : dist (p i) (p k) = D) : j = k := by
    rw [distP] at h g
    by_contra ne
    exact matching ⟨_,i.property,_,j.property,_,k.property,fun e => ne (Subtype.ext e),h,g⟩
  have acts (e : S) : dist (p (a e)) (p (b e)) = 1 ∨ dist (p (a e)) (p (b e)) = D := by
    rw [distP]
    exact active _ e.property
  have sign (e : S) : σ e = if dist (p (a e)) (p (b e)) = 1 then 1 else -1 := by
    rw [distP]
  have row (e : S) (u v : V) :
      B e u v = σ e * ⟪L (u (a e)) - L (u (b e)),L (v (a e)) - L (v (b e))⟫ := by
    rw [← map_sub,← map_sub,L.inner_map_map]
    rfl
  have weak (c : ℂ → ℝ) (hc : c = Complex.re ∨ c = Complex.im) (g : A → ℝ) :
      signed a b w σ g (c ∘ p) = 0 := by
    let lift := fun t => if c = Complex.re then Complex.mk t 0 else Complex.mk 0 t
    let u : V := fun i => L.symm (lift (g i))
    have test (e : S) : w e * R u e =
        2 * (w e * (σ e * ((g (a e)-g (b e))*(c (p (a e))-c (p (b e)))))) := by
      change w e * (2 * B e (fun i => i.val) u) = _
      rw [row,inner_complex]
      have ne : Complex.im ≠ Complex.re := by
        intro h
        have := congrFun h Complex.I
        norm_num at this
      rcases hc with rfl|rfl <;> simp [u,p,lift,ne] <;> ring
    have eq := hw.2.2 u
    simp_rw [test,← mul_sum] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
  let f := fun i => (L (x i)).re
  let g := fun i => (L (x i)).im
  have nonneg := scalar a b w p D big apart upper unique acts hw.1 σ sign weak
  apply le_trans (add_nonneg (nonneg f) (nonneg g))
  unfold signed
  rw [← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  rw [row,inner_complex]
  simp only [Complex.sub_re,Complex.sub_im,f,g]
  ring
