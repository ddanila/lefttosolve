import Mathlib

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

#print axioms pair_exists
#print axioms transfer_energy
#print axioms transfer_load
end
end Erdos99Local.Network
