import IndexedNetwork
import BalancedBlocks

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

#print axioms connected
end
end Erdos99Local.Connected
