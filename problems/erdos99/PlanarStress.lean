import PlanarCurrent
import Network
import CyclicEnergy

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

#print axioms network_bound
end
end Erdos99Local.Network
