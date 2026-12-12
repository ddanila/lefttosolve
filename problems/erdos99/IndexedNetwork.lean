import PlanarStress
import HalfTurn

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

#print axioms stress_bound
end
end Erdos99Local.Indexed
