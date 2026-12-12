import Mathlib

/-! No eventually periodic turn pattern in a surviving LORO orbit. -/
namespace Loro

def EventuallyRepeats (turn : ℕ → Prop) (D : ℕ) : Prop :=
  0 < D ∧ ∃ N, ∀ r ≥ N, turn (r+D) ↔ turn r

/-- An orbit of the difference map outside its invariant interval escapes
at least twice as far on each step. This contradicts the linear row bound. -/
lemma trapped {D : ℕ} (z : ℕ → ℤ) {N : ℕ}
    (size : ∀ i ≥ N, -(2*(i:ℤ)) ≤ z i ∧ z i ≤ 2*((i:ℤ)+D))
    (step : ∀ i ≥ N, z (i+1) = 2*z i ∨ z (i+1) = 4*D - 2*z i) :
    ∀ i ≥ N, 0 ≤ z i ∧ z i ≤ 2*D := by
  intro i hi
  by_contra h
  have grow (k : ℕ) : z (i+k) ≤ -(2^k : ℤ) ∨ 2*D + (2^k : ℤ) ≤ z (i+k) := by
    induction k with
    | zero => simp only [Nat.add_zero,pow_zero]; omega
    | succ k ih =>
      have := step (i+k) (by omega)
      rw [pow_succ,← Nat.add_assoc]
      omega
  let k := 2*i+6
  have big : 2*(i+k:ℤ) < 2^k := by
    have strong : 6*(i:ℤ)+12 < 2^(2*i+6) := by
      clear k grow h hi
      induction i with
      | zero => norm_num
      | succ i ih =>
        rw [show 2*(i+1)+6 = 2*i+6+2 by omega,pow_add]
        norm_num
        linarith
    unfold k
    push_cast
    linarith
  have := grow k
  have lim := size (i+k) (by omega)
  omega

theorem aperiodic_turns (turn : ℕ → Prop) (x : ℕ → ℕ) (B : ℕ)
    (size : ∀ r ≥ B, x r ≤ 2*r)
    (law : ∀ r ≥ B, (turn r → x (r+1) + 2*x r = 4*r+1) ∧
                        (¬turn r → x (r+1) = 2*x r))
    (often : ∀ k, ∃ i ≥ k, turn i) :
    ¬ ∃ D, EventuallyRepeats turn D := by
  classical
  intro ex
  let D := Nat.find ex
  obtain ⟨pos,M,period⟩ : EventuallyRepeats turn D := Nat.find_spec ex
  let N := max B M
  let z (i : ℕ) : ℤ := x (i+D) - (x i : ℤ)
  have step (i : ℕ) (hi : N ≤ i) :
      (turn i → z (i+1) = 4*D - 2*z i) ∧ (¬turn i → z (i+1) = 2*z i) := by
    have a := law i (by unfold N at hi; omega)
    have b := law (i+D) (by unfold N at hi; omega)
    have p := period i (by unfold N at hi; omega)
    unfold z
    rw [show i+1+D = i+D+1 by omega]
    constructor
    · intro t
      have l := a.1 t
      have r := b.1 (p.mpr t)
      omega
    · intro t
      have l := a.2 t
      have r := b.2 (mt p.mp t)
      omega
  have trap : ∀ i ≥ N, 0 ≤ z i ∧ z i ≤ 2*D := by
    apply trapped
    · intro i hi
      have l := size i (by unfold N at hi; omega)
      have r := size (i+D) (by unfold N at hi; omega)
      unfold z
      omega
    · intro i hi
      by_cases t : turn i
      · exact Or.inr ((step i hi).1 t)
      exact Or.inl ((step i hi).2 t)
  have nz (i : ℕ) (hi : N ≤ i) : z i ≠ 0 := by
    intro hz
    obtain ⟨j,hj,t⟩ := often i
    have zero (r : ℕ) (hr : i ≤ r) : z r = 0 := by
      induction r, hr using Nat.le_induction with
      | base => exact hz
      | succ r hr ih =>
        obtain ⟨a,b⟩ := step r (by omega)
        have := trap (r+1) (by omega)
        by_cases f : turn r
        · specialize a f; omega
        specialize b f; omega
    have h := zero j hj
    have eq := (step j (by omega)).1 t
    have := trap (j+1) (by omega)
    omega
  have mod4 (i : ℕ) (hi : N ≤ i) : 4 ∣ z (i+2) := by
    have alt (j : ℕ) (hj : N ≤ j) :
        z (j+1) = 2*z j ∨ z (j+1) = 4*D - 2*z j := by
      by_cases t : turn j
      · exact Or.inr ((step j hj).1 t)
      exact Or.inl ((step j hj).2 t)
    rcases alt i hi with a|a <;> rcases alt (i+1) (by omega) with b|b <;>
      rw [show i+2 = i+1+1 by rfl, b, a]
    · exact ⟨z i,by ring⟩
    · exact ⟨D-z i,by ring⟩
    · exact ⟨2*D-z i,by ring⟩
    · exact ⟨z i-D,by ring⟩
  have sync (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (e : z i = z j) :
      (turn i ↔ turn j) ∧ z (i+1) = z (j+1) := by
    have a := trap (i+1) (by omega)
    have b := trap (j+1) (by omega)
    have bound (r : ℕ) (hr : N ≤ r) : z r < 2*D := by
      have c := trap r hr
      have d := trap (r+1) (by omega)
      have f := nz (r+1) (by omega)
      by_cases t : turn r
      · have := (step r hr).1 t; omega
      have := (step r hr).2 t; omega
    have l := bound (i+1) (by omega)
    have r := bound (j+1) (by omega)
    have u := step i hi
    have v := step j hj
    by_cases s : turn i <;> by_cases t : turn j <;> simp [s,t] at u v ⊢ <;> omega
  have limits (r : ℕ) (hr : N ≤ r) : 0 < z (r+2) ∧ z (r+2) ≤ 2*D := by
    have := trap (r+2) (by omega)
    have ne := nz (r+2) (by omega)
    omega
  let f : Fin D → Fin (D-1) := fun i =>
    ⟨((z (N+i.val+2)).toNat / 4)-1,by
      have := limits (N+i.val) (by omega)
      obtain ⟨a,ha⟩ := mod4 (N+i.val) (by omega)
      omega⟩
  have coll : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp coll
  have shorter (i j : Fin D) (lt : i < j) (eq : f i = f j) : False := by
    have ii := limits (N+i.val) (by omega)
    have jj := limits (N+j.val) (by omega)
    obtain ⟨a,ha⟩ := mod4 (N+i.val) (by omega)
    obtain ⟨b,hb⟩ := mod4 (N+j.val) (by omega)
    have fe := congrArg Fin.val eq
    dsimp [f] at fe
    have equal (t : ℕ) : z (N+i.val+2+t) = z (N+j.val+2+t) := by
      induction t with
      | zero => simp only [Nat.add_zero]; omega
      | succ t ih => exact (sync _ _ (by omega) (by omega) ih).2
    have per : EventuallyRepeats turn (j.val-i.val) := by
      refine ⟨by omega,N+i.val+2,?_⟩
      intro r hr
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [show N+i.val+2+t+(j.val-i.val) = N+j.val+2+t by omega]
      exact (sync _ _ (by omega) (by omega) (equal t)).1.symm
    have le : D ≤ j.val-i.val := Nat.find_min' ex per
    omega
  rcases lt_or_gt_of_ne ne with l|l
  · exact shorter i j l e
  exact shorter j i l e.symm


/-- Interpolate the individual rows between consecutive folds. -/
theorem no_periodic_gaps (n x : ℕ → ℕ) (first : 0 < n 0)
    (law : ∀ i, n i < n (i+1) ∧ 7 ≤ x (i+1) ∧
      x (i+1) + x i * 2^(n (i+1) - n i) + 3 = 4*n (i+1)) :
    ∀ p : ℕ, 0 < p → ∀ N, ∃ i ≥ N,
      n (i+p+1) - n (i+p) ≠ n (i+1) - n i := by
  intro p hp N
  by_contra! h
  have mono : StrictMono n := strictMono_nat_of_lt_succ fun i => (law i).1
  let D := n (N+p) - n N
  have pos : 0 < D := Nat.sub_pos_of_lt (mono (by omega))
  have shift (i : ℕ) (hi : N ≤ i) : n (i+p) = n i + D := by
    induction i, hi using Nat.le_induction with
    | base => unfold D; omega
    | succ i hi ih =>
      have l := (law i).1
      have u := (law (i+p)).1
      have e := h i hi
      rw [show i+1+p = i+p+1 by omega]
      omega
  have ex (r : ℕ) : ∃ i, r < n (i+1) := ⟨r,lt_of_lt_of_le (Nat.lt_succ_self r) (mono.id_le (r+1))⟩
  let idx (r : ℕ) := Nat.find (ex r)
  have interval (r : ℕ) (hr : n 0 ≤ r) : n (idx r) ≤ r ∧ r < n (idx r+1) := by
    refine ⟨?_,Nat.find_spec (ex r)⟩
    cases e : idx r with
    | zero => exact hr
    | succ i =>
      have hi : i < Nat.find (ex r) := show i < idx r by omega
      exact le_of_not_gt (Nat.find_min (ex r) hi)
  have unique (r i : ℕ) (lo : n i ≤ r) (hi : r < n (i+1)) : idx r = i := by
    obtain ⟨a,b⟩ := interval r ((mono.monotone (Nat.zero_le i)).trans lo)
    have l := mono.lt_iff_lt.mp (lo.trans_lt b)
    have u := mono.lt_iff_lt.mp (a.trans_lt hi)
    omega
  let y (r : ℕ) := x (idx r) * 2^(r-n (idx r))
  let turn (r : ℕ) := r+1 = n (idx r+1)
  have small (i t : ℕ) (ht : n i + t < n (i+1)) :
      x i * 2^t ≤ 2*(n i + t) := by
    by_contra! big
    have grow (s : ℕ) (hs : t ≤ s) : 2*(n i + s) < x i * 2^s := by
      induction s, hs using Nat.le_induction with
      | base => exact big
      | succ s hs ih =>
        rw [pow_succ,← mul_assoc]
        have := mono.monotone (Nat.zero_le i)
        omega
    let s := n (i+1)-n i-1
    have prev := grow s (by unfold s; omega)
    have eq := (law i).2.2
    have low := (law i).2.1
    rw [show n (i+1)-n i = s+1 by unfold s; omega,pow_succ,← mul_assoc] at eq
    unfold s at *
    omega
  apply aperiodic_turns turn y (n 0)
  · intro r hr
    have := (interval r hr).1
    have hi := (interval r hr).2
    have hsmall := small (idx r) (r-n (idx r)) (by omega)
    rw [Nat.add_sub_of_le this] at hsmall
    exact hsmall
  · intro r hr
    obtain ⟨lo,hi⟩ := interval r hr
    constructor
    · intro t
      change r+1 = n (idx r+1) at t
      have eq := (law (idx r)).2.2
      have next := unique (r+1) (idx r+1) t.ge (t.trans_lt (law _).1)
      unfold y
      rw [next,← t,Nat.sub_self,pow_zero,mul_one]
      rw [← t, show r+1-n (idx r) = r-n (idx r)+1 by omega,pow_succ,← mul_assoc] at eq
      omega
    · intro t
      change r+1 ≠ n (idx r+1) at t
      have next := unique (r+1) (idx r) (by omega) (by omega)
      unfold y
      rw [next,show r+1-n (idx r) = r-n (idx r)+1 by omega,pow_succ,← mul_assoc,mul_comm _ 2]
  · intro k
    have hi := (law k).1
    have : k ≤ n k := mono.id_le k
    refine ⟨n (k+1)-1,by omega,?_⟩
    unfold turn
    rw [unique _ k (by omega) (by omega)]
    omega
  · refine ⟨D,pos,n N,?_⟩
    intro r hr
    obtain ⟨lo,hi⟩ := interval r ((mono.monotone (Nat.zero_le N)).trans hr)
    have l := mono.lt_iff_lt.mp (hr.trans_lt hi)
    have left := shift (idx r) (by omega)
    have right := shift (idx r+1) (by omega)
    rw [show idx r+1+p = idx r+p+1 by omega] at right
    unfold turn
    rw [unique (r+D) (idx r+p) (by omega) (by omega)]
    omega

#print axioms no_periodic_gaps
end Loro
