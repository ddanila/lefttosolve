import Mathlib

/-! A finite repetition bound for the LORO turn word. -/
namespace Loro

def BlockPeriod (turn : ℕ → Prop) (L D : ℕ) : Prop :=
  0 < D ∧ ∀ i, i + D < L → (turn (i+D) ↔ turn i)

/-- A shorter shift that agrees at D consecutive interior positions
agrees throughout a D-periodic word. -/
lemma propagate {turn : ℕ → Prop} {L D q a : ℕ}
    (per : BlockPeriod turn L D) (hq : 0 < q) (room : a+D+q ≤ L)
    (inside : ∀ t < D, turn (a+t+q) ↔ turn (a+t)) :
    BlockPeriod turn L q := by
  have pos := per.1
  have forward (i : ℕ) (lo : a ≤ i) (hi : i+q < L) :
      turn (i+q) ↔ turn i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < a+D
      · convert inside (i-a) (by omega) using 1 <;> rw [Nat.add_sub_of_le lo]
      have prev := ih (i-D) (by omega) (by omega) (by omega)
      have left := per.2 (i-D+q) (by omega)
      have right := per.2 (i-D) (by omega)
      rw [show i-D+q+D = i+q by omega] at left
      rw [Nat.sub_add_cancel (by omega : D ≤ i)] at right
      exact left.trans (prev.trans right.symm)
  refine ⟨hq, fun i hi => ?_⟩
  suffices back : ∀ k j : ℕ, a ≤ j+k → j+q < L → (turn (j+q) ↔ turn j) from
    back a i (by omega) hi
  intro k
  induction k with
  | zero => intro j h h'; exact forward j (by omega) h'
  | succ k ih =>
    intro j h h'
    by_cases hj : a ≤ j
    · exact forward j hj h'
    have next := ih (j+D) (by omega) (by omega)
    rw [show j+D+q = j+q+D by omega] at next
    exact (per.2 (j+q) (by omega)).symm.trans (next.trans (per.2 j (by omega)))

/-- If all columns stay below 2^k, a period D cannot cover
2D + ⌊D/2⌋ + 2k + 6 successive row transitions. -/
theorem short_blocks (turn : ℕ → Prop) (x : ℕ → ℕ) (B L k : ℕ)
    (size : ∀ i ≤ L, 0 < x i ∧ x i < 2^k)
    (law : ∀ i < L, (turn i → x (i+1) + 2*x i = 4*(B+i)+1) ∧
                        (¬turn i → x (i+1) = 2*x i))
    (d : ℕ) (periodic : BlockPeriod turn L d) :
    L < 2*d + d/2 + 2*k + 6 := by
  classical
  by_contra! big
  have ex : ∃ D, BlockPeriod turn L D := ⟨d,periodic⟩
  let D := Nat.find ex
  have per : BlockPeriod turn L D := Nat.find_spec ex
  have pos := per.1
  have le : D ≤ d := Nat.find_min' ex periodic
  let z (i : ℕ) : ℤ := x (i+D) - (x i : ℤ)
  have step (i : ℕ) (hi : i+D < L) :
      (turn i → z (i+1) = 4*D - 2*z i) ∧ (¬turn i → z (i+1) = 2*z i) := by
    have a := law i (by omega)
    have b := law (i+D) hi
    have p := per.2 i hi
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
  have alt (i : ℕ) (hi : i+D < L) :
      z (i+1) = 2*z i ∨ z (i+1) = 4*D - 2*z i := by
    by_cases t : turn i
    · exact Or.inr ((step i hi).1 t)
    exact Or.inl ((step i hi).2 t)
  have trap (i : ℕ) (hi : i+D+k ≤ L) : 0 ≤ z i ∧ z i ≤ 2*D := by
    by_contra h
    have grow (t : ℕ) (ht : t ≤ k) :
        z (i+t) ≤ -(2^t : ℤ) ∨ 2*D + (2^t : ℤ) ≤ z (i+t) := by
      induction t with
      | zero => simp only [Nat.add_zero,pow_zero]; omega
      | succ t ih =>
        specialize ih (by omega)
        have := alt (i+t) (by omega)
        rw [pow_succ,← Nat.add_assoc]
        omega
    have bad := grow k le_rfl
    have l := size (i+k) (by omega)
    have r := size (i+k+D) (by omega)
    have cast : (2:ℤ)^k = ((2^k:ℕ):ℤ) := by norm_cast
    unfold z at bad
    rw [cast] at bad
    omega
  have nz (i : ℕ) (hi : i+D+2*k ≤ L) : z i ≠ 0 := by
    intro hz
    have grow (t : ℕ) (ht : t ≤ k) : z (i+t) = 0 ∧ 2^t ≤ x (i+t) := by
      induction t with
      | zero =>
        simp only [Nat.add_zero,pow_zero]
        exact ⟨hz,(size i (by omega)).1⟩
      | succ t ih =>
        specialize ih (by omega)
        have n : ¬ turn (i+t) := by
          intro h
          have := (step (i+t) (by omega)).1 h
          have := (trap (i+t+1) (by omega)).2
          omega
        have a := (step (i+t) (by omega)).2 n
        have b := (law (i+t) (by omega)).2 n
        rw [pow_succ,← Nat.add_assoc]
        omega
    exact (size (i+k) (by omega)).2.not_ge (grow k le_rfl).2
  have mod4 (i : ℕ) (hi : i < D) : 4 ∣ z (i+2) := by
    rcases alt i (by omega) with a|a <;> rcases alt (i+1) (by omega) with b|b <;>
      rw [show i+2 = i+1+1 by rfl, b, a]
    · exact ⟨z i,by ring⟩
    · exact ⟨D-z i,by ring⟩
    · exact ⟨2*D-z i,by ring⟩
    · exact ⟨z i-D,by ring⟩
  have sync (i j : ℕ) (hi : i ≤ D+D/2+2) (hj : j ≤ D+D/2+2) (e : z i = z j) :
      (turn i ↔ turn j) ∧ z (i+1) = z (j+1) := by
    have a := trap (i+1) (by omega)
    have b := trap (j+1) (by omega)
    have bound (r : ℕ) (hr : r ≤ D+D/2+3) : z r < 2*D := by
      have c := trap r (by omega)
      have d := trap (r+1) (by omega)
      have f := nz (r+1) (by omega)
      by_cases t : turn r
      · have := (step r (by omega)).1 t; omega
      have := (step r (by omega)).2 t; omega
    have l := bound (i+1) (by omega)
    have r := bound (j+1) (by omega)
    have u := step i (by omega)
    have v := step j (by omega)
    by_cases s : turn i <;> by_cases t : turn j <;> simp [s,t] at u v ⊢ <;> omega
  have limits (r : ℕ) (hr : r < D) : 0 < z (r+2) ∧ z (r+2) ≤ 2*D := by
    have := trap (r+2) (by omega)
    have ne := nz (r+2) (by omega)
    omega
  let f : Fin (D/2+1) → Fin (D/2) := fun i =>
    ⟨((z (i.val+2)).toNat / 4)-1,by
      have := limits (i.val) (by omega)
      obtain ⟨a,ha⟩ := mod4 (i.val) (by omega)
      omega⟩
  have coll : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp coll
  have shorter (i j : Fin (D/2+1)) (lt : i < j) (eq : f i = f j) : False := by
    have ii := limits (i.val) (by omega)
    have jj := limits (j.val) (by omega)
    obtain ⟨a,ha⟩ := mod4 (i.val) (by omega)
    obtain ⟨b,hb⟩ := mod4 (j.val) (by omega)
    have fe := congrArg Fin.val eq
    dsimp [f] at fe
    have equal (t : ℕ) (ht : t < D) : z (i.val+2+t) = z (j.val+2+t) := by
      induction t with
      | zero => simp only [Nat.add_zero]; omega
      | succ t ih => exact (sync _ _ (by omega) (by omega) (ih (by omega))).2
    have short : BlockPeriod turn L (j.val-i.val) := by
      apply propagate (a := i.val+2) per (by omega) (by omega)
      intro t ht
      rw [show i.val+2+t+(j.val-i.val) = j.val+2+t by omega]
      exact (sync _ _ (by omega) (by omega) (equal t ht)).1.symm
    have minD : D ≤ j.val-i.val := Nat.find_min' ex short
    omega
  rcases lt_or_gt_of_ne ne with l|l
  · exact shorter i j l e
  exact shorter j i l e.symm

private lemma gap_shift {n : ℕ → ℕ} {M p : ℕ} (mono : StrictMono n)
    (same : ∀ i < M, n (i+p+1) - n (i+p) = n (i+1) - n i)
    (i : ℕ) (hi : i ≤ M) : n (i+p) = n i + (n p - n 0) := by
    induction i with
    | zero =>
      rw [zero_add]
      exact (Nat.add_sub_of_le (mono.monotone (Nat.zero_le p))).symm
    | succ i ih =>
      specialize ih (by omega)
      have := same i (by omega)
      have : n i < n (i+1) := mono (Nat.lt_succ_self i)
      have : n (i+p) < n (i+p+1) := mono (Nat.lt_succ_self (i+p))
      rw [show i+1+p = i+p+1 by omega]
      omega

/-- A finite certificate on gap blocks. Only rows through M+p are used.
Extend their indices strictly increasingly beyond that point in any way. -/
theorem short_gap_blocks (n x : ℕ → ℕ) (M p k : ℕ) (hp : 0 < p)
    (mono : StrictMono n) (first : 0 < n 0) (seed : 0 < x 0)
    (law : ∀ i < M+p, 7 ≤ x (i+1) ∧ x (i+1) + 3 ≤ 2*n (i+1) ∧
      x (i+1) + x i * 2^(n (i+1) - n i) + 3 = 4*n (i+1))
    (same : ∀ i < M, n (i+p+1) - n (i+p) = n (i+1) - n i)
    (cap : 2*n (M+p) < 2^k) :
    n M - n 0 < (n p - n 0) + (n p - n 0)/2 + 2*k + 6 := by
  let D := n p - n 0
  have pos : 0 < D := Nat.sub_pos_of_lt (mono hp)
  have shift := gap_shift mono same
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
  have small (i t : ℕ) (hi : i < M+p) (ht : n i + t < n (i+1)) :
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
    have eq := (law i hi).2.2
    have low := (law i hi).1
    rw [show n (i+1)-n i = s+1 by unfold s; omega,pow_succ,← mul_assoc] at eq
    unfold s at *
    omega
  have bound (r : ℕ) (hr : n 0 ≤ r) (hr' : r ≤ n (M+p)) :
      0 < y r ∧ y r < 2^k := by
    obtain ⟨lo,hi⟩ := interval r hr
    have le := mono.le_iff_le.mp (lo.trans hr')
    have xp : 0 < x (idx r) := by
      cases e : idx r with
      | zero => exact seed
      | succ i => have := (law i (by omega)).1; omega
    refine ⟨Nat.mul_pos xp (by positivity),?_⟩
    by_cases h : idx r < M+p
    · have hsmall := small (idx r) (r-n (idx r)) h (by omega)
      rw [Nat.add_sub_of_le lo] at hsmall
      unfold y
      omega
    have eq : idx r = M+p := by omega
    rw [eq] at lo
    have last := (law (M+p-1) (by omega)).2.1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M+p)] at last
    unfold y
    rw [eq,Nat.sub_eq_zero_of_le hr',pow_zero,mul_one]
    omega
  have step (r : ℕ) (hr : n 0 ≤ r) (hr' : r < n (M+p)) :
      (turn r → y (r+1) + 2*y r = 4*r+1) ∧ (¬turn r → y (r+1) = 2*y r) := by
    obtain ⟨lo,hi⟩ := interval r hr
    have hidx := mono.lt_iff_lt.mp (lo.trans_lt hr')
    constructor
    · intro t
      change r+1 = n (idx r+1) at t
      have eq := (law (idx r) hidx).2.2
      have next := unique (r+1) (idx r+1) t.ge (t.trans_lt (mono (Nat.lt_succ_self _)))
      unfold y
      rw [next,← t,Nat.sub_self,pow_zero,mul_one]
      rw [← t, show r+1-n (idx r) = r-n (idx r)+1 by omega,pow_succ,← mul_assoc] at eq
      omega
    · intro t
      change r+1 ≠ n (idx r+1) at t
      have next := unique (r+1) (idx r) (by omega) (by omega)
      unfold y
      rw [next,show r+1-n (idx r) = r-n (idx r)+1 by omega,pow_succ,← mul_assoc,mul_comm _ 2]
  let L := n (M+p) - n 0
  have last := shift M le_rfl
  have ge := mono.monotone (Nat.zero_le M)
  have per : BlockPeriod (fun i => turn (n 0+i)) L D := by
    refine ⟨pos,?_⟩
    intro i hi
    unfold L at hi
    let r := n 0+i
    have hr : r < n M := by unfold r; omega
    obtain ⟨lo,up⟩ := interval r (by unfold r; omega)
    have l := mono.lt_iff_lt.mp (lo.trans_lt hr)
    have left := shift (idx r) (by omega)
    have right := shift (idx r+1) (by omega)
    rw [show idx r+1+p = idx r+p+1 by omega] at right
    dsimp only
    rw [← Nat.add_assoc]
    change turn (r+D) ↔ turn r
    unfold turn
    rw [unique (r+D) (idx r+p) (by omega) (by omega)]
    omega
  have result := short_blocks (fun i => turn (n 0+i)) (fun i => y (n 0+i)) (n 0) L k
    (fun i hi => bound _ (by omega) (by unfold L at hi; omega))
    (fun i hi => by
      rw [← Nat.add_assoc]
      exact step _ (by omega) (by unfold L at hi; omega)) D per
  unfold L D at *
  omega

/-- If the gaps contain three consecutive copies of a word of length p,
the span of one copy is at most logarithmic in the final row.
Start the chain at any turn, without constraints on earlier gaps. -/
theorem three_copies (n x : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (mono : StrictMono n) (first : 0 < n 0) (seed : 0 < x 0)
    (law : ∀ i < 3*p, 7 ≤ x (i+1) ∧ x (i+1) + 3 ≤ 2*n (i+1) ∧
      x (i+1) + x i * 2^(n (i+1) - n i) + 3 = 4*n (i+1))
    (same : ∀ i < 2*p, n (i+p+1) - n (i+p) = n (i+1) - n i) :
    n p - n 0 < 4 * Nat.log 2 (2*n (3*p)) + 16 := by
  have cap := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*n (3*p))
  have b := short_gap_blocks n x (2*p) p (Nat.log 2 (2*n (3*p))+1) hp mono first seed
    (fun i hi => law i (by omega)) same (by rw [show 2*p+p = 3*p by omega]; exact cap)
  have e := gap_shift mono same p (by omega)
  rw [← two_mul] at e
  have := mono hp
  omega

#print axioms three_copies
end Loro
