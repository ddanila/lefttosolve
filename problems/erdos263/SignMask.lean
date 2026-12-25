import StrideMass

/-! Polynomial weights with half-integer cuts. Multiplication costs one difference. -/
namespace SignMask263
open Finset AdaptiveWeighted263 OriginScale263 MovingRigidity263

def mask : List ℕ → ℕ → ℤ
  | [], _ => 1
  | c::cs, i => (2*(i:ℤ)-c)*mask cs i

theorem shift (f : ℕ → ℤ) (r i : ℕ) :
    diff (fun j => f (j+1)) 1 r i = diff f 1 r (i+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [diff,diff,span,span,ih,ih]

theorem commuteCut (f : ℕ → ℤ) (c r i : ℕ) :
    (2*(i:ℤ)-c)*diff f 1 (r+1) i =
    diff (fun j => (2*(j:ℤ)-c)*f j) 1 (r+1) i -
      2*((r:ℤ)+1)*diff (fun j => f (j+1)) 1 r i := by
  induction r generalizing i with
  | zero => simp [diff,span]; ring
  | succ r ih =>
    have a := ih i
    have b := ih (i+1)
    rw [shift] at a b
    rw [shift]
    have recD (g : ℕ → ℤ) : diff g 1 (r+1+1) = span (diff g 1 (r+1)) 1 := rfl
    rw [recD,recD,span,span]
    push_cast at b ⊢
    have v : diff f 1 (r+1) (i+1) = diff f 1 r (i+1+1) - diff f 1 r (i+1) := rfl
    linear_combination b - a + 2*((r:ℤ)+1)*v

theorem linear (f g : ℕ → ℤ) (c : ℤ) (n i : ℕ) :
    boxes (fun j => f j - c*g j) 8 n i = boxes f 8 n i - c*boxes g 8 n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [boxes,window,ih,sum_sub_distrib,mul_sum]

theorem base (f : ℕ → ℤ) (d r i : ℕ) (M : ℤ)
    (bound : ∀ j, i ≤ j → j ≤ i+7*d+8*r → |f j| ≤ M) :
    |boxes (diff f 1 r) 8 (r+d) i| ≤ 8^d*2^r*M := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.add_zero,← scales,pow_zero,one_mul]
    exact upper f r i (fun j a b => bound j a (by omega))
  | succ d ih =>
    rw [← Nat.add_assoc,boxes,window]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := Finset.sum_le_card_nsmul (range 8)
      (fun j => |boxes (diff f 1 r) 8 (r+d) (i+j)|) (8^d*2^r*M) (by
        intro j hj
        have := mem_range.mp hj
        exact ih (i+j) (fun t l u => bound t (by omega) (by omega)))
    simp only [card_range,nsmul_eq_mul] at h
    norm_num at h
    rw [pow_succ]
    linarith

theorem weighted (cs : List ℕ) (f : ℕ → ℤ) (d r : ℕ) (M : ℤ) (mp : 0 ≤ M)
    (cuts : ∀ c ∈ cs, c ≤ 16*(r+d)) (len : cs.length ≤ r)
    (bound : ∀ j ≤ 7*d+8*r, |f j| ≤ M) :
    |boxes (fun j => mask cs j * diff f 1 r j) 8 (r+d) 0| ≤
      8^d*2^r*(24*((r:ℤ)+d))^cs.length*M := by
  induction cs generalizing f d r M with
  | nil =>
    simp only [mask,one_mul,List.length_nil,pow_zero,mul_one]
    exact base f d r 0 M (fun j _ l => bound j (by omega))
  | cons c cs ih =>
    cases r with
    | zero => simp at len
    | succ r =>
      have l : cs.length ≤ r := by simp at len; omega
      have cp := cuts c (by simp)
      have rest : ∀ k ∈ cs, k ≤ 16*(r+1+d) := fun k h => cuts k (by simp [h])
      let T : ℤ := (r:ℤ)+1+d
      have tp : 0 ≤ T := by unfold T; positivity
      let F := fun j : ℕ => (2*(j:ℤ)-c)*f j
      let G := fun j => f (j+1)
      have a := ih F d (r+1) (16*T*M) (by positivity) rest (by omega) (by
        intro j hj
        unfold F
        rw [abs_mul]
        have e : |2*(j:ℤ)-c| ≤ 16*T := by unfold T; rw [abs_le]; omega
        exact mul_le_mul e (bound j hj) (abs_nonneg _) (by positivity))
      have b := ih G (d+1) r M mp (by rw [show r+(d+1)=r+1+d by omega]; exact rest)
        l (fun j hj => bound (j+1) (by omega))
      have eq : (fun j => mask (c::cs) j * diff f 1 (r+1) j) =
          fun j => mask cs j * diff F 1 (r+1) j -
            2*((r:ℤ)+1)*(mask cs j * diff G 1 r j) := by
        funext j
        rw [mask,mul_comm _ (mask cs j),mul_assoc,commuteCut]
        unfold F G
        ring
      rw [eq,linear,List.length_cons]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((r:ℤ)+1))]
      rw [show r+(d+1)=r+1+d by omega] at b
      push_cast at a b ⊢
      have z := mul_le_mul_of_nonneg_left b (by positivity : (0:ℤ) ≤ 2*((r:ℤ)+1))
      apply (add_le_add a z).trans
      rw [pow_succ _ cs.length,pow_succ _ d,pow_succ _ r]
      unfold T
      rw [show (r:ℤ)+(d+1)=r+1+d by ring]
      have y : 0 ≤ (8:ℤ)^d*2^r*(24*((r:ℤ)+1+d))^cs.length*M*d := by positivity
      linarith

#print axioms shift
#print axioms commuteCut
#print axioms linear
#print axioms base
#print axioms weighted

theorem cost (cs : List ℕ) (g : ℕ → ℤ) (n : ℕ) (M : ℤ) (mp : 0 ≤ M)
    (cuts : ∀ c ∈ cs, c ≤ 32*n) (len : cs.length ≤ 2*n)
    (bound : ∀ j ≤ 16*n, |g j| ≤ M)
    (sign : ∀ j ≤ 14*n, 0 ≤ mask cs j * diff g 1 (2*n) j) :
    8^n*(mask cs (7*n)*diff g 1 (2*n) (7*n)) ≤ 4^n*(48*(n:ℤ))^cs.length*M := by
  let h := fun j => mask cs j * diff g 1 (2*n) j
  have a := center h n 0 (fun j _ u => sign j (by omega))
  have b := weighted cs g 0 (2*n) M mp (by intro c l; have := cuts c l; omega) len
    (fun j u => bound j (by omega))
  rw [Nat.zero_add] at a
  rw [pow_zero,one_mul,pow_mul] at b
  push_cast at b
  rw [show (24:ℤ)*(2*(n:ℤ)+0)=48*n by ring] at b
  exact a.trans ((le_abs_self _).trans b)

#print axioms cost
end SignMask263
