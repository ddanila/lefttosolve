import OMAStatements.S_oeis_a373867

/-!
Comparison with Section 7 of Minh Khoa Pham, Hexagon 2612.02660v1.
The analytic implication and the finite test are explicit inputs.
The three elementary growth estimates below use only Mathlib.
-/

namespace Leyland
open Real OMA.S_oeis_a373867

noncomputable def H (x y : ℕ) : ℝ :=
  y * log x - log (Nat.gcd (x^y) (y^x))

def Box (x y : ℕ) : Prop := if x ≤ 11 then y ≤ 550 else y ≤ 400

noncomputable def Charge (x y : ℕ) : ℝ :=
  if x ≤ 11 then log x + log y else log (x.gcd y)

def OutsideEstimate := ∀ x y : ℕ, 1 < x → x < y → ¬ Box x y →
  IsPerfectPower (x^y+y^x) → 12 + 2 * log (x.gcd y) < H x y →
  H x y ≤ 173 + 23.4 * Charge x y

def FiniteCheck := ∀ x y : ℕ, 1 < x → x < y → Box x y →
  IsPerfectPower (x^y+y^x) → (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)

theorem basic (x y : ℕ) (hx : 1 < x) (hxy : x < y) :
    y * log x - x * log y ≤ H x y := by
  have hp := Nat.gcd_pos_of_pos_left (y^x) (show 0 < x^y by positivity)
  have hy : 0 < y^x := pow_pos (by omega) _
  have h := Real.log_le_log (show (0:ℝ) < ↑(Nat.gcd (x^y) (y^x)) by exact_mod_cast hp)
    (show (Nat.gcd (x^y) (y^x) : ℝ) ≤ (y:ℝ)^x by exact_mod_cast Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _))
  rw [Real.log_pow] at h
  exact sub_le_sub_left h _

theorem lower_double (x y : ℕ) (hx : 1 < x) (hxy : x < y)
    (hd : 2 * x.gcd y ≤ x) : y * log 2 ≤ H x y := by
  have dd : Nat.gcd (x^y) (y^x) ∣ (x.gcd y)^y := by
    have d := Nat.gcd_dvd_right (x^y) (y^x)
    have t := dvd_trans d (pow_dvd_pow y hxy.le)
    have h := Nat.dvd_gcd (Nat.gcd_dvd_left (x^y) (y^x)) t
    rw [← Nat.factorization_le_iff_dvd
      (Nat.gcd_ne_zero_left (pow_ne_zero _ (by omega : x ≠ 0)))
      (pow_ne_zero _ (Nat.gcd_ne_zero_left (by omega : x ≠ 0)))]
    intro p
    have xp : x ≠ 0 := by omega
    have yp : y ≠ 0 := by omega
    by_cases hp : Nat.Prime p
    · have hfac := (Nat.factorization_le_iff_dvd
        (Nat.gcd_ne_zero_left (pow_ne_zero y xp))
        (Nat.gcd_ne_zero_left (pow_ne_zero y xp))).mpr h p
      refine hfac.trans ?_
      rw [Nat.factorization_gcd (pow_ne_zero y xp) (pow_ne_zero y yp),
          Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
          Nat.factorization_gcd xp yp, Finsupp.inf_apply,
          Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.inf_apply]
      simp only [smul_eq_mul]
      rcases le_total (x.factorization p) (y.factorization p) with le|le
      · rw [min_eq_left le, min_eq_left (Nat.mul_le_mul_left y le)]
      · rw [min_eq_right le, min_eq_right (Nat.mul_le_mul_left y le)]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have dp := Nat.gcd_pos_of_pos_left y (show 0 < x by omega)
  have ap := Nat.gcd_pos_of_pos_left (y^x) (show 0 < x^y by positivity)
  have q : 2^y * Nat.gcd (x^y) (y^x) ≤ x^y := by
    have := Nat.mul_le_mul_left (2^y) (Nat.le_of_dvd (pow_pos dp y) dd)
    rw [← mul_pow] at this
    exact this.trans (Nat.pow_le_pow_left hd y)
  have r := Real.log_le_log (show (0:ℝ) < 2^y * ↑(Nat.gcd (x^y) (y^x)) by positivity)
    (show (2:ℝ)^y * ↑(Nat.gcd (x^y) (y^x)) ≤ (x:ℝ)^y by exact_mod_cast q)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at r
  exact le_sub_iff_add_le.mpr r

theorem line (y : ℝ) (hy : 0 < y) : log y ≤ 5.3 + y / 512 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y / 2^9 by positivity)
  rw [Real.log_div hy.ne' (by norm_num), Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

theorem gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) * (log x - 1) ≤ y * log x - x * log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have t := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at t
  linarith

theorem small_tail {x y : ℕ} (hx : 1 < x) (hxy : x < y) (hu : x ≤ 11)
    (hy : 550 < y) : 173 + 23.4 * (log x + log y) < H x y := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast show 0 < x by omega
  have hu' : (x:ℝ) ≤ 11 := by exact_mod_cast hu
  have hy' : (551:ℝ) ≤ y := by exact_mod_cast show 551 ≤ y by omega
  have hy0 : (0:ℝ) < y := by linarith
  have ly := line _ hy0
  apply lt_of_lt_of_le _ (basic x y hx hxy)
  by_cases e : x = 2
  · subst x
    push_cast
    linarith [Real.log_two_lt_d9,
      mul_lt_mul_of_pos_left Real.log_two_gt_d9 hy0]
  · have hx' : (3:ℝ) ≤ x := by exact_mod_cast show 3 ≤ x by omega
    have low := Real.log_three_gt_d9.trans_le (Real.log_le_log (by norm_num) hx')
    have big := mul_lt_mul_of_pos_left low (show 0 < (y:ℝ) - 23.4 by linarith)
    have ly0 := Real.log_nonneg (show (1:ℝ) ≤ y by linarith)
    linarith [mul_le_mul_of_nonneg_right hu' ly0]

theorem large_tail {x y : ℕ} (hx : 11 < x) (hxy : x < y) (hy : 400 < y) :
    173 + 23.4 * log (x.gcd y) < H x y := by
  let d := x.gcd y
  have dx : d ∣ x := Nat.gcd_dvd_left _ _
  have dy : d ∣ y := Nat.gcd_dvd_right _ _
  have dp : 0 < d := Nat.gcd_pos_of_pos_left y (by omega)
  have pd : (0:ℝ) < d := by exact_mod_cast dp
  have dxi := Nat.le_of_dvd (show 0 < x by omega) dx
  have dxr : (d:ℝ) ≤ x := by exact_mod_cast dxi
  have xlo : (12:ℝ) ≤ x := by exact_mod_cast show 12 ≤ x by omega
  have ylo : (401:ℝ) ≤ y := by exact_mod_cast show 401 ≤ y by omega
  have lx : 2 < log x := by
    have t := Real.log_le_log (show (0:ℝ) < 2^3 by norm_num) (show (2:ℝ)^3 ≤ x by linarith)
    rw [Real.log_pow] at t
    push_cast at t
    linarith [Real.log_two_gt_d9]
  have hgap := (gap (x := (x:ℝ)) (y := (y:ℝ)) (by linarith) (by linarith)).trans
    (basic x y (by omega) hxy)
  change 173 + 23.4 * log d < H x y
  by_cases hd : d ≤ 81
  · have hi : log d < 4.395 := by
      have t := Real.log_le_log pd (show (d:ℝ) ≤ 3^4 by norm_num; exact_mod_cast hd)
      rw [Real.log_pow] at t
      push_cast at t
      linarith [Real.log_three_lt_d9]
    by_cases hd' : d = x
    · have hxr : (x:ℝ) ≤ 81 := by rw [← hd']; exact_mod_cast hd
      have t := mul_lt_mul_of_pos_left (show 1 < log x - 1 by linarith)
        (show 0 < (y:ℝ) - x by linarith)
      linarith
    · have h2 : 2*d ≤ x := by
        have := Nat.le_of_dvd (show 0 < x-d by omega) (Nat.dvd_sub dx (dvd_refl _))
        omega
      have h := lower_double x y (by omega) hxy h2
      linarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ) < y by linarith)]
  · have dlo : (82:ℝ) ≤ d := by exact_mod_cast show 82 ≤ d by omega
    have t := Real.log_le_log (show (0:ℝ) < 3^4 by norm_num)
      (show (3:ℝ)^4 ≤ d by linarith)
    rw [Real.log_pow] at t
    push_cast at t
    have ld : 4.394 < log d := by linarith [Real.log_three_gt_d9]
    have ld' := Real.log_le_log pd dxr
    have sd := Nat.le_of_dvd (show 0 < y-x by omega) (Nat.dvd_sub dy dx)
    have sr : (d:ℝ) ≤ (y:ℝ)-x := by
      rw [le_sub_iff_add_le]
      exact_mod_cast show d+x ≤ y by omega
    have s := mul_le_mul sr (sub_le_sub_right ld' 1) (by linarith) (pd.le.trans sr)
    have r := mul_le_mul (show 58.6 ≤ (d:ℝ)-23.4 by linarith)
      (show 3.394 ≤ log d - 1 by linarith) (by norm_num) (by linarith)
    linarith

theorem reaches (x y : ℕ) (hx : 1 < x) (hxy : x < y) (hb : ¬Box x y) :
    173 + 23.4 * Charge x y < H x y := by
  unfold Charge
  unfold Box at hb
  by_cases small : x ≤ 11
  · rw [if_pos small]
    rw [if_pos small] at hb
    exact small_tail hx hxy small (by omega)
  · rw [if_neg small]
    rw [if_neg small] at hb
    exact large_tail (by omega) hxy (by omega)

theorem inside (h : OutsideEstimate) (x y : ℕ) (hx : 1 < x) (hxy : x < y)
    (hp : IsPerfectPower (x^y+y^x)) : Box x y := by
  by_contra hb
  have hh := reaches x y hx hxy hb
  have hpos := Nat.gcd_pos_of_pos_left y (show 0 < x by omega)
  have nonneg := Real.log_nonneg
    (show (1:ℝ) ≤ x.gcd y by exact_mod_cast show 1 ≤ x.gcd y by omega)
  have charge : log (x.gcd y) ≤ Charge x y := by
    unfold Charge
    split
    · have h1 := Real.log_le_log (show (0:ℝ) < x.gcd y by exact_mod_cast hpos)
        (show (x.gcd y:ℝ) ≤ x by
          exact_mod_cast Nat.le_of_dvd (show 0 < x by omega) (Nat.gcd_dvd_left x y))
      have h2 := Real.log_nonneg (show (1:ℝ) ≤ y by exact_mod_cast show 1 ≤ y by omega)
      linarith
    · exact le_rfl
  exact hh.not_ge (h x y hx hxy hb hp (by linarith))

theorem via_estimate (h : OutsideEstimate) (f : FiniteCheck) :
    type_of% @OMA.S_oeis_a373867.main := by
  intro x y hx hxy
  constructor
  · intro hp
    exact f x y hx hxy (inside h x y hx hxy hp) hp
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by decide,2,5,by decide,by decide⟩
    · exact ⟨by decide,10,2,by decide,by decide⟩

/-- Precisely the needed, forward direction of Pham's Corollary 7.1.
The exponent has to be existential on the converse. -/
def Pham := ∀ x y r z : ℕ, 1 < x → x < y → 2 ≤ r → 1 ≤ z →
  x^y+y^x = z^r → (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6)

theorem via_paper (h : Pham) : type_of% @OMA.S_oeis_a373867.main := by
  intro x y hx hxy
  constructor
  · rintro ⟨pos,z,r,hr,he⟩
    have hz : z ≠ 0 := by
      intro hz
      rw [hz, zero_pow (show r ≠ 0 by omega)] at he
      omega
    exact h x y r z hx hxy hr (by omega) he.symm
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨by decide,2,5,by decide,by decide⟩
    · exact ⟨by decide,10,2,by decide,by decide⟩

def Values := ∀ x y : ℕ, 1 < x → x < y → IsPerfectPower (x^y+y^x) →
    x^y+y^x = 32 ∨ x^y+y^x = 100

theorem small_values (x y : ℕ) (hx : 1 < x) (hxy : x < y)
    (h : x^y+y^x = 32 ∨ x^y+y^x = 100) : (x = 2 ∧ y = 4) ∨ (x = 2 ∧ y = 6) := by
  have hy : y < 7 := by
    by_contra! hge
    have h1 := Nat.pow_le_pow_left (show 2 ≤ x by omega) y
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) hge
    norm_num at h2
    omega
  have tt : ∀ a b : Fin 7, 1 < a.val → a.val < b.val →
      (a.val^b.val+b.val^a.val = 32 ∨ a.val^b.val+b.val^a.val = 100) →
      (a.val = 2 ∧ b.val = 4) ∨ (a.val = 2 ∧ b.val = 6) := by decide +kernel
  exact tt ⟨x,by omega⟩ ⟨y,hy⟩ hx hxy h

theorem source_iff : Values ↔ type_of% @OMA.S_oeis_a373867.main := by
  constructor
  · intro hv
    apply via_paper
    intro x y r z hx hxy hr hz e
    exact small_values _ _ hx hxy (hv x y hx hxy ⟨by positivity, z, r, hr, e.symm⟩)
  · intro ht x y hx hxy hp
    rcases (ht x y hx hxy).mp hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide


/-- The extra shared-prime condition in Section 7, Regime 2(b),
already fails over the whole small-d domain. No test on the
sixth-power ratio is required. -/
def sharedFree (x y : ℕ) : Prop :=
  let g := Nat.gcd (x^y) (y^x)
  Nat.gcd g (x^y / g + y^x / g) = 1

instance (x y : ℕ) : Decidable (sharedFree x y) := by
  unfold sharedFree
  infer_instance

theorem small_v (d v : ℕ) (hd : d ≤ 80) (h : 2^v ≤ d*v) : v ≤ 9 := by
  have far : ∀ k : ℕ, 80*(k+10) < 2^(k+10) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show k+1+10=k+10+1 by omega, pow_succ]
      omega
  by_contra! hbig
  obtain ⟨k,rfl⟩ : ∃ k, v = k + 10 := ⟨v-10,by omega⟩
  exact (far k).not_ge (h.trans (Nat.mul_le_mul_right _ hd))

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 8192 in
theorem no_shared_small (d u v : ℕ) (hd : d ≤ 80) (hu : 1 ≤ u) (hv : u < v)
    (cop : u.Coprime v) (hx : 12 ≤ d*u) (hy : 400 < d*v) (h : 2^v ≤ d*v) :
    sharedFree (d*u) (d*v) := by
  have hv9 := small_v d v hd h
  have cases : ∀ a b : Fin 10, ∀ e : Fin 81, 1 ≤ a.val → a.val < b.val →
      Nat.gcd a.val b.val = 1 → 12 ≤ e.val*a.val → 400 < e.val*b.val → sharedFree (e.val*a.val) (e.val*b.val) := by
    unfold sharedFree
    decide +kernel
  exact cases ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨d,by omega⟩ hu hv cop hx hy

#print axioms no_shared_small

#print axioms basic
#print axioms lower_double
#print axioms line
#print axioms gap
#print axioms small_tail
#print axioms large_tail
#print axioms inside
#print axioms via_estimate
#print axioms via_paper
#print axioms source_iff

end Leyland
