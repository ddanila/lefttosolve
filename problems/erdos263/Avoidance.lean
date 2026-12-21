import DyadicGap

/-! A sequence with the full dyadic limit avoiding every fixed-degree
polynomial test in PolynomialGap.lean. No rationality is assumed. -/
namespace Avoidance263
open Filter Finset Topology PolynomialGap263
open DyadicGap263 (scale)

def base (i : ℕ) := if i % 2 = 0 then 2 else 3
def denom (i : ℕ) := base i ^ (Nat.log (base i) i + 1)

lemma bounds (i : ℕ) (hi : 0 < i) : i < denom i ∧ denom i ≤ 3*i := by
  have b : 1 < base i ∧ base i ≤ 3 := by unfold base; split <;> omega
  refine ⟨Nat.lt_pow_succ_log_self b.1 i,?_⟩
  unfold denom
  rw [pow_succ']
  exact Nat.mul_le_mul b.2 (Nat.pow_log_le_self _ hi.ne')

lemma adjacent (i : ℕ) : (denom (i+1)).Coprime (denom i) := by
  have h : (base (i+1)).Coprime (base i) := by
    unfold base
    split_ifs <;> first | decide | omega
  exact (h.pow_left _).pow_right _

/-- Select a multiple of P with multiplier 1 mod 6, then round up
to a term also 1 mod 6. -/
def coeff (A P c : ℕ) := 6*(((A-7)*c-P)/(6*P))+1
def term (i P : ℕ) :=
  if 14 ≤ i then 6*(coeff (scale i) P (denom i)*P/(6*denom i)+1)+1 else 1

def partialProd : ℕ → ℕ
  | 0 => 1
  | i+1 => partialProd i * term i (partialProd i)
def input (i : ℕ) := term i (partialProd i)

lemma prefixEq (i : ℕ) : partialProd i = ∏ j ∈ range i, input j := by
  induction i with
  | zero => simp [partialProd]
  | succ i ih => rw [prod_range_succ,← ih]; rfl

lemma termData (i P : ℕ) : 0 < term i P ∧ Nat.Coprime 6 (term i P) := by
  unfold term
  split
  · exact ⟨by omega,(Nat.coprime_mul_left_add_right _ _ _).mpr (by simp)⟩
  simp

lemma scaleLarge (i : ℕ) : i < scale i := by
  exact i.lt_two_pow_self.trans (2^i).lt_two_pow_self

lemma rounding (A P c : ℕ) (hp : 0 < P) (pa : P ≤ A) (ha : 14 ≤ A) (hc : 2 ≤ c) :
    let a := coeff A P c
    let B := 6*(a*P/(6*c)+1)+1
    B ≤ A ∧ A*c ≤ B*c+6*A+7*c ∧ a*P ≤ B*c ∧ B*c ≤ a*P+7*c := by
  let q := ((A-7)*c-P)/(6*P)
  let a := coeff A P c
  let r := a*P/(6*c)
  let B := 6*(r+1)+1
  have lo : P ≤ (A-7)*c := by
    have := Nat.mul_le_mul_left (A-7) hc
    omega
  have q1 : 6*P*q ≤ (A-7)*c-P := Nat.mul_div_le _ _
  have q2 : (A-7)*c-P < 6*P*q+6*P := by
    unfold q
    have := Nat.div_add_mod ((A-7)*c-P) (6*P)
    have := Nat.mod_lt ((A-7)*c-P) (show 0 < 6*P by omega)
    omega
  have f : a*P = 6*P*q+P := by change (6*q+1)*P = _; ring
  have eq : (A-7)*c+7*c = A*c := by rw [← add_mul,Nat.sub_add_cancel (by omega)]
  have r1 : 6*c*r ≤ a*P := Nat.mul_div_le _ _
  have r2 : a*P < 6*c*r+6*c := by
    unfold r
    have := Nat.div_add_mod (a*P) (6*c)
    have := Nat.mod_lt (a*P) (show 0 < 6*c by omega)
    omega
  have g : B*c = 6*c*r+7*c := by unfold B; ring
  change B ≤ A ∧ A*c ≤ B*c+6*A+7*c ∧ a*P ≤ B*c ∧ B*c ≤ a*P+7*c
  exact ⟨Nat.le_of_mul_le_mul_right (by omega : B*c ≤ A*c) (by omega),by omega,by omega,by omega⟩

lemma prefixData (i : ℕ) : 0 < partialProd i ∧ partialProd i ≤ scale i ∧ Nat.Coprime 6 (partialProd i) := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨p,le,cp⟩ := ih
    obtain ⟨t,c⟩ := termData i (partialProd i)
    have bd : term i (partialProd i) ≤ scale i := by
      unfold term
      split
      · rename_i hi
        exact (rounding _ _ _ p le (by have := scaleLarge i; omega)
          (show 2 ≤ denom i by have := (bounds i (by omega)).1; omega)).1
      have := scaleLarge i
      omega
    rw [partialProd,show scale (i+1) = scale i*scale i by unfold scale; rw [pow_succ (2:ℕ),pow_mul,sq]]
    exact ⟨Nat.mul_pos p t,Nat.mul_le_mul le bd,cp.mul_right c⟩

lemma data (i : ℕ) (hi : 14 ≤ i) :
    input i ≤ scale i ∧ (scale i-input i)*i ≤ 13*scale i ∧
    ∃ r ≤ 21*i, (denom i).Coprime r ∧ input i*denom i ≡ r [MOD partialProd i] := by
  obtain ⟨p,le,cp⟩ := prefixData i
  obtain ⟨l,u⟩ := bounds i (by omega)
  have t := rounding (scale i) (partialProd i) (denom i) p le
    (by have := scaleLarge i; omega) (by omega)
  let a := coeff (scale i) (partialProd i) (denom i)
  change input i ≤ scale i ∧ _
  have e : input i = 6*(a*partialProd i/(6*denom i)+1)+1 := by unfold input term; rw [if_pos hi]
  dsimp only at t
  rw [← e] at t
  obtain ⟨bd,gain,lo,up⟩ := t
  have ca : Nat.Coprime 6 a := (Nat.coprime_mul_left_add_right _ _ _).mpr (by simp)
  have d : base i ∣ 6 := by unfold base; split <;> decide
  have cop : (denom i).Coprime (a*partialProd i) :=
    ((ca.mul_right cp).coprime_dvd_left d).pow_left _
  let r := input i*denom i-a*partialProd i
  have eq : r + a*partialProd i = input i*denom i := Nat.sub_add_cancel lo
  change input i*denom i ≤ a*partialProd i + 7*denom i at up
  refine ⟨bd,?_,r,by unfold r; omega,?_,?_⟩
  · have s := Nat.mul_le_mul_left (scale i-input i) l.le
    rw [Nat.sub_mul _ _ (denom i)] at s
    have z := scaleLarge i
    have f : denom i ≤ scale i := by
      have aux (n : ℕ) (hn : 4 ≤ n) : 3*n ≤ 2^n := by
        induction n,hn using Nat.le_induction with
        | base => decide
        | succ n hn ih => rw [pow_succ]; omega
      exact u.trans ((aux i (by omega)).trans (2^i).lt_two_pow_self.le)
    omega
  · apply Nat.eq_one_of_dvd_one
    let j := Nat.gcd (denom i) r
    have jd : j ∣ denom i := Nat.gcd_dvd_left _ _
    have jr : j ∣ r := Nat.gcd_dvd_right _ _
    have jv : j ∣ a*partialProd i := (Nat.dvd_add_right jr).mp
      (by rw [eq]; exact dvd_mul_of_dvd_right jd (input i))
    exact (Nat.dvd_gcd jd jv).trans (by rw [cop.gcd_eq_one])
  rw [← eq]
  simp

theorem positive (i : ℕ) : 0 < input i := (termData i _).1

theorem limit : Tendsto (fun i => ReducedSeries263.A i / input i) atTop (𝓝 1) := by
  have inv : Tendsto (fun i => (input i:ℝ) / ReducedSeries263.A i) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨N,hN⟩ := exists_nat_gt (13/ε)
    filter_upwards [eventually_ge_atTop 14,eventually_ge_atTop N] with i hi ni
    obtain ⟨le,t,_⟩ := data i hi
    have p : 0 < (scale i:ℝ) := by exact_mod_cast (show 0 < scale i by have := scaleLarge i; omega)
    have l : (input i:ℝ) ≤ scale i := by exact_mod_cast le
    have a : ((scale i:ℝ)-input i)*i ≤ 13*scale i := by
      exact_mod_cast (show ((scale i:ℝ)-input i)*i ≤ 13*scale i by
        rw [← Nat.cast_sub le]; exact_mod_cast t)
    have b := (div_lt_iff₀ ep).mp (hN.trans_le (show (N:ℝ) ≤ i by exact_mod_cast ni))
    have ip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
    change dist ((input i:ℝ)/scale i) 1 < ε
    rw [Real.dist_eq,abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ p]
      apply lt_of_mul_lt_mul_right _ ip.le
      linarith [mul_lt_mul_of_pos_right b p]
    · linarith [(div_le_one p).mpr l]
  simpa [Pi.inv_def,inv_div] using inv.inv₀ one_ne_zero

lemma tiny (k : ℕ) : ∀ᶠ i in atTop, (42*i)^k < 2^i := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show (1:ℝ) < 2 by norm_num)).const_mul ((42:ℝ)^k)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (2:ℝ)^i),one_mul,← mul_pow] at hi
  exact_mod_cast hi

/-- The original limit alone cannot force the polynomial obstruction,
even with variable coefficients and variable divisors. -/
theorem avoids (d k : ℕ) :
    ∀ᶠ i in atTop, ∀ M : ℕ, M ∣ ∏ j ∈ range i, input j → ∀ f q : ℕ → ℕ,
      input (i+1)+evalAt d q (input i) ≡ evalAt d f (input i) [MOD M] →
      M^k < (1+weight d q+weight d f)^k * 2^i := by
  filter_upwards [eventually_ge_atTop 14,tiny ((d+1)*k)] with i hi small M dv f q rel
  rw [← prefixEq] at dv
  obtain ⟨_,_,y,yl,_,e⟩ := data i hi
  obtain ⟨_,_,z,zl,cp,r⟩ := data (i+1) (by omega)
  have nx : M ∣ partialProd (i+1) := dvd_mul_of_dvd_left dv _
  have x := bounds i (by omega)
  have w := bounds (i+1) (by omega)
  have a := PolynomialGap263.bound (T := 42*i) d f q (e.of_dvd dv) (r.of_dvd nx)
    rel (adjacent i) cp (by omega) (by omega) (by omega) (by omega) (by omega)
  have b := Nat.pow_le_pow_left a k
  rw [mul_pow,← pow_mul] at b
  exact b.trans_lt (Nat.mul_lt_mul_of_pos_left small (by positivity))

#print axioms positive
#print axioms limit
#print axioms avoids
end Avoidance263
