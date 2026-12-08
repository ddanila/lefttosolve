import Mathlib

namespace ProthFactorScreen

theorem shifted_mul (m a b : ℕ) (even : 2 ∣ m) :
    (1 + m * a) * (1 + m * b) ≡ 1 + m * (a + b) [MOD 2 * m] := by
  obtain ⟨t, ht⟩ := even
  have h : (1 + m * a) * (1 + m * b) = (2 * m) * (t * a * b) + (1 + m * (a + b)) := by
    rw [ht]
    ring
  rw [h]
  simp [Nat.ModEq]

theorem prod_residue (m : ℕ) (even : 2 ∣ m) (l : List ℕ)
    (h : ∀ a ∈ l, a ≡ 1 [MOD 2 * m] ∨ a ≡ 1 + m [MOD 2 * m]) :
    l.prod ≡ 1 + m * (l.countP fun a => !(decide (a ≡ 1 [MOD 2 * m]))) [MOD 2 * m] := by
  induction l with
  | nil => simp [Nat.ModEq]
  | cons a l ih =>
    have tail := ih (fun b hb => h b (by simp [hb]))
    have head := h a (by simp)
    classical
    by_cases ha : a ≡ 1 [MOD 2 * m]
    · simpa [List.countP_cons, ha] using ha.mul tail
    · have ha' := head.resolve_left ha
      simpa [List.countP_cons, ha, Nat.add_comm] using
        (ha'.mul tail).trans (by simpa using shifted_mul m 1 _ even)

theorem minimum_even (m : ℕ) (positive : 0 < m) (even : 2 ∣ m) (l : List ℕ)
    (h : ∀ a ∈ l, a ≡ 1 [MOD 2 * m] ∨ a ≡ 1 + m [MOD 2 * m])
    (prod : l.prod ≡ 1 [MOD 2 * m]) :
    2 ∣ (l.countP fun a => !(decide (a ≡ 1 [MOD 2 * m]))) := by
  have hres := (prod_residue m even l h).symm.trans prod
  rw [Nat.ModEq.comm] at hres
  have hd := hres.dvd'
  simp only [Nat.add_sub_cancel_left] at hd
  exact Nat.dvd_of_mul_dvd_mul_right positive (by simpa [Nat.mul_comm] using hd)

theorem power_relation {p k : ℕ} (hN : p ∣ 3 * 2^k + 1) :
    (3 : ZMod p) * 2^k = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (3 * 2^k + 1) p).mpr hN
  push_cast at zero
  linear_combination zero

theorem base_three {p k d : ℕ} (hN : p ∣ 3 * 2^k + 1)
    (even : Even d) (base_two : (2 : ZMod p)^d = 1) :
    (3 : ZMod p)^d = 1 := by
  have relation := power_relation hN
  calc
    (3 : ZMod p)^d = 3^d * (2^d)^k := by simp [base_two]
    _ = (3 * 2^k)^d := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k d]
    _ = 1 := by rw [relation, even.neg_one_pow]

theorem order_divides {a k w m : ℕ} (odd : Odd m)
    (power : a ∣ 2^w * m) (test : a ∣ 3 * 2^k) : a ∣ 3 * 2^w := by
  have first : a ∣ Nat.gcd (3 * 2^k) (2^w * m) := Nat.dvd_gcd test power
  have second : Nat.gcd (3 * 2^k) (2^w * m) ∣
      Nat.gcd (3 * 2^k) (2^w) * Nat.gcd (3 * 2^k) m :=
    gcd_mul_dvd_mul_gcd _ _ _
  have third : Nat.gcd m (3 * 2^k) ∣ Nat.gcd m 3 * Nat.gcd m (2^k) :=
    gcd_mul_dvd_mul_gcd _ _ _
  have coprime : Nat.gcd m (2^k) = 1 := (odd.coprime_two_right.pow_right k).gcd_eq_one
  rw [coprime, mul_one] at third
  have right : Nat.gcd (3 * 2^k) m ∣ 3 := (by rw [Nat.gcd_comm]; exact third.trans (Nat.gcd_dvd_right _ _))
  exact first.trans (second.trans (by
    rw [mul_comm 3 (2^w)]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) right))

theorem common_order {p k v m : ℕ} (hp : p.Prime) (large : 3 < p) (hv : 0 < v)
    (factor : p - 1 = 2^v * m) (odd : Odd m) (hN : p ∣ 3 * 2^k + 1)
    (test : (2 : ZMod p)^(3 * 2^k) = 1) :
    let w := if 3 ≤ v then v - 1 else v
    (2 : ZMod p)^(3 * 2^w) = 1 ∧ (3 : ZMod p)^(3 * 2^w) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let w := if 3 ≤ v then v - 1 else v
  have pn : (2 : ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) d)
  have reduced : (2 : ZMod p)^(2^w * m) = 1 := by
    by_cases v3 : 3 ≤ v
    · have h8 : 8 ∣ p - 1 := by
        rw [factor]
        exact (pow_dvd_pow 2 v3).trans (dvd_mul_right _ _)
      have mod8 : p % 8 = 1 := by
        obtain ⟨a, ha⟩ := h8
        omega
      have square : IsSquare (2 : ZMod p) :=
        (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inl mod8)
      have hp2 : p / 2 = 2^w * m := by
        change p / 2 = 2^(if 3 ≤ v then v - 1 else v) * m
        rw [if_pos v3]
        obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
        rw [pow_succ', mul_assoc] at factor
        simpa [Nat.succ_sub_one] using (show p / 2 = 2^t * m by omega)
      exact hp2 ▸ (ZMod.euler_criterion p pn).1 square
    · change (2 : ZMod p)^(2^(if 3 ≤ v then v - 1 else v) * m) = 1
      rw [if_neg v3, ← factor]
      exact ZMod.pow_card_sub_one_eq_one pn
  have h2 := orderOf_dvd_iff_pow_eq_one.mpr reduced
  have ht := orderOf_dvd_iff_pow_eq_one.mpr test
  have power : (2 : ZMod p)^(3 * 2^w) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (order_divides odd h2 ht)
  have wpos : 0 < w := by dsimp [w]; split <;> omega
  have ed : Even (3 * 2^w) := (even_two.pow_of_ne_zero (Nat.ne_of_gt wpos)).mul_left 3
  exact ⟨power, base_three hN ed power⟩

theorem factor_one_mod_three {p k : ℕ} (hp : p.Prime) (large : 3 < p)
    (mod8 : p % 8 = 1) (hN : p ∣ 3 * 2^k + 1) : p % 3 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have three : (3 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  have relation := power_relation hN
  have mod4 : p % 4 = 1 := by omega
  have square_two : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inl mod8)
  have square_minus : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have quotient : (3 : ZMod p) = -1 / 2^k := (eq_div_iff (pow_ne_zero _ two)).2 relation
  have sym : legendreSym p 3 = 1 := by
    apply (legendreSym.eq_one_iff' p (a := 3) three).2
    change IsSquare (3 : ZMod p)
    rw [quotient]
    exact square_minus.div (square_two.pow _)
  have recip : legendreSym 3 (p : ℤ) = 1 :=
    (legendreSym.quadratic_reciprocity_one_mod_four mod4 (by decide : 3 ≠ 2)).trans sym
  have castmod : ((p % 3 : ℕ) : ℤ) = (p : ℤ) % 3 := by omega
  have sym_mod : legendreSym 3 ((p % 3 : ℕ) : ℤ) = 1 := by
    rw [castmod]
    exact (legendreSym.mod 3 (p : ℤ)).symm.trans recip
  have possible : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases possible with h | h | h
  · rw [h] at sym_mod
    exact False.elim ((by decide : legendreSym 3 0 ≠ 1) sym_mod)
  · exact h
  · rw [h] at sym_mod
    exact False.elim ((by decide : legendreSym 3 2 ≠ 1) sym_mod)

theorem semiprime_exponent {a b k v : ℕ} (ha : 0 < a) (hb : 0 < b) (hv : 2 ≤ v)
    (identity : (1 + 3 * 2^v * a) * (1 + 3 * 2^v * b) = 3 * 2^k + 1) :
    3*v + 2 ≤ k := by
  let q := 2^v
  have qpos : 0 < q := by dsimp [q]; positivity
  have qlarge : 4 ≤ q := (show 2^2 ≤ 2^v from Nat.pow_le_pow_right (by decide) hv)
  have product_pos : 1 ≤ a*b := Nat.mul_pos ha hb
  have expanded : 3*q * (a + b + 3*q*(a*b)) = 3*2^k := by
    change (1 + 3*q*a) * (1 + 3*q*b) = _ at identity
    nlinarith only [identity]
  have k_ge : v ≤ k := by
    by_contra! h
    have le : 2^k ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
    have big : 3*q ≤ 3*q*(a*b) := Nat.le_mul_of_pos_right _ product_pos
    have mult : 3*q * (3*q) ≤ 3*q * (a + b + 3*q*(a*b)) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith only [expanded, mult, qlarge, le]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le k_ge
  have positive : 0 < 3*q := by positivity
  rw [pow_add] at expanded
  have rhs_eq : 3 * (2^v * 2^t) = 3*q * 2^t := by unfold q; ring
  rw [rhs_eq] at expanded
  have sum_eq : a + b + 3*q*(a*b) = 2^t := Nat.eq_of_mul_eq_mul_left positive expanded
  have t_ge : v ≤ t := by
    by_contra! h
    have le : 2^t ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
    have big : 3*q ≤ 3*q*(a*b) := Nat.le_mul_of_pos_right _ product_pos
    omega
  have qdvd : q ∣ a+b := by
    have d : q ∣ 2^t := pow_dvd_pow 2 t_ge
    rw [← sum_eq] at d
    have extra : q ∣ 3*q*(a*b) := ⟨3*(a*b), by ring⟩
    exact (Nat.dvd_add_iff_left extra).mpr d
  have sum_lower : q ≤ a+b := Nat.le_of_dvd (by omega) qdvd
  have product_lower : q ≤ a*b+1 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    nlinarith only [sum_lower, Nat.zero_le (x*y)]
  have strict : 2^(2*v+1) < 2^t := by
    rw [show 2*v+1 = v+v+1 by omega, pow_succ, pow_add]
    change q*q*2 < 2^t
    have mul_bound := Nat.mul_le_mul_left (3*q) product_lower
    nlinarith only [qpos, qlarge, sum_lower, sum_eq, mul_bound,
      Nat.mul_le_mul_left q (show 3 ≤ q by omega)]
  have exponents := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
  omega

/-- A semiprime at common valuation v also satisfies 2k ≥ 7v + 3. -/
theorem semiprime_exponent_stronger {a b k v : ℕ} (ha : 0 < a) (aodd : Odd a)
    (hab : a ≤ b) (hv : 3 ≤ v)
    (identity : (1 + 3 * 2^v * a) * (1 + 3 * 2^v * b) = 3 * 2^k + 1) :
    7*v + 3 ≤ 2*k := by
  by_contra! hsmall
  have hb : 0 < b := by omega
  have bound := semiprime_exponent ha hb (by omega) identity
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3*v ≤ k by omega)
  let q := 2^v
  let s := 2^j
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have sle : s*s ≤ 4*q := by
    have le : 2^(2*j) ≤ 2^(v+2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 2*j = j+j by omega, pow_add, pow_add 2 v 2] at le
    change s*s ≤ q*2^2 at le
    simpa [Nat.mul_comm] using le
  have slt : s < q := Nat.pow_lt_pow_right (by decide) (by omega)
  have qfactor : 2^(3*v+j) = q*q*q*s := by
    rw [show 3*v+j = v+v+v+j by omega, pow_add, pow_add, pow_add]
  rw [qfactor] at identity
  have expanded : 3*q * (a+b + 3*q*(a*b)) = 3*(q*q*q*s) := by
    change (1+3*q*a)*(1+3*q*b) = _ at identity
    nlinarith only [identity]
  have sum_eq : a+b + 3*q*(a*b) = q*q*s := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*q by positivity)
    linear_combination expanded
  have dq : q ∣ a+b := by
    have extra : q ∣ 3*q*(a*b) := ⟨3*(a*b), by ring⟩
    apply (Nat.dvd_add_iff_left extra).mpr
    exact ⟨q*s, by rw [sum_eq]; ring⟩
  obtain ⟨t, ht⟩ := dq
  have htpos : 0 < t := by
    by_contra! hz
    simp [show t = 0 by omega] at ht
    omega
  have eq : t + 3*(a*b) = q*s := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [ht] at sum_eq
    linear_combination sum_eq
  have rewrite_eq : t + q*(3*a*t) = 3*a*a + q*s := by
    have prod_eq := congrArg (fun x => 3*a*x) ht
    nlinarith only [eq, prod_eq]
  have qmod : q % 4 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact pow_dvd_pow 2 (show 2 ≤ v by omega)
  have amod : (3*a*a) % 4 = 3 := by
    obtain ⟨m, hm⟩ := aodd
    rw [hm, show 3*(2*m+1)*(2*m+1) = 3 + 4*(3*m*(m+1)) by ring]
    simp
  have tmod : t % 4 = 3 := by
    have mods := congrArg (fun x : ℕ => x % 4) rewrite_eq
    simpa [Nat.add_mod, Nat.mul_mod, qmod, amod] using mods
  have t_ge : 3 ≤ t := by omega
  have qleb : 3*q ≤ 2*b := by
    have := Nat.mul_le_mul_left q t_ge
    omega
  have ale : 9*a ≤ 2*s := by
    have mult : a*(3*q) ≤ a*(2*b) := Nat.mul_le_mul_left a qleb
    have enough : (9*a)*q ≤ (2*s)*q := by nlinarith only [mult, eq, htpos]
    exact Nat.le_of_mul_le_mul_right enough hq
  have tle : t ≤ s := by
    have h₁ := Nat.le_mul_of_pos_right a hb
    have h₂ := Nat.le_mul_of_pos_left b ha
    have enough : t*q ≤ s*q := by nlinarith only [ht, eq, h₁, h₂, htpos, Nat.zero_le (a*b)]
    exact Nat.le_of_mul_le_mul_right enough hq
  have a2lt : 3*a*a < q := by
    have le := Nat.mul_le_mul ale ale
    nlinarith only [le, sle, hq]
  have tlt : t < q := lt_of_le_of_lt tle slt
  have exact_t : t = 3*a*a := by
    have mods := congrArg (fun x : ℕ => x % q) rewrite_eq
    simpa [Nat.add_mod, Nat.mod_eq_of_lt tlt, Nat.mod_eq_of_lt a2lt] using mods
  rw [← exact_t] at rewrite_eq
  have cancel : 3*a*t = s := by
    have mul_eq : q*(3*a*t) = q*s := Nat.add_left_cancel rewrite_eq
    exact Nat.eq_of_mul_eq_mul_left hq mul_eq
  have three : 3 ∣ 2^j := ⟨a*t, by change s = 3*(a*t); rw [← cancel]; ring⟩
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow three)

/-- The multiplier search can use one residue class modulo eight for each h. -/
theorem semiprime_multiplier_mod_eight {a t h q s : ℕ} (aodd : Odd a)
    (qdiv : 8 ∣ q) (equality : t + h*q = 3*a*a) (product : 3*a*t = s+h) :
    a % 8 = (s+h) % 8 := by
  have multiplied := congrArg (fun x : ℕ => 3*a*x) equality
  have formula : 9*a^3 = s+h + 3*a*h*q := by nlinarith only [multiplied, product]
  have zero : q % 8 = 0 := Nat.mod_eq_zero_of_dvd qdiv
  have mods := congrArg (fun x : ℕ => x % 8) formula
  have reduced : (9*(a%8)^3) % 8 = (s+h) % 8 := by
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, zero] using mods
  obtain ⟨j, hj⟩ := aodd
  have range := Nat.mod_lt a (by decide : 0 < 8)
  have parity : (a % 8) % 2 = 1 := by omega
  interval_cases a % 8 <;> norm_num at parity <;> exact reduced

/-- Three factors congruent to 1 modulo 3·2^v force k ≥ 4v+4. -/
theorem three_factor_exponent {a b c k v : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hv : 5 ≤ v)
    (identity : (1 + 3*2^v*a)*(1 + 3*2^v*b)*(1 + 3*2^v*c) = 3*2^k + 1) :
    4*v+4 ≤ k := by
  let q := 2^v
  have hql : 32 ≤ q := (show 2^5 ≤ 2^v from Nat.pow_le_pow_right (by decide) hv)
  have hq : 0 < q := by omega
  have hab : 0 < a*b := Nat.mul_pos ha hb
  have hp : 0 < a*b*c := Nat.mul_pos hab hc
  change (1+3*q*a)*(1+3*q*b)*(1+3*q*c) = _ at identity
  let cross := a*b+a*c+b*c
  have expanded : 3*q * (a+b+c + 3*q*cross + 9*q*q*(a*b*c)) = 3*2^k := by
    dsimp [cross]
    nlinarith only [identity]
  have kweak : 2*v ≤ k := by
    by_contra! lower
    have le : 2^k ≤ q*q := by
      change 2^k ≤ 2^v * 2^v
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have big := Nat.le_mul_of_pos_right (9*q*q) hp
    have strict : q < a+b+c + 3*q*cross + 9*q*q*(a*b*c) := by
      nlinarith only [big, hql, Nat.zero_le (a+b+c), Nat.zero_le (3*q*cross)]
    have mult := Nat.mul_lt_mul_of_pos_left strict (show 0 < 3*q by positivity)
    nlinarith only [expanded, mult, le]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ k by omega)
  have reduced : a+b+c + 3*q*cross + 9*q*q*(a*b*c) = 2^j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*q by positivity)
    rw [pow_add] at expanded
    change 3*q * _ = 3*(q*2^j) at expanded
    linear_combination expanded
  have dj : q ∣ 2^j := pow_dvd_pow 2 (by omega)
  have dq : q ∣ a+b+c := by
    have extra : q ∣ 3*q*cross + 9*q*q*(a*b*c) := ⟨3*cross + 9*q*(a*b*c), by ring⟩
    apply (Nat.dvd_add_iff_left extra).mpr
    rwa [← add_assoc, reduced]
  have sum_lower := Nat.le_of_dvd (show 0 < a+b+c by omega) dq
  have pair_bound {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : x+y ≤ x*y+1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    nlinarith only [Nat.zero_le (u*w)]
  have product_lower : q ≤ a*b*c+2 := by
    have first := pair_bound ha hb
    have second := pair_bound hab hc
    omega
  have strict : 8*q < 9*(a*b*c) := by omega
  have mult := Nat.mul_lt_mul_of_pos_left strict (show 0 < q*q by positivity)
  have large : 2^(3*v+3) < 2^j := by
    rw [show 3*v+3 = v+v+v+3 by omega, pow_add, pow_add, pow_add]
    change q*q*q*8 < _
    nlinarith only [mult, reduced, Nat.zero_le (a+b+c), Nat.zero_le (3*q*cross)]
  have indices := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp large
  omega

/-- A second congruence sharpens the bound for exactly three factors. -/
theorem three_factor_exponent_stronger {a b c k v : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hv : 5 ≤ v)
    (identity : (1 + 3*2^v*a)*(1 + 3*2^v*b)*(1 + 3*2^v*c) = 3*2^k + 1) :
    9*v+1 ≤ 2*k := by
  by_contra! hsmall
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have bound := three_factor_exponent ha hb hc hv identity
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 4*v ≤ k by omega)
  let q := 2^v
  let s := 2^j
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have qfactor : 2^(4*v+j) = q*q*q*q*s := by
    rw [show 4*v+j = v+v+v+v+j by omega, pow_add, pow_add, pow_add, pow_add]
  rw [qfactor] at identity
  change (1+3*q*a)*(1+3*q*b)*(1+3*q*c) = _ at identity
  let cross := a*b+a*c+b*c
  have expanded : 3*q * (a+b+c + 3*q*cross + 9*q*q*(a*b*c)) = 3*(q*q*q*q*s) := by
    dsimp [cross]
    nlinarith only [identity]
  have reduced : a+b+c + 3*q*cross + 9*q*q*(a*b*c) = q*q*q*s := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*q by positivity)
    linear_combination expanded
  have dq : q ∣ a+b+c := by
    have extra : q ∣ 3*q*cross + 9*q*q*(a*b*c) := ⟨3*cross + 9*q*(a*b*c), by ring⟩
    apply (Nat.dvd_add_iff_left extra).mpr
    exact ⟨q*q*s, by rw [← add_assoc, reduced]; ring⟩
  obtain ⟨t, ht⟩ := dq
  have htpos : 0 < t := by
    by_contra! hz
    simp [show t = 0 by omega] at ht
    omega
  have eq : t + 3*cross + 9*q*(a*b*c) = q*q*s := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [ht] at reduced
    linear_combination reduced
  have qlec : q ≤ 3*c := by
    have := Nat.le_mul_of_pos_right q htpos
    omega
  have bsmall : 3*b < s := by
    have ble : b ≤ a*b := Nat.le_mul_of_pos_left b ha
    have mult : b*q ≤ (a*b)*(3*c) :=
      (Nat.mul_le_mul_right q ble).trans (Nat.mul_le_mul_left (a*b) qlec)
    have enough : (3*b)*q*q < s*q*q := by
      have := Nat.mul_le_mul_left (3*q) mult
      nlinarith only [this, eq, htpos, Nat.zero_le (3*cross)]
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right enough)
  have tle : t ≤ s := by
    have ha' := Nat.le_mul_of_pos_right a (Nat.mul_pos hb hc)
    have hb' := Nat.le_mul_of_pos_left b (Nat.mul_pos ha hc)
    have hc' := Nat.le_mul_of_pos_left c (Nat.mul_pos ha hb)
    have small : q*t ≤ 3*(a*b*c) := by nlinarith only [ht, ha', hb', hc']
    have enough : (q*t)*q ≤ (q*s)*q := by
      have := Nat.mul_le_mul_right q small
      nlinarith only [this, eq, htpos, Nat.zero_le (3*cross), Nat.zero_le (q*(a*b*c))]
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right enough hq) hq
  have ssle : s*s ≤ q := by
    have le : 2^(j+j) ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at le
    exact le
  have tlt : t < q := lt_of_le_of_lt tle (Nat.pow_lt_pow_right (by decide) (by omega))
  let r := 3*(a*a+a*b+b*b)
  have rlt : r < q := by
    have aa := Nat.mul_le_mul hab hab
    have ab := Nat.mul_le_mul_right b hab
    have square := Nat.mul_lt_mul_of_pos_right bsmall (show 0 < 3*b by positivity)
    have square' := Nat.mul_lt_mul_of_pos_left bsmall hs
    dsimp [r]
    nlinarith only [aa, ab, square, square', ssle]
  have rewrite_eq : t + 3*(a+b)*(q*t) + 9*q*(a*b*c) = r + q*q*s := by
    have prod_eq := congrArg (fun x => 3*(a+b)*x) ht
    dsimp [cross] at eq
    dsimp [r]
    nlinarith only [eq, prod_eq]
  have exact_t : t = r := by
    have mods := congrArg (fun x : ℕ => x % q) rewrite_eq
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt tlt, Nat.mod_eq_of_lt rlt] using mods
  have three : 3 ∣ q*q*s := ⟨a*a+a*b+b*b + cross + 3*q*(a*b*c), by
    rw [← eq, exact_t]
    dsimp [r]
    ring⟩
  change 3 ∣ 2^v * 2^v * 2^j at three
  rw [← pow_add, ← pow_add] at three
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow three)

/-- The factor-size bound alone suffices when there are at least four factors. -/
theorem four_factor_exponent {k v : ℕ} (size : (1 + 3*2^v)^4 ≤ 3*2^k + 1) :
    4*v+5 ≤ k := by
  by_contra! h
  have pow_bound : 2^k ≤ 2^(4*v+4) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 4*v+4 = v+v+v+v+4 by omega, pow_add, pow_add, pow_add, pow_add] at pow_bound
  have positive : 0 < (2 : ℕ)^v := by positivity
  have fourth_positive : 0 < ((2 : ℕ)^v)^4 := by positivity
  nlinarith only [size, pow_bound, positive, fourth_positive, Nat.zero_le (((2 : ℕ)^v)^2),
    Nat.zero_le (((2 : ℕ)^v)^3)]

private theorem factor_list_residue (q : ℕ) (l : List ℕ) :
    (l.map (fun a => 1 + 3*q*a)).prod ≡ 1 + 3*q*l.sum [MOD 3*q*q] := by
  induction l with
  | nil => simp [Nat.ModEq]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine (Nat.ModEq.refl (1 + 3*q*a)).mul ih |>.trans ?_
    have expand : (1 + 3*q*a)*(1 + 3*q*l.sum) =
        (3*q*q)*(3*a*l.sum) + (1 + 3*q*(a+l.sum)) := by ring
    rw [expand]
    simp [Nat.ModEq]

private theorem factor_list_size (m : ℕ) (l : List ℕ) (hne : l ≠ []) :
    1 + m^l.length*l.prod ≤ (l.map (fun a => 1 + m*a)).prod := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b tail =>
      have lower := ih (by simp)
      simp only [List.map_cons, List.prod_cons, List.length_cons] at lower ⊢
      rw [pow_succ]
      have mult := Nat.mul_le_mul_left (1+m*a) lower
      nlinarith only [mult, Nat.zero_le (m*a),
        Nat.zero_le (m^(tail.length+1)*(b*tail.prod))]

private theorem factor_list_sum (l : List ℕ) (positive : ∀ a ∈ l, 0 < a) :
    0 < l.prod ∧ l.sum + 1 ≤ l.prod + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨prodpos, sumle⟩ := ih (fun b hb => positive b (by simp [hb]))
    have ha := positive a (by simp)
    simp only [List.prod_cons, List.sum_cons, List.length_cons]
    refine ⟨Nat.mul_pos ha prodpos, ?_⟩
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt prodpos)
    rw [hi, hj]
    rw [hj] at sumle
    nlinarith only [sumle, Nat.zero_le (i*j)]

/-- The factor congruence bounds the product of multipliers in terms of their count. -/
theorem factor_count_bound {l : List ℕ} {k v : ℕ} (hne : l ≠ []) (hk : 2*v ≤ k)
    (positive : ∀ a ∈ l, 0 < a)
    (identity : (l.map (fun a => 1 + 3*2^v*a)).prod = 3*2^k + 1) :
    (3*2^v)^l.length * (2^v + 1 - l.length) ≤ 3*2^k := by
  let q := 2^v
  have hq : 0 < 3*q := by dsimp [q]; positivity
  have kmod : 3*2^k + 1 ≡ 1 [MOD 3*q*q] := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have expand : 3*2^(2*v+j) + 1 = (3*q*q)*2^j + 1 := by
      rw [show 2*v+j = v+v+j by omega, pow_add, pow_add]
      dsimp [q]
      ring
    rw [expand]
    simp [Nat.ModEq]
  have congr := (factor_list_residue q l).symm.trans (identity ▸ kmod)
  have dvd := congr.symm.dvd'
  simp only [Nat.add_sub_cancel_left] at dvd
  have sumdvd : q ∣ l.sum := Nat.dvd_of_mul_dvd_mul_left hq (by simpa [Nat.mul_assoc] using dvd)
  have sumpos : 0 < l.sum := by
    cases l with
    | nil => contradiction
    | cons a tail =>
      have := positive a (by simp)
      simp only [List.sum_cons]
      omega
  have sum_lower := Nat.le_of_dvd sumpos sumdvd
  have sum_upper := (factor_list_sum l positive).2
  have prod_lower : q + 1 - l.length ≤ l.prod := by omega
  have size := factor_list_size (3*q) l hne
  change _ ≤ (l.map (fun a => 1 + 3*2^v*a)).prod at size
  rw [identity] at size
  have := Nat.mul_le_mul_left ((3*q)^l.length) prod_lower
  change (3*q)^l.length * (q+1-l.length) ≤ 3*2^k
  omega

/-- The sum constraint strengthens the size bound for exactly four factors. -/
theorem four_factor_exponent_stronger {l : List ℕ} {k v : ℕ} (count : l.length = 4)
    (hk : 2*v ≤ k) (hv : 5 ≤ v) (positive : ∀ a ∈ l, 0 < a)
    (identity : (l.map (fun a => 1 + 3*2^v*a)).prod = 3*2^k + 1) :
    5*v+5 ≤ k := by
  have hne : l ≠ [] := by rintro rfl; simp at count
  have bound := factor_count_bound hne hk positive identity
  rw [count] at bound
  let q := 2^v
  change (3*q)^4 * (q+1-4) ≤ 3*2^k at bound
  have qlarge : 32 ≤ q := (show 2^5 ≤ 2^v from Nat.pow_le_pow_right (by decide) hv)
  have strict : 16*q < 27*(q+1-4) := by omega
  have mult := Nat.mul_lt_mul_of_pos_left strict (show 0 < 3*q^4 by positivity)
  have large : 2^(5*v+4) < 2^k := by
    rw [show 5*v+4 = v+v+v+v+v+4 by omega, pow_add, pow_add, pow_add, pow_add, pow_add]
    change q*q*q*q*q*16 < _
    nlinarith only [bound, mult]
  have indices := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp large
  omega

private def pairSum : List ℕ → ℕ
  | [] => 0
  | a :: tail => a * tail.sum + pairSum tail

private theorem pairSum_le_square (l : List ℕ) : pairSum l ≤ l.sum^2 := by
  induction l with
  | nil => simp [pairSum]
  | cons a l ih =>
    simp only [pairSum, List.sum_cons]
    nlinarith only [ih, Nat.zero_le (a*l.sum), Nat.zero_le (a*a)]

private theorem factor_list_expansion (m : ℕ) (l : List ℕ) :
    ∃ r : ℕ, (l.map (fun a => 1+m*a)).prod = 1 + m*l.sum + m^2*pairSum l + m^3*r := by
  induction l with
  | nil => exact ⟨0, by simp [pairSum]⟩
  | cons a l ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r+a*pairSum l+m*a*r, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pairSum, hr]
    ring

private theorem factor_list_sum_le (l : List ℕ) (upper : ∀ a ∈ l, a ≤ d) :
    l.sum ≤ l.length*d := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := upper a (by simp)
    have tail := ih (fun b hb => upper b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons]
    nlinarith only [head, tail]

private theorem factor_list_sum_le_length_prod (l : List ℕ) (positive : ∀ a ∈ l, 0 < a) :
    l.sum ≤ l.length*l.prod := by
  cases l with
  | nil => simp
  | cons a l =>
    obtain ⟨prodpos, sumle⟩ := factor_list_sum (a::l) positive
    have product : (a::l).prod + (a::l).length ≤ (a::l).length*(a::l).prod+1 := by
      simp only [List.length_cons]
      have h := Nat.le_mul_of_pos_right l.length prodpos
      nlinarith only [h]
    omega

private theorem second_congruence_coefficient (n : ℕ) (hn : 3 ≤ n) :
    2*(n+1)*n ≤ 3^n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3+j.succ = (3+j)+1 by omega, pow_succ]
    have prior := ih (by omega)
    nlinarith only [prior, Nat.zero_le j, Nat.zero_le (j*j)]

/-- The second congruence applies to any list of at least four factors.
The head is a largest multiplier, and the size bound supplies the hypothesis on k. -/
theorem factor_count_second_congruence {l : List ℕ} {d k v : ℕ}
    (hn : 3 ≤ l.length) (hv : 1 ≤ v) (hk : (l.length+2)*v ≤ k) (hd : 0 < d)
    (positive : ∀ a ∈ l, 0 < a) (maximum : ∀ a ∈ l, a ≤ d)
    (identity : ((d::l).map (fun a => 1+3*2^v*a)).prod = 3*2^k+1) :
    (2*l.length+5)*v+1 ≤ 2*k := by
  by_contra! hsmall
  let n := l.length
  let q := 2^v
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let s := 2^j
  have hs : 0 < s := by dsimp [s]; positivity
  have qfactor : 2^((n+2)*v+j) = q^n*q*q*s := by
    rw [show (n+2)*v+j = v*n+v+v+j by ring, pow_add, pow_add, pow_add, pow_mul]
  change ((d::l).map (fun a => 1+3*q*a)).prod = 3*2^((n+2)*v+j)+1 at identity
  rw [qfactor] at identity
  have hne : l ≠ [] := by rintro rfl; simp at hn
  have residue := (factor_list_residue q (d::l)).symm
  rw [identity] at residue
  have one : 3*(q^n*q*q*s)+1 ≡ 1 [MOD 3*q*q] := by
    rw [show 3*(q^n*q*q*s)+1 = (3*q*q)*(q^n*s)+1 by ring]
    simp [Nat.ModEq]
  have dvd := (one.symm.trans residue.symm).dvd'
  simp only [Nat.add_sub_cancel_left] at dvd
  have sumdvd : q ∣ d+l.sum :=
    Nat.dvd_of_mul_dvd_mul_left (show 0 < 3*q by positivity) (by simpa [Nat.mul_assoc] using dvd)
  obtain ⟨t, ht⟩ := sumdvd
  have htpos : 0 < t := by
    by_contra! hz
    simp [show t = 0 by omega] at ht
    omega
  have qled : q ≤ (n+1)*d := by
    have sumle := factor_list_sum_le l maximum
    have := Nat.le_mul_of_pos_right q htpos
    dsimp [n]
    nlinarith only [ht, sumle, this]
  have size := factor_list_size (3*q) (d::l) (by simp)
  rw [identity] at size
  simp only [List.length_cons, List.prod_cons, pow_succ, mul_pow] at size
  change 1 + (3^n*q^n*(3*q))*(d*l.prod) ≤ 3*(q^n*q*q*s)+1 at size
  have qs : 0 < 3*q^n*q := by positivity
  have product_bound : 3^n*(d*l.prod) ≤ q*s := by
    apply Nat.le_of_mul_le_mul_left _ qs
    nlinarith only [size]
  have prefix_bound : 3^n*l.prod ≤ (n+1)*s := by
    have mult : l.prod*q ≤ l.prod*((n+1)*d) := Nat.mul_le_mul_left l.prod qled
    have left := Nat.mul_le_mul_left (3^n) mult
    have right := Nat.mul_le_mul_left (n+1) product_bound
    have enough : (3^n*l.prod)*q ≤ ((n+1)*s)*q := by nlinarith only [left, right]
    exact Nat.le_of_mul_le_mul_right enough hq
  have coef := second_congruence_coefficient n hn
  have twice_sum : 2*l.sum ≤ s := by
    have sumle := factor_list_sum_le_length_prod l positive
    have left := Nat.mul_le_mul_left (2*(n+1)) sumle
    have middle := Nat.mul_le_mul_right l.prod coef
    have enough : (2*l.sum)*(n+1) ≤ s*(n+1) := by
      change 2*(n+1)*l.sum ≤ 2*(n+1)*(n*l.prod) at left
      nlinarith only [left, middle, prefix_bound]
    exact Nat.le_of_mul_le_mul_right enough (by omega)
  have tle : t ≤ s := by
    have allpos : ∀ a ∈ d::l, 0 < a := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hd
      · exact positive a ha
    have sumle := factor_list_sum_le_length_prod (d::l) allpos
    change d+l.sum ≤ (n+1)*(d*l.prod) at sumle
    have nle : n+1 ≤ 3^n := by
      have hn' : 3 ≤ n := hn
      nlinarith only [coef, hn']
    have mult := Nat.mul_le_mul_right (d*l.prod) nle
    have enough : q*t ≤ q*s := by omega
    exact Nat.le_of_mul_le_mul_left enough hq
  have jbound : j+j ≤ v := by
    change (2*n+5)*v+1 > 2*((n+2)*v+j) at hsmall
    nlinarith only [hsmall]
  have ssle : s*s ≤ q := by
    have le : 2^(j+j) ≤ 2^v := Nat.pow_le_pow_right (by decide) jbound
    rw [pow_add] at le
    exact le
  have tlt : t < q := lt_of_le_of_lt tle (Nat.pow_lt_pow_right (by decide) (by omega))
  let r := 3*(l.sum^2-pairSum l)
  have rlt : r < q := by
    have lower := Nat.sub_le (l.sum^2) (pairSum l)
    have sq := Nat.mul_le_mul twice_sum twice_sum
    dsimp [r]
    nlinarith only [lower, sq, ssle, hq]
  obtain ⟨rest, er⟩ := factor_list_expansion (3*q) (d::l)
  rw [identity] at er
  have eq : t+3*(d*l.sum+pairSum l)+9*q*rest = q^n*s := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3*q*q by positivity)
    simp only [List.sum_cons, pairSum] at er
    rw [ht] at er
    linear_combination -er
  have rewrite_eq : t + 3*l.sum*(q*t) + 9*q*rest = r + q^n*s := by
    have sum_eq : l.sum^2 = (l.sum^2-pairSum l) + pairSum l :=
      (Nat.sub_add_cancel (pairSum_le_square l)).symm
    have prod_eq := congrArg (fun x => 3*l.sum*x) ht
    dsimp [r]
    nlinarith only [eq, sum_eq, prod_eq]
  have exact_t : t = r := by
    have mods := congrArg (fun x : ℕ => x % q) rewrite_eq
    have vanish : q^n % q = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      simpa using (pow_dvd_pow q (show 1 ≤ n by dsimp [n]; omega))
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt tlt, Nat.mod_eq_of_lt rlt, vanish] using mods
  have three : 3 ∣ q^n*s := ⟨(l.sum^2-pairSum l) + (d*l.sum+pairSum l) + 3*q*rest, by
    rw [← eq, exact_t]
    dsimp [r]
    ring⟩
  change 3 ∣ (2^v)^n * 2^j at three
  rw [← pow_mul, ← pow_add] at three
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow three)

/-- For factor counts at most half the common power of two, the first
congruence already supplies the size hypothesis for the second congruence. -/
theorem factor_count_second_congruence_of_small_count {l : List ℕ} {d k v : ℕ}
    (hn : 3 ≤ l.length) (hv : 1 ≤ v) (hk : 2*v ≤ k) (hd : 0 < d)
    (count : 2*(l.length+1) ≤ 2^v) (positive : ∀ a ∈ l, 0 < a) (maximum : ∀ a ∈ l, a ≤ d)
    (identity : ((d::l).map (fun a => 1+3*2^v*a)).prod = 3*2^k+1) :
    (2*l.length+5)*v+1 ≤ 2*k := by
  apply factor_count_second_congruence hn hv _ hd positive maximum identity
  have allpos : ∀ a ∈ d::l, 0 < a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hd
    · exact positive a ha
  have bound := factor_count_bound (l := d::l) (by simp) hk allpos identity
  let n := l.length
  let q := 2^v
  change (3*q)^(n+1)*(q+1-(n+1)) ≤ 3*2^k at bound
  change 2*(n+1) ≤ q at count
  have large : q ≤ 2*(q+1-(n+1)) := by omega
  have coef : 2 ≤ 3^n :=
    (show 2 ≤ 3^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega))
  have lower : q ≤ 3^n*(q+1-(n+1)) :=
    large.trans (Nat.mul_le_mul_right _ coef)
  have lower' := Nat.mul_le_mul_left (3*q^n*q) lower
  rw [pow_succ, mul_pow] at bound
  have power : q^n*q*q ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    nlinarith only [bound, lower']
  have exp_eq : 2^((n+2)*v) = q^n*q*q := by
    rw [show (n+2)*v = v*n+v+v by ring, pow_add, pow_add, pow_mul]
  rw [← exp_eq] at power
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power

/-- The second congruence bounds the exponent for exactly four factors. -/
theorem four_factor_second_congruence {a b c d k v : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hv : 5 ≤ v)
    (identity : (1+3*2^v*a)*(1+3*2^v*b)*(1+3*2^v*c)*(1+3*2^v*d) = 3*2^k+1) :
    11*v+1 ≤ 2*k := by
  let q := 2^v
  have hq : 0 < q := by dsimp [q]; positivity
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have size : (1+3*q)^4 ≤ 3*2^k+1 := by
    change (1+3*q*a)*(1+3*q*b)*(1+3*q*c)*(1+3*q*d) = _ at identity
    rw [← identity]
    have lower (x : ℕ) (hx : 0 < x) : 1+3*q ≤ 1+3*q*x := by
      have := Nat.le_mul_of_pos_right (3*q) hx
      omega
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (lower a ha) (lower b hb))
      (lower c hc)) (lower d hd)
  have first := four_factor_exponent size
  have grouped : ([d,a,b,c].map (fun x => 1+3*2^v*x)).prod = 3*2^k+1 := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using identity
  exact factor_count_second_congruence_of_small_count (l := [a,b,c]) (by simp) (by omega)
    (by omega) hd
    (by exact (show 8 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
    grouped

private theorem exponent_of_size {lower k bound : ℕ} (size : lower ≤ 3*2^k+1)
    (strict : 3*2^bound+1 < lower) : bound+1 ≤ k := by
  by_contra! h
  have power : 2^k ≤ 2^bound := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- After one factor, the verified finite screen makes every other factor exceed the cutoff. -/
theorem screened_factor_count {k r : ℕ} (hr : 2 ≤ r)
    (size : 206158430209 * 13835058042397261826^r ≤ 3*2^k+1) :
    164 + 63*(r-2) ≤ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  have scale : 2^(63*j) ≤ (13835058042397261826 : ℕ)^j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have scale_pos : 0 < (2 : ℕ)^(63*j) := by positivity
  have small : 3*2^(163+63*j)+1 < 206158430209 * 13835058042397261826^(2+j) := by
    rw [pow_add 2, pow_add 13835058042397261826]
    calc
      _ ≤ (3*2^163+1)*2^(63*j) := by nlinarith only [scale_pos]
      _ < (206158430209 * 13835058042397261826^2)*2^(63*j) :=
        Nat.mul_lt_mul_of_pos_right (by decide) scale_pos
      _ ≤ _ := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ scale
  have bound := exponent_of_size size small
  omega

set_option exponentiation.threshold 300 in
theorem screened_small_factor_counts {k : ℕ} :
    (206158430209 * 13835058042397261826^2 ≤ 3*2^k+1 → 164 ≤ k) ∧
    (206158430209 * 13835058042397261826^3 ≤ 3*2^k+1 → 227 ≤ k) ∧
    (206158430209 * 13835058042397261826^4 ≤ 3*2^k+1 → 291 ≤ k) := by
  exact ⟨fun h => exponent_of_size h (by decide), fun h => exponent_of_size h (by decide),
    fun h => exponent_of_size h (by decide)⟩

theorem power_index_class {p k v : ℕ} (hp : p.Prime) (large : 3 < p) (le : v ≤ k)
    (first : p ∣ 3 * 2^v + 1) (next : p ∣ 3 * 2^k + 1) :
    orderOf (2 : ZMod p) ∣ k-v := by
  let : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have three : (3 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  have e : (2 : ZMod p)^k = 2^v :=
    mul_left_cancel₀ three ((power_relation next).trans (power_relation first).symm)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply mul_left_cancel₀ (pow_ne_zero v two)
  rw [← pow_add, Nat.add_sub_of_le le, e, mul_one]

theorem transfer_factor {p q k v : ℕ} (hp : p.Prime) (large : 3 < p) (le : v ≤ k)
    (first : p ∣ 3 * 2^v + 1) (next : p ∣ 3 * 2^k + 1)
    (hq : q ∣ 3 * 2^k + 1) (power : (2 : ZMod q)^(orderOf (2 : ZMod p)) = 1) :
    q ∣ 3 * 2^v + 1 := by
  obtain ⟨j, hj⟩ := power_index_class hp large le first next
  have new_pow : (2 : ZMod q)^(k-v) = 1 := by rw [hj, pow_mul, power, one_pow]
  have same : (2 : ZMod q)^k = 2^v := by
    calc
      (2 : ZMod q)^k = 2^(v + (k-v)) := by rw [Nat.add_sub_of_le le]
      _ = 2^v := by rw [pow_add, new_pow, mul_one]
  have h := power_relation hq
  rw [same] at h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination h

private theorem one_sub_pow_of_sq_zero {R : Type*} [CommRing R] (x : R) (square : x^2 = 0)
    (n : ℕ) : (1-x)^n = 1-(n : R)*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R)*square

private theorem prime_power_order_bound {p e b E : ℕ} (hp : p.Prime) (he : 0 < e)
    (coprime : b.Coprime p) (notdvd : ¬ p ∣ E)
    (passes : (b : ZMod (p^e))^E = 1) : (b : ZMod (p^e))^(p-1) = 1 := by
  let u := ZMod.unitOfCoprime b (coprime.pow_right e)
  have euler := congrArg (fun w : (ZMod (p^e))ˣ => (w : ZMod (p^e))) (ZMod.pow_totient u)
  have totient : (b : ZMod (p^e))^(p^(e-1)*(p-1)) = 1 := by
    simpa only [u, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime,
      Nat.totient_prime_pow hp he] using euler
  have common := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr passes)
    (orderOf_dvd_iff_pow_eq_one.mpr totient)
  have cancel := ((hp.coprime_iff_not_dvd.mpr notdvd).pow_left (e-1)).gcd_mul_left_cancel_right (p-1)
  exact orderOf_dvd_iff_pow_eq_one.mp ((cancel ▸ common).trans (Nat.gcd_dvd_right E (p-1)))

/-- Both Fermat quotients bound the multiplicity of a prime in a passing number. -/
theorem simultaneous_prime_power_pass {p e k : ℕ} (hp : p.Prime) (large : 3 < p)
    (he : 0 < e) (hk : k ≠ 0) (dvd : p^e ∣ 3*2^k+1)
    (passes : (2 : ZMod (p^e))^(3*2^k) = 1) :
    (2 : ZMod (p^e))^(p-1) = 1 ∧ (3 : ZMod (p^e))^(p-1) = 1 := by
  have notdvd : ¬ p ∣ 3*2^k := by
    intro h
    have d := Nat.dvd_sub ((dvd_pow_self p (Nat.ne_of_gt he)).trans dvd) h
    rw [Nat.add_sub_cancel_left] at d
    exact hp.not_dvd_one d
  have coprime (b : ℕ) (pos : 0 < b) (small : b ≤ 3) : b.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt large) ((Nat.le_of_dvd pos d).trans small))).symm
  have three := base_three dvd ((even_two.pow_of_ne_zero hk : Even ((2 : ℕ)^k)).mul_left 3) passes
  exact ⟨prime_power_order_bound hp he (coprime 2 (by decide) (by decide)) notdvd passes,
    prime_power_order_bound hp he (coprime 3 (by decide) (by decide)) notdvd three⟩

/-- A repeated prime forces its multiplier to fail the same Fermat test modulo p². -/
theorem multiplier_power_at_square {p k v a : ℕ} (le : v ≤ k)
    (shape : p = 1 + 3*2^v*a) (dvd : p*p ∣ 3*2^k+1)
    (passes : (2 : ZMod (p*p))^(3*2^k) = 1) :
    (a : ZMod (p*p))^(3*2^k) = 1+p := by
  let R := ZMod (p*p)
  have modp : (p : R)^2 = 0 := by
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_self]
  have shapeR : (p : R) = 1 + 3*2^v*a := by
    have h := congrArg (fun z : ℕ => (z : R)) shape
    push_cast at h
    exact h
  have E : (3 : R)*2^k = -1 := power_relation dvd
  have eq : (a : R) = (1-p)*2^(k-v) := by
    have form : (3 : R)*2^v*a*2^(k-v) = -a := by
      calc
        _ = (3*(2^v*2^(k-v)) : R)*a := by ring
        _ = -a := by rw [← pow_add, Nat.add_sub_of_le le, E, neg_one_mul]
    linear_combination form + (2 : R)^(k-v) * shapeR
  change (a : R)^(3*2^k) = 1+(p : R)
  calc
    (a : R)^(3*2^k) = (((1 : R)-p)*2^(k-v))^(3*2^k) := congrArg (fun z : R => z^(3*2^k)) eq
    _ = ((1 : R)-p)^(3*2^k) := by
      have tail : ((2 : R)^(k-v))^(3*2^k) = 1 := by
        rw [pow_right_comm, passes, one_pow]
      rw [mul_pow, tail, mul_one]
    _ = 1+p := by
      have castE : ((3*2^k : ℕ) : R) = -1 := by
        have h := (ZMod.natCast_eq_zero_iff (3*2^k+1) (p*p)).mpr dvd
        rw [Nat.cast_add, Nat.cast_one] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [one_sub_pow_of_sq_zero _ modp, castE]
      ring

private theorem factor_not_squared_if_multiplier_passes {p k v a : ℕ} (hp : 1 < p) (le : v ≤ k)
    (shape : p = 1 + 3*2^v*a)
    (passes : (2 : ZMod (3*2^k+1))^(3*2^k) = 1)
    (multiplier : (a : ZMod (3*2^k+1))^(3*2^k) = 1) : ¬ p*p ∣ 3*2^k+1 := by
  intro dvd
  let cast := ZMod.castHom dvd (ZMod (p*p))
  have small : (2 : ZMod (p*p))^(3*2^k) = 1 := by
    have h := congrArg (fun z => cast z) passes
    simpa only [map_pow, map_ofNat, map_one] using h
  have a_small : (a : ZMod (p*p))^(3*2^k) = 1 := by
    have h := congrArg (fun z => cast z) multiplier
    simpa only [map_pow, map_natCast, map_one] using h
  have force := multiplier_power_at_square le shape dvd small
  have zero : (p : ZMod (p*p)) = 0 := by
    rw [a_small] at force
    linear_combination -force
  have lower := Nat.le_of_dvd (show 0 < p by omega) ((ZMod.natCast_eq_zero_iff p (p*p)).mp zero)
  nlinarith

/-- In particular, a factor 1 + 3·2^v cannot occur twice in a passing number. -/
theorem standard_factor_not_squared {p k v : ℕ} (hp : 1 < p) (le : v ≤ k)
    (shape : p = 1 + 3*2^v)
    (passes : (2 : ZMod (3*2^k+1))^(3*2^k) = 1) : ¬ p*p ∣ 3*2^k+1 :=
  factor_not_squared_if_multiplier_passes (a := 1) hp le (by simpa using shape) passes (by simp)

/-- The same exclusion applies to all pure powers of three as multipliers. -/
theorem power_three_multiplier_not_squared {p k v j : ℕ} (hp : 1 < p) (le : v ≤ k) (hk : k ≠ 0)
    (shape : p = 1 + 3*2^v*3^j)
    (passes : (2 : ZMod (3*2^k+1))^(3*2^k) = 1) : ¬ p*p ∣ 3*2^k+1 := by
  apply factor_not_squared_if_multiplier_passes hp le shape passes
  have even : Even (3*2^k) := (even_two.pow_of_ne_zero hk : Even ((2 : ℕ)^k)).mul_left 3
  have three := base_three (dvd_refl (3*2^k+1)) even passes
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_right_comm, three, one_pow]

theorem standard_of_order_divisibility {p k v a : ℕ} (odd : Odd a)
    (shape : p = 1+3*2^v*a) (dvd : p-1 ∣ 3*2^k) : a = 1 := by
  rw [shape, Nat.add_sub_cancel_left] at dvd
  have h : 2^v*a ∣ 2^k := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    (by simpa [Nat.mul_assoc] using dvd)
  have only_two : a ∣ 2^k := (dvd_mul_left a (2^v)).trans h
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp only_two
  by_contra! hne
  have hpos : j ≠ 0 := by intro hz; simp [hz] at hne
  have even : Even ((2 : ℕ)^j) := even_two.pow_of_ne_zero hpos
  exact (Nat.not_even_iff_odd.mpr odd) even

/-- A same-valuation pair in a passing number cannot satisfy Korselt divisibility at both factors. -/
theorem same_valuation_pair_no_korselt {p q k v a b : ℕ} (le : v ≤ k)
    (p_shape : p = 1+3*2^v*a) (q_shape : q = 1+3*2^v*b) (odd_a : Odd a) (odd_b : Odd b)
    (dvd : p*q ∣ 3*2^k+1) (passes : (2 : ZMod (3*2^k+1))^(3*2^k) = 1) :
    ¬ ((p-1 ∣ 3*2^k) ∧ (q-1 ∣ 3*2^k)) := by
  rintro ⟨first, second⟩
  have ha := standard_of_order_divisibility odd_a p_shape first
  have hb := standard_of_order_divisibility odd_b q_shape second
  simp only [ha, mul_one] at p_shape
  simp only [hb, mul_one] at q_shape
  have same := p_shape.trans q_shape.symm
  have big : 1 < p := by
    rw [p_shape]
    have positive : 0 < (3 : ℕ)*2^v := by positivity
    omega
  rw [← same] at dvd
  exact standard_factor_not_squared big le p_shape passes dvd

theorem multiplier_order {p q k v a j d : ℕ}
    (hp : p.Prime) (p_large : 3 < p) (hq : q.Prime) (q_large : 3 < q)
    (le : v ≤ k) (p_first : p ∣ 3 * 2^v + 1) (p_next : p ∣ 3 * 2^k + 1)
    (q_next : q ∣ 3 * 2^k + 1) (q_eq : q = 3 * 2^v * a + 1)
    (division : orderOf (2 : ZMod p) * j = d) (power : (2 : ZMod q)^d = 1) :
    (a : ZMod q)^j = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have two : (2 : ZMod q) ≠ 0 := by
    intro h
    exact (by omega : ¬ q ≤ 2) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have three : (3 : ZMod q) ≠ 0 := by
    intro h
    exact (by omega : ¬ q ≤ 3) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 q).mp h))
  have zero := (ZMod.natCast_eq_zero_iff (3 * 2^v * a + 1) q).mpr (by rw [← q_eq])
  push_cast at zero
  have first : (3 : ZMod q) * 2^v * a = -1 := by linear_combination zero
  have eq : (a : ZMod q) = 2^(k-v) := by
    apply mul_left_cancel₀ (mul_ne_zero three (pow_ne_zero v two))
    rw [first, mul_assoc, ← pow_add, Nat.add_sub_of_le le, power_relation q_next]
  obtain ⟨i, hi⟩ := power_index_class hp p_large le p_first p_next
  rw [eq, ← pow_mul, hi, mul_right_comm, division, pow_mul, power, one_pow]

theorem factor_size_core {p x : ℕ} (hp : p.Prime) (large : 3 < p) (hx : 2 ≤ x)
    (mod3 : x % 3 = 1) (pow_eq : (x : ZMod p)^6 = 1) : p ≤ x^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have product : ((x : ZMod p)-1) * (x+1) * (x^2+x+1) * (x^2-x+1) = 0 := by
    linear_combination pow_eq
  have x_le_sq : x ≤ x^2 := by nlinarith
  rcases mul_eq_zero.mp product with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have d : p ∣ x-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
          rw [Nat.cast_sub (by omega), Nat.cast_one, h])
        exact (Nat.le_of_dvd (by omega) d).trans (by omega)
      · have d : p ∣ x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
        exact (Nat.le_of_dvd (by omega) d).trans (by nlinarith)
    · have d : p ∣ x^2+x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
      have hd3 : 3 ∣ x^2+x+1 := by
        apply Nat.dvd_of_mod_eq_zero
        simp [Nat.add_mod, Nat.pow_mod, mod3]
      obtain ⟨c, hc⟩ := hd3
      rw [hc] at d
      have dc := (hp.dvd_mul.mp d).resolve_left (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega)
      have cpos : 0 < c := by nlinarith
      have ple := Nat.le_of_dvd cpos dc
      nlinarith
  · have d : p ∣ (x^2-x+1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
      push_cast [Nat.cast_sub x_le_sq]
      exact h)
    exact (Nat.le_of_dvd (by omega) d).trans (by omega)

theorem factor_size {p v : ℕ} (hp : p.Prime) (large : 3 < p) (hv : 3 ≤ v)
    (pow_eq : (2 : ZMod p)^(3 * 2^(v-1)) = 1) : p ≤ 2^(2^(v-1)) := by
  let x := 2^(2^(v-2))
  have even_exp : Even (2^(v-2)) := even_two.pow_of_ne_zero (by omega)
  have mod3 : x % 3 = 1 := by
    obtain ⟨t, ht⟩ := even_exp
    have e : 2^(v-2) = 2*t := by omega
    dsimp [x]
    rw [e, pow_mul]
    simp [Nat.pow_mod]
  have xbig : 2 ≤ x := by
    change 2 ≤ 2^(2^(v-2))
    have positive : 0 < 2^(v-2) := by positivity
    exact (show 2^1 ≤ _ from Nat.pow_le_pow_right (by decide) (by omega))
  have exp : 2^(v-1) = 2^(v-2)*2 := by
    rw [show v-1 = (v-2)+1 by omega, pow_succ]
  have field_eq : (x : ZMod p)^6 = 1 := by
    dsimp [x]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [exp] at pow_eq
    convert pow_eq using 2; ring
  have bound := factor_size_core hp large xbig mod3 field_eq
  rw [exp, pow_mul]
  exact bound

theorem split_factor_exclusive {p : ℕ} (hp : p.Prime) (large : 3 < p) (x : ZMod p) :
    (x - 1 = 0 → x^2+x+1 ≠ 0 ∧ x+1 ≠ 0 ∧ x^2-x+1 ≠ 0) ∧
    (x^2+x+1 = 0 → x+1 ≠ 0 ∧ x^2-x+1 ≠ 0) ∧
    (x+1 = 0 → x^2-x+1 ≠ 0) := by
  let : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have three : (3 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  constructor
  · intro h
    have eq : x = 1 := sub_eq_zero.mp h
    rw [eq]
    norm_num
    exact ⟨three, two⟩
  · constructor
    · intro plus
      constructor
      · intro linear
        have eq : x = -1 := eq_neg_of_add_eq_zero_left linear
        rw [eq] at plus
        norm_num at plus
      · intro minus
        have eq : (2 : ZMod p)*x = 0 := by linear_combination plus - minus
        rcases mul_eq_zero.mp eq with h | h
        · exact two h
        · rw [h] at plus
          norm_num at plus
    · intro linear minus
      have eq : x = -1 := eq_neg_of_add_eq_zero_left linear
      rw [eq] at minus
      norm_num at minus
      exact three minus

private theorem split_power_relation {p k u : ℕ} (hN : p ∣ 3 * 2^k + 1) (even : Even u) :
    (3 : ZMod p)^u * ((2 : ZMod p)^u)^k = 1 := by
  let x := (2 : ZMod p)^u
  let y := (3 : ZMod p)^u
  show y * x^k = 1
  calc
    y * x^k = ((3 : ZMod p) * 2^k)^u := by
      dsimp [x, y]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k u]
    _ = 1 := by rw [power_relation hN, even.neg_one_pow]

private theorem order_eq_of_mul_eq_one {p : ℕ} {x y : ZMod p} (hxy : x*y = 1) :
    orderOf x = orderOf y := by
  have pow_iff (n : ℕ) : x^n = 1 ↔ y^n = 1 := by
    have product : x^n*y^n = 1 := by rw [← mul_pow, hxy, one_pow]
    constructor
    · intro hx
      simpa [hx] using product
    · intro hy
      simpa [hy] using product
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((pow_iff _).mpr (pow_orderOf_eq_one y))
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((pow_iff _).mp (pow_orderOf_eq_one x))

/-- The order on the base-3 side determines the residue of the exponent on each split pair. -/
theorem split_order_exact {p k u : ℕ} (hN : p ∣ 3 * 2^k + 1) (even : Even u) (hk : k ≠ 0) :
    orderOf ((3 : ZMod p)^u) =
      orderOf ((2 : ZMod p)^u) / Nat.gcd (orderOf ((2 : ZMod p)^u)) k := by
  rw [order_eq_of_mul_eq_one (split_power_relation hN even), orderOf_pow' _ hk]

theorem split_order_relation {p k u : ℕ} (hN : p ∣ 3 * 2^k + 1) (even : Even u) :
    orderOf ((3 : ZMod p)^u) ∣ orderOf ((2 : ZMod p)^u) :=
  (order_eq_of_mul_eq_one (split_power_relation hN even)).symm ▸ orderOf_pow_dvd _

/-- For an order-six row, the base-3 residue is the inverse power indexed by k modulo six. -/
theorem split_sixth_inverse {p k u : ℕ} (hN : p ∣ 3 * 2^k + 1) (even : Even u)
    (six : orderOf ((2 : ZMod p)^u) = 6) :
    (3 : ZMod p)^u = ((2 : ZMod p)^u)^(6-k%6) := by
  let x := (2 : ZMod p)^u
  let y := (3 : ZMod p)^u
  have order : orderOf x = 6 := six
  have h := split_power_relation hN even
  change y*x^k = 1 at h
  have reduced : y*x^(k%6) = 1 := by
    rw [← order, pow_mod_orderOf]
    exact h
  have power : x^6 = 1 := by rw [← order, pow_orderOf_eq_one]
  change y = x^(6-k%6)
  have rem : k%6 ≤ 6 := by omega
  calc
    y = y*x^6 := by rw [power, mul_one]
    _ = (y*x^(k%6))*x^(6-k%6) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le rem]
    _ = x^(6-k%6) := by rw [reduced, one_mul]

/-- Each quadratic split has a distinct linear term for each possible exponent residue. -/
theorem split_sixth_linear_terms {p k u : ℕ} (hN : p ∣ 3 * 2^k + 1) (even : Even u)
    (six : orderOf ((2 : ZMod p)^u) = 6)
    (letx : ((2 : ZMod p)^u)^2 - (2 : ZMod p)^u + 1 = 0) :
    let x := (2 : ZMod p)^u
    let y := (3 : ZMod p)^u
    (k%6 = 1 → y+x-1 = 0) ∧ (k%6 = 2 → y+x = 0) ∧
    (k%6 = 4 → y-x+1 = 0) ∧ (k%6 = 5 → y-x = 0) := by
  let x := (2 : ZMod p)^u
  let y := (3 : ZMod p)^u
  change x^2-x+1 = 0 at letx
  have inv : y = x^(6-k%6) := split_sixth_inverse hN even six
  have cube : x^3 = -1 := by linear_combination (x+1)*letx
  have fourth : x^4 = -x := by rw [show 4 = 3+1 by decide, pow_succ, cube, neg_one_mul]
  have fifth : x^5 = 1-x := by
    rw [show 5 = 4+1 by decide, pow_succ, fourth]
    linear_combination -letx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    change y+x-1 = 0
    rw [inv, hm, show 6-1 = 5 by decide, fifth]
    ring
  · intro hm
    change y+x = 0
    rw [inv, hm, show 6-2 = 4 by decide, fourth, neg_add_cancel]
  · intro hm
    change y-x+1 = 0
    rw [inv, hm, show 6-4 = 2 by decide]
    exact letx
  · intro hm
    change y-x = 0
    rw [inv, hm, show 6-5 = 1 by decide, pow_one, sub_self]

theorem split_factor_orders {p : ℕ} (hp : p.Prime) (large : 3 < p) (x : ZMod p) :
    (x - 1 = 0 → orderOf x = 1) ∧ (x^2+x+1 = 0 → orderOf x = 3) ∧
    (x+1 = 0 → orderOf x = 2) ∧ (x^2-x+1 = 0 → orderOf x = 6) := by
  let : Fact p.Prime := ⟨hp⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have distinct : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply two
    linear_combination -h
  have exclusive := split_factor_exclusive hp large x
  refine ⟨fun h => orderOf_eq_one_iff.mpr (sub_eq_zero.mp h), ?_, ?_, ?_⟩
  · intro h
    have cube : x^3 = 1 := by linear_combination (x-1)*h
    have dvd := orderOf_dvd_iff_pow_eq_one.mpr cube
    rcases (Nat.dvd_prime Nat.prime_three).mp dvd with one | three
    · have eq := orderOf_eq_one_iff.mp one
      exact False.elim ((exclusive.1 (sub_eq_zero.mpr eq)).1 h)
    · exact three
  · intro h
    have eq : x = -1 := eq_neg_of_add_eq_zero_left h
    have square : x^2 = 1 := by rw [eq]; norm_num
    have dvd := orderOf_dvd_iff_pow_eq_one.mpr square
    rcases (Nat.dvd_prime Nat.prime_two).mp dvd with one | two
    · exact False.elim (distinct (eq.symm.trans (orderOf_eq_one_iff.mp one)))
    · exact two
  · intro h
    have cube : x^3 = -1 := by linear_combination (x+1)*h
    have sixth : x^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul, cube]; norm_num
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) sixth
    intro q prime dvd
    rcases (prime.dvd_mul.mp (show q ∣ 2*3 from dvd)) with first | second
    · have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp first
      subst q
      change x^3 ≠ 1
      exact cube ▸ distinct
    · have eq := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_three).mp second
      subst q
      change x^2 ≠ 1
      intro square
      have negative : x = -1 := by
        calc
          x = x^2*x := by rw [square, one_mul]
          _ = x^3 := by ring
          _ = -1 := cube
      exact (exclusive.2.2 (by rw [negative]; norm_num)) h

#print axioms split_factor_orders

#print axioms split_order_relation
#print axioms split_order_exact
#print axioms split_sixth_inverse
#print axioms split_sixth_linear_terms

#print axioms split_factor_exclusive

#print axioms factor_size

#print axioms multiplier_order
#print axioms simultaneous_prime_power_pass
#print axioms multiplier_power_at_square
#print axioms standard_factor_not_squared
#print axioms power_three_multiplier_not_squared
#print axioms same_valuation_pair_no_korselt
#print axioms standard_of_order_divisibility
#print axioms transfer_factor

#print axioms factor_one_mod_three
#print axioms semiprime_exponent
#print axioms semiprime_exponent_stronger
#print axioms semiprime_multiplier_mod_eight
#print axioms three_factor_exponent
#print axioms three_factor_exponent_stronger
#print axioms four_factor_exponent
#print axioms factor_count_bound
#print axioms screened_factor_count
#print axioms screened_small_factor_counts
#print axioms four_factor_exponent_stronger
#print axioms four_factor_second_congruence
#print axioms factor_count_second_congruence
#print axioms factor_count_second_congruence_of_small_count

#print axioms common_order

#print axioms minimum_even

end ProthFactorScreen
