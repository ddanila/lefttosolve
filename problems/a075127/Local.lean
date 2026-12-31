import Mathlib

/-!
The extra 2-adic estimate in section 3 of @xiaopengu114-lang's A075127 paper.
Use a valuation with values in the rationals extended by infinity.
The last four premises of 'derivative' are the first-order coefficient
lemma applied to four integral polynomial relations. No exact Leibniz rule
on the residue field is assumed.
-/

namespace SafeLocal
variable {K : Type*} [Field K]
local notation "V" => WithTop ℚ
local notation "c(" x ")" => ((x : ℚ) : WithTop ℚ)
variable (v : AddValuation K V)

theorem halve (x : K) (h2 : v 2 = c(1)) (s : ℚ) (hs : s ≤ 1)
    (h : v (1-x^2) = c(s)) :
    v (1-x) = c(s/2) ∧ v (1+x) = c(s/2) := by
  rw [show 1-x^2 = (1-x)*(1+x) by ring, v.map_mul] at h
  have he : v (1-x) = v (1+x) := by
    by_contra hn
    have hu := v.map_add_of_distinct_val hn
    rw [show 1-x+(1+x) = 2 by ring, h2] at hu
    have h' := (le_min_iff.mp hu.le)
    have h'' := add_le_add h'.1 h'.2
    rw [h, ← WithTop.coe_add, WithTop.coe_le_coe] at h''
    linarith
  rw [← he] at h ⊢
  cases hval : v (1-x) with
  | top => rw [hval] at h; simp at h
  | coe a =>
    rw [hval, ← WithTop.coe_add, WithTop.coe_inj] at h
    have : a = s/2 := by linarith
    simp [this]

theorem unit_of_pow (v : AddValuation K V) (x : K) (n : ℕ) (hn : 0 < n)
    (h : v (x^n) = 0) : v x = 0 := by
  rw [v.map_pow] at h
  rcases n with _|n
  · omega
  cases hv : v x with
  | top => rw [hv, succ_nsmul] at h; simp at h
  | coe a =>
    rw [hv, ← WithTop.coe_nsmul, ← WithTop.coe_zero, WithTop.coe_inj] at h
    rw [nsmul_eq_mul] at h
    have h' : (↑(n+1):ℚ) ≠ 0 := by positivity
    rw [(mul_eq_zero.mp h).resolve_left h']
    rfl

theorem fiber (t i r u : K) (h2 : v 2 = c(1)) (ht : v (1-t^4) = c(1))
    (hi : i^2 = -1) (hr : (1-t)*r = i*(1+t)) (hu : u^3 = r) :
    v t = 0 ∧ v (1-t) = c(1/4) ∧ v (1+t) = c(1/4) ∧
    v i = 0 ∧ v r = 0 ∧ v u = 0 ∧ v (r+i) = c(3/4) := by
  have hf := (halve v (t^2) h2 1 le_rfl (by rw [← pow_mul]; exact ht)).1
  obtain ⟨hl,hh⟩ := halve v t h2 (1/2) (by norm_num) hf
  norm_num only [show (1:ℚ)/2/2=1/4 by norm_num] at hl hh
  have tv : v t = 0 := v.map_eq_of_lt_sub (x:=1) (y:=t) (by
    rw [v.map_sub_swap, v.map_one, hl, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    norm_num) |>.trans v.map_one
  have iv : v i = 0 := unit_of_pow v i 2 (by decide) (by rw [hi, v.map_neg, v.map_one])
  have rv := congrArg v hr
  rw [v.map_mul, v.map_mul, hl, hh, iv, zero_add] at rv
  have rv' : v r = 0 :=
    (WithTop.add_left_inj (show c(1/4) ≠ ⊤ from WithTop.coe_ne_top)).mp (rv.trans (add_zero _).symm)
  have uv := unit_of_pow v u 3 (by decide) (by rw [hu,rv'])
  refine ⟨tv, hl, hh, iv, rv', uv, ?_⟩
  have hp : (1-t)*(r+i) = 2*i := by rw [mul_add,hr]; ring
  have z := congrArg v hp
  rw [v.map_mul, v.map_mul, hl, h2, iv, add_zero] at z
  apply (WithTop.add_left_inj (show c(1/4) ≠ ⊤ from WithTop.coe_ne_top)).mp
  rw [z, ← WithTop.coe_add]
  norm_num

/-- Lower bounds on products, keeping a possibly infinite valuation. -/
theorem move {x y : K} {a b : ℚ} (h : v x = c(a)) (k : c(a+b) ≤ v (x*y)) :
    c(b) ≤ v y := by
  rw [v.map_mul,h,WithTop.coe_add] at k
  exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp k

theorem derivative (t i r u dt di dr du : K)
    (h2 : v 2 = c(1)) (ht : v (1-t^4) = c(1))
    (hi : i^2 = -1) (hr : (1-t)*r = i*(1+t)) (hu : u^3 = r)
    (dt4 : 0 ≤ v (4*t^3*dt))
    (di2 : 0 ≤ v (2*i*di))
    (dr1 : 0 ≤ v ((1-t)*dr - ((r+i)*dt + (1+t)*di)))
    (du3 : 0 ≤ v (3*u^2*du - dr)) :
    c(-3/2) ≤ v du := by
  obtain ⟨tv, hl, hh, iv, _, uv, ri⟩ := fiber v t i r u h2 ht hi hr hu
  have v3 : v 3 = 0 := by
    rw [show (3:K) = 1+2 by norm_num, v.map_add_eq_of_lt_left, v.map_one]
    rw [v.map_one, h2, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    norm_num
  have v4 : v (4*t^3) = c(2) := by
    rw [show (4:K) = 2*2 by norm_num,v.map_mul, v.map_mul, h2, v.map_pow, tv,
        smul_zero, add_zero, ← WithTop.coe_add]
    norm_num
  have dt' : c(-2) ≤ v dt := move v v4 (by simpa using dt4)
  have vi : v (2*i) = c(1) := by rw [v.map_mul,h2,iv,add_zero]
  have di' : c(-1) ≤ v di := move v vi (by simpa using di2)
  have er : c(-5/4) ≤ v ((r+i)*dt + (1+t)*di) := by
    apply v.map_le_add
    · rw [v.map_mul,ri]
      exact le_trans (by rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num)
        (add_le_add (le_refl c(3/4)) dt')
    · rw [v.map_mul,hh]
      exact le_trans (by rw [← WithTop.coe_add, WithTop.coe_le_coe]; norm_num)
        (add_le_add (le_refl c(1/4)) di')
  have dr' : c(-3/2) ≤ v dr := by
    apply move v hl
    have low : c(-5/4) ≤ 0 := by rw [← WithTop.coe_zero, WithTop.coe_le_coe]; norm_num
    have key := v.map_le_add (low.trans dr1) er
    rw [sub_add_cancel] at key
    rw [show (1:ℚ)/4 + -3/2 = -5/4 by norm_num]
    exact key
  have cu : v (3*u^2) = c(0) := by rw [v.map_mul,v3,v.map_pow,uv,smul_zero,add_zero]; rfl
  have low : c(-3/2) ≤ 0 := by rw [← WithTop.coe_zero, WithTop.coe_le_coe]; norm_num
  have key := v.map_le_add (low.trans du3) dr'
  rw [sub_add_cancel] at key
  exact move v cu (by rw [zero_add]; exact key)

end SafeLocal
#print axioms SafeLocal.fiber
#print axioms SafeLocal.derivative
