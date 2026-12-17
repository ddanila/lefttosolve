import Mathlib
open Nat
namespace Mean

lemma addition (m n : ℕ) :
    fib (m+n) + fib m * fib n = fib (m+1)*fib n + fib m*fib (n+1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.add_assoc, fib_add, fib_add_two]
    ring

lemma lift_one {p t e : ℕ} (he : 0 < e) (h : p^e ∣ fib t) :
    p^(e+1) ∣ fib (p*t) := by
  let M := p^(e+1)
  let A : ZMod M := fib (t+1)
  let B : ZMod M := fib t
  have sq : B * B = 0 := by
    unfold B
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow p (show e+1 ≤ e+e by omega)).trans
      (by rw [pow_add]; exact Nat.mul_dvd_mul h h)
  have pair (j : ℕ) :
      (fib (j*t+1) : ZMod M) = A^j ∧
      (fib (j*t) : ZMod M) = j * B * A^(j-1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, fib_add]
      push_cast
      have eq := congrArg (fun x : ℕ => (x : ZMod M)) (addition (j*t) t)
      push_cast at eq
      change _ + _ * B = _ * B + _ * A at eq
      rw [ih.1, ih.2] at eq
      change _ * B + _ * A = _ ∧ _
      rw [ih.1, ih.2, pow_succ]
      have vanish : (j : ZMod M) * B * A^(j-1) * B = 0 := by
        linear_combination (j : ZMod M) * A^(j-1) * sq
      rw [vanish, zero_add]
      refine ⟨rfl, ?_⟩
      rw [vanish, add_zero] at eq
      rw [eq]
      cases j with
      | zero => simp
      | succ j => simp only [Nat.succ_sub_one, pow_succ]; ring
  have vanish : (p : ZMod M) * B = 0 := by
    unfold B
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    unfold M
    rw [_root_.pow_succ']
    exact Nat.mul_dvd_mul_left _ h
  apply (ZMod.natCast_eq_zero_iff _ M).mp
  rw [(pair p).2, vanish, zero_mul]

theorem transfer {p n t : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (ht : p ∣ fib t) (e : ℕ) (h : p^e ∣ fib n) : p^e ∣ fib t := by
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases hz : e = 0
    · simpa [hz] using ht
    have big := lift_one (Nat.pos_of_ne_zero hz) (ih ((pow_dvd_pow p (Nat.le_succ e)).trans h))
    have both := Nat.dvd_gcd h big
    rw [← Nat.fib_gcd] at both
    have cop := (hp.coprime_iff_not_dvd.mpr hn).symm
    have dvd : Nat.gcd n (p*t) ∣ t :=
      (cop.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
    exact both.trans (Nat.fib_dvd _ _ dvd)

lemma fib_sum (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, fib i) + 1 = fib (m+2) := by
  induction m with
  | zero => simp [fib_add_two]
  | succ m ih =>
    have step : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [step, Finset.sum_insert (by simp), add_assoc, ih, fib_add_two (n:=m+1)]

lemma odd_cassini {m : ℕ} (hm : Odd m) :
    fib (m+1) * fib (m+3) + 1 = fib (m+2)^2 := by
  obtain ⟨j,rfl⟩ := hm
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    generalize 2*j+1 = m at *
    rw [show m+2+1=m+3 by omega, show m+2+3=m+3+2 by omega, fib_add_two (n:=m+3),
        show m+2+2=m+4 by omega, fib_add_two (n:=m+2)]
    rw [fib_add_two (n:=m+1)] at *
    nlinarith

lemma mean_product {m : ℕ} (odd : Odd m)
    (mean : m ∣ ∑ i ∈ Finset.Icc 1 m, fib i) : m ∣ fib (m+1)*fib (m+3) := by
    refine mean.trans ?_
    let s := ∑ i ∈ Finset.Icc 1 m, fib i
    refine ⟨s+2, ?_⟩
    have h := odd_cassini odd
    rw [← fib_sum m] at h
    unfold s
    nlinarith

theorem repeated_factor {m p t e : ℕ} (odd : Odd m)
    (mean : m ∣ ∑ i ∈ Finset.Icc 1 m, fib i)
    (prime : p.Prime) (large : 3 < p) (dv : p^e ∣ m) (ht : p ∣ fib t) :
    p^e ∣ fib t := by
  by_cases he : e = 0
  · simp [he]
  have pm := (dvd_pow_self p he).trans dv
  have product := dv.trans (mean_product odd mean)
  have avoid (j : ℕ) (hj : 0 < j) (small : j < p) : ¬ p ∣ m+j :=
    fun d => small.not_ge (Nat.le_of_dvd hj ((Nat.dvd_add_right pm).mp d))
  by_cases left : p ∣ fib (m+1)
  · have right : ¬ p ∣ fib (m+3) := by
      intro h
      rw [fib_add_two (n:=m+1)] at h
      have g := Nat.dvd_gcd left ((Nat.dvd_add_right left).mp h)
      rw [(fib_coprime_fib_succ (m+1)).gcd_eq_one] at g
      exact prime.not_dvd_one g
    exact transfer prime (avoid 1 (by decide) (by omega)) ht e
      (((prime.coprime_iff_not_dvd.mpr right).pow_left e).dvd_of_dvd_mul_right product)
  · exact transfer prime (avoid 3 (by decide) large) ht e
      (((prime.coprime_iff_not_dvd.mpr left).pow_left e).dvd_of_dvd_mul_left product)

def Integral (m : ℕ) := m ∣ ∑ i ∈ Finset.Icc 1 m, fib i

lemma odd_before_even {m : ℕ} (hm : Odd m) (next : Integral (m+1)) :
    ¬ 3 ∣ m := by
  intro h
  have two : 2 ∣ m+1 := even_iff_two_dvd.mp (hm.add_odd (by decide : Odd 1))
  have f : 2 ∣ fib (m+1+2) := by
    change 2 ∣ fib (m+3)
    have h3 : 3 ∣ m+3 := dvd_add h (dvd_refl _)
    exact (show 2 ∣ fib 3 by decide).trans (fib_dvd _ _ h3)
  rw [← fib_sum (m+1)] at f
  exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right (two.trans next)).mp f)

lemma no_five {m : ℕ} (odd : Odd m) (mean : Integral m) (three : ¬ 3 ∣ m) :
    ¬ 5 ∣ m := by
  intro five
  have f5 := (show 5 ∣ fib 5 by decide).trans (fib_dvd _ _ five)
  have both := Nat.dvd_gcd f5 (five.trans (mean_product odd mean))
  have g : Nat.Coprime (fib m) (fib (m+3)) := by
    unfold Nat.Coprime
    rw [← fib_gcd, Nat.gcd_self_add_right, (Nat.prime_three.coprime_iff_not_dvd.mpr three).symm.gcd_eq_one]
    rfl
  rw [((fib_coprime_fib_succ m).mul_right g).gcd_eq_one] at both
  exact (by decide : ¬ 5 ∣ 1) both

theorem triple {n : ℕ} (first : Integral n) (second : Integral (n+1))
    (third : Integral (n+2)) :
    ∃ m ∈ Finset.Icc n (n+1), Odd m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m ∧
      ∀ p e t : ℕ, p.Prime → p^e ∣ m → p ∣ fib t → p^e ∣ fib t := by
  have pick : ∃ m ∈ Finset.Icc n (n+1), Odd m ∧ Integral m ∧ Integral (m+1) := by
    rcases Nat.even_or_odd n with h|h
    · exact ⟨n+1, Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩, h.add_odd (by decide : Odd 1),second,third⟩
    · exact ⟨n, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,h,first,second⟩
  obtain ⟨m,mem,odd,mean,next⟩ := pick
  have three := odd_before_even odd next
  refine ⟨m,mem,odd,three,no_five odd mean three,?_⟩
  intro p e t prime dv ht
  by_cases ez : e = 0
  · simp [ez]
  have pm := (dvd_pow_self p ez).trans dv
  have two : ¬ 2 ∣ m := by simpa [← even_iff_two_dvd] using odd
  have large : 3 < p := by
    have := prime.two_le
    by_contra! h
    interval_cases p <;> contradiction
  exact repeated_factor odd mean prime large dv ht

#print axioms repeated_factor
#print axioms triple
end Mean
