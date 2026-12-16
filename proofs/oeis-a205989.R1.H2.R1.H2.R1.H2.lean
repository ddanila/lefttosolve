import OMAReductions.R_oeis_a205989_R1_H2_R1_H2_R1
import Mathlib

/- Wilson, A205989. The window choices came from a Boolean search. All
factor lists and branching certificates are checked by kernel reduction. -/

/-!
A205989. Coverage criteria for decimal denominators and their remainder orbits.
The isolation argument is from our A205989 R1.H2.R1 reduction.
-/

namespace ShortCover

def Covers (n k : ℕ) := ∀ a < 10^n, ∃ i : ℕ, 10^n * (10^i % k) / k = a

private theorem cop_mod {a k : ℕ} : (a % k).Coprime k ↔ a.Coprime k := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm k a]

private theorem last_block {N k : ℕ} (hn : 10 ≤ N) (hk : 0 < k)
    (small : k < 2*N) (cover : (∀ a < N, ∃ i : ℕ, N * (10^i % k) / k = a)) : N ≤ k ∧ Nat.Coprime 10 k := by
  obtain ⟨i,hi⟩ := cover (N-1) (by omega)
  have hlo := (Nat.le_div_iff_mul_le hk).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (10^i) hk
  have h : N * k ≤ N * (10^i % k) + k := by omega
  have hr' : 10^i % k + 1 = k := by
    by_contra ne
    have := Nat.mul_le_mul_left N (show 10^i % k + 2 ≤ k by omega)
    nlinarith
  have nk : N ≤ k := by nlinarith [congrArg (N * ·) hr']
  refine ⟨nk, ?_⟩
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k)] at hr'
    omega
  apply Nat.Coprime.of_dvd_left (dvd_pow_self 10 nz)
  rw [← cop_mod, show 10^i % k = k-1 by omega, Nat.coprime_self_sub_left hk]
  exact Nat.coprime_one_left k

private theorem middle {N m : ℕ} (hm : 2 ≤ m) (co : N.Coprime m) :
    ∃ j < m, m ≤ 2*(N*j % m)+1 ∧ 2*(N*j % m) ≤ m := by
  let _ : NeZero m := ⟨by omega⟩
  let z : ZMod m := (N : ZMod m)⁻¹ * ↑(m/2)
  refine ⟨z.val, ZMod.val_lt _, ?_⟩
  have inv : (N : ZMod m)⁻¹ * N = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul co
  have eq : N * z.val % m = m/2 := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc, mul_comm (N : ZMod m), inv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : m/2 < m)]
  rw [eq]
  omega

/-- The nonunit d*j is the sole integer in the block with index N*j/m. -/
private theorem isolate {N d m j r : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d)
    (small : d*m+d ≤ 2*N) (lo : m ≤ 2*(N*j % m)+1) (hi : 2*(N*j % m) ≤ m)
    (eq : N*r/(d*m) = N*j/m) : r = d*j := by
  have pos : 0 < d*m := by positivity
  have l := (Nat.le_div_iff_mul_le pos).mp eq.ge
  have h := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le eq.le)
  have id := congrArg (d * ·) (Nat.mod_add_div (N*j) m)
  have l' := Nat.mul_le_mul_left d lo
  have h' := Nat.mul_le_mul_left d hi
  rcases lt_trichotomy r (d*j) with hr | hr | hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, hd, h', id, l]
  · exact hr
  · have := Nat.mul_le_mul_left N hr
    nlinarith only [this, small, l', id, h]


private theorem divisor_gap {n k d : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : k < 2*10^n) (cover : ∀ a < 10^n, ∃ i : ℕ, 10^n * (10^i % k) / k = a)
    (dvd : d ∣ k) (hd : 2 ≤ d) (lt : d < k) : 2*10^n < k+d := by
  by_contra! hgap
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨nk,co⟩ := last_block big hk small cover
  obtain ⟨m,rfl⟩ := dvd
  have hm : 2 ≤ m := by
    by_contra! h
    nlinarith
  obtain ⟨j,hj,lo,hi⟩ := middle hm ((co.pow_left n).of_dvd_right (dvd_mul_left _ _))
  have a : 10^n*j/m < 10^n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left hj (by positivity))
  obtain ⟨i,eq⟩ := cover _ a
  have unit := cop_mod.mpr (co.pow_left i)
  rw [isolate hm hd hgap lo hi eq] at unit
  have dd := (unit.of_dvd_left (dvd_mul_right d j)).eq_one_of_dvd (dvd_mul_right d m)
  omega

private theorem rem_pow (p i : ℕ) : ((10 : ZMod p)^i).val = 10^i % p := by
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat]

private theorem full {n k : ℕ} (hk : 0 < k) (small : k < 2*10^n)
    (cover : Covers n k) (co : Nat.Coprime 10 k) :
    orderOf (ZMod.unitOfCoprime 10 co) = Nat.totient k := by
  let _ : NeZero k := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let D := orderOf u
  have dvd : D ∣ Nat.totient k := by
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have dp : 0 < D := Nat.pos_of_dvd_of_pos dvd (Nat.totient_pos.mpr hk)
  have e : D = orderOf (10 : ZMod k) := by
    simpa [u] using (orderOf_units (y := u)).symm
  let f := fun i : ℕ => 10^n * (10^i % k) / k
  have sub : Finset.range (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    refine Finset.mem_image.mpr ⟨i % D, Finset.mem_range.mpr (Nat.mod_lt i dp), ?_⟩
    unfold f
    rw [e]
    rw [← rem_pow, pow_mod_orderOf, rem_pow]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, Finset.card_range] at bound
  have upper := Nat.totient_le k
  obtain ⟨m,hm⟩ := dvd
  change D = _
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left D (show 2 ≤ m+1+1 by omega)
    omega

private theorem hit {k r : ℕ} (co : Nat.Coprime 10 k) (hk : 0 < k)
    (ord : orderOf (ZMod.unitOfCoprime 10 co) = Nat.totient k)
    (hr : r < k) (rc : r.Coprime k) : ∃ i : ℕ, 10^i % k = r := by
  let _ : NeZero k := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  have ord : orderOf u = Fintype.card (ZMod k)ˣ := by rwa [ZMod.card_units_eq_totient]
  let f : Fin (orderOf u) → (ZMod k)ˣ := fun i => u^i.val
  have sur : Function.Surjective f := by
    apply Function.Bijective.surjective
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, ord]⟩
    intro i j eq
    exact Fin.ext (pow_injOn_Iio_orderOf (x := u) i.isLt j.isLt eq)
  obtain ⟨i,hi⟩ := sur (ZMod.unitOfCoprime r rc)
  have cast : (10 : ZMod k)^i.val = (r : ZMod k) := by
    simpa [f,u] using congrArg (fun v : (ZMod k)ˣ => (v : ZMod k)) hi
  refine ⟨i.val, ?_⟩
  rw [← ZMod.val_natCast, Nat.cast_pow, Nat.cast_ofNat, cast, ZMod.val_natCast, Nat.mod_eq_of_lt hr]

-- If the first point past the left endpoint is a multiple of p,
-- its distance from that endpoint (scaled by N) is also a multiple of p.
private theorem room {N k p t : ℕ} (odd : Odd k) (dvd : p ∣ k)
    (gap : 2*N < k+p) (ht : t ≤ N) (dt : p ∣ t) : t+N < k := by
  have a : p ∣ 2*t := dvd_mul_of_dvd_right dt _
  have lt : 2*t < k := by
    rcases lt_trichotomy (2*t) k with h | h | h
    · exact h
    · obtain ⟨j,hj⟩ := odd
      omega
    · have := Nat.le_of_dvd (by omega : 0 < 2*t-k) (Nat.dvd_sub a dvd)
      omega
  have := Nat.le_of_dvd (by omega : 0 < k-2*t) (Nat.dvd_sub dvd a)
  omega

private theorem point {N k p b : ℕ} (hn : 0 < N) (nk : N < k) (odd : Odd k)
    (pr : p.Prime) (dvd : p ∣ k) (gap : 2*N < k+p) :
    ∃ r : ℕ, b*k < N*r ∧ N*r < (b+1)*k ∧ ¬ p ∣ r := by
  let r := b*k/N+1
  have lo : b*k < N*r := by
    rw [mul_comm N]
    exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hi : N*r ≤ b*k+N := by
    unfold r
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  rw [add_mul, one_mul]
  by_cases h : p ∣ r
  · have dt : p ∣ N*r-b*k :=
      Nat.dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right dvd _)
    have := room odd dvd gap (by omega : N*r-b*k ≤ N) dt
    refine ⟨r+1, ?_, ?_, ?_⟩
    · rw [mul_add, mul_one]; omega
    · rw [mul_add, mul_one]; omega
    · intro h'
      exact pr.not_dvd_one ((Nat.dvd_add_right h).mp h')
  · exact ⟨r,lo,by omega,h⟩

private theorem odd_of_coprime {k : ℕ} (co : Nat.Coprime 10 k) : Odd k := by
  have h : ¬ 2 ∣ k := fun d => Nat.prime_two.ne_one
    ((co.of_dvd_left (by decide : 2 ∣ 10)).eq_one_of_dvd d)
  rw [Nat.odd_iff]
  omega

/-- Below twice the number of blocks, coverage is equivalent to a prime
power with maximal multiplicative order and a sharp spacing constraint. -/
theorem covers_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (small : k < 2*10^n) :
    Covers n k ↔
      ∃ co : Nat.Coprime 10 k, orderOf (ZMod.unitOfCoprime 10 co) = Nat.totient k ∧
        ∃ p m : ℕ, p.Prime ∧ k = p^m ∧ 2*10^n < k+p ∧ 0 < m := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  let _ : NeZero k := ⟨by omega⟩
  constructor
  · intro cover
    obtain ⟨nk,co⟩ := last_block big hk small cover
    have ord := full hk small cover co
    have cyc : IsCyclic (ZMod k)ˣ := by
      apply isCyclic_of_orderOf_eq_card (ZMod.unitOfCoprime 10 co)
      rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have odd := odd_of_coprime co
    obtain ⟨p,m,pr,_,eq⟩ := (ZMod.isCyclic_units_iff_of_odd odd).mp cyc
    have hm : 0 < m := by
      by_contra! h
      rw [show m = 0 by omega, pow_zero] at eq
      omega
    have dvd : p ∣ k := eq.symm ▸ dvd_pow_self p hm.ne'
    refine ⟨co,ord,p,m,pr,eq,?_,hm⟩
    by_cases h : p < k
    · exact divisor_gap hn hk small cover dvd pr.two_le h
    · obtain ⟨j,hj⟩ := odd
      have even : 2 ∣ 10^n := dvd_pow (by decide : 2 ∣ 10) (by omega)
      omega
  · rintro ⟨co,ord,p,m,pr,eq,gap,hm⟩
    have dvd : p ∣ k := eq.symm ▸ dvd_pow_self p hm.ne'
    have odd := odd_of_coprime co
    have nk : 10^n < k := by
      have := Nat.le_of_dvd hk dvd
      omega
    intro b hb
    obtain ⟨r,lo,hi,h⟩ := point (b := b) (by omega : 0 < 10^n) nk odd pr dvd gap
    have rk : r < k := by
      by_contra! h
      exact (hi.trans_le (Nat.mul_le_mul_right k hb)).not_ge (Nat.mul_le_mul_left _ h)
    have rc : r.Coprime k := by
      rw [eq]
      exact (pr.coprime_iff_not_dvd.mpr h).symm.pow_right _
    obtain ⟨i,hi'⟩ := hit co hk ord rk rc
    refine ⟨i, ?_⟩
    rw [hi']
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr hi))
      ((Nat.le_div_iff_mul_le hk).mpr lo.le)

/-- For composite denominators only one base per exponent needs testing. -/
theorem short_list {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (small : k < 2*10^n)
    (comp : ¬ k.Prime) (cover : Covers n k) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ Nat.log 2 (2*10^n) ∧
      let p := Nat.nthRoot m (2*10^n)
      p.Prime ∧ k = p^m ∧ 2*10^n < k+p := by
  obtain ⟨_,_,p,m,pr,eq,gap,hm⟩ := (covers_iff hn hk small).mp cover
  have two : 2 ≤ m := by
    by_contra! h
    rw [show m = 1 by omega, pow_one] at eq
    exact comp (eq.symm ▸ pr)
  have bound : m ≤ Nat.log 2 (2*10^n) := by
    apply Nat.le_log_of_pow_le (by decide)
    exact (Nat.pow_le_pow_left pr.two_le m).trans (eq.symm.le.trans small.le)
  have up : p^m+p ≤ (p+1)^m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le two
    have mul := Nat.pow_le_pow_left (Nat.le_succ p) (j+1)
    have pos : p ≤ p^(j+1) := Nat.le_self_pow (by omega) _
    rw [show 2+j = j+1+1 by omega, pow_succ, pow_succ (p+1)]
    nlinarith
  have root : Nat.nthRoot m (2*10^n) = p := by
    refine le_antisymm (Nat.le_of_lt_succ ((Nat.nthRoot_lt_iff hm.ne').mpr ?_))
      ((Nat.le_nthRoot_iff hm.ne').mpr (eq.symm.le.trans small.le))
    rw [eq] at gap
    exact gap.trans_le up
  refine ⟨m,two,bound,?_⟩
  rw [root]
  exact ⟨pr,eq,gap⟩

-- After the initial block of 1/(2q) the numerators modulo q are 5·10^i.
theorem tail {n q : ℕ} (big : 10 ≤ 10^n) (hk : 2*10^n ≤ 2*q)
    (cover : Covers n (2*q)) :
    ∀ a < 10^n, 0 < a → ∃ i : ℕ, 10^n * ((5*10^i) % q) / q = a := by
  intro a ha pos
  obtain ⟨i,hi⟩ := cover a ha
  cases i with
  | zero =>
    rw [pow_zero, Nat.mod_eq_of_lt (by omega : 1 < 2*q), mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < 2*q)] at hi
    omega
  | succ i =>
    refine ⟨i, ?_⟩
    rw [pow_succ', show 10 * 10^i = 2 * (5*10^i) by ring, Nat.mul_mod_mul_left,
      mul_left_comm, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at hi
    exact hi

private theorem tail_coprime {N q : ℕ} (big : 10 ≤ N) (lo : N ≤ q) (small : q < 2*N)
    (cover : ∀ a < N, 0 < a → ∃ i : ℕ, N * ((5*10^i) % q) / q = a) :
    Nat.Coprime 10 q := by
  obtain ⟨i,hi⟩ := cover (N-1) (by omega) (by omega)
  have hlo := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (5*10^i) (by omega : 0 < q)
  have last : (5*10^i) % q = q-1 := by
    by_contra ne
    have := Nat.mul_le_mul_left N (show (5*10^i) % q + 2 ≤ q by omega)
    have : N*q ≤ N*((5*10^i)%q)+q := by omega
    nlinarith
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, mul_one, Nat.mod_eq_of_lt (by omega : 5 < q)] at last
    omega
  apply Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 10 nz) 5)
  rw [← cop_mod, last, Nat.coprime_self_sub_left (by omega : 0 < q)]
  exact Nat.coprime_one_left q

private theorem five {n q : ℕ} (big : 10 ≤ 10^n) (lo : 10^n ≤ q) (small : q < 2*10^n)
    (co : Nat.Coprime 10 q)
    (cover : ∀ a < 10^n, 0 < a → ∃ i : ℕ, 10^n * ((5*10^i) % q) / q = a) :
    ∃ j : ℕ, 10^j % q = 5 := by
  have hk : 0 < q := by omega
  by_cases edge : q+1 = 2*10^n
  · refine ⟨n+1, ?_⟩
    rw [pow_succ, show 10^n*10 = 5+5*q by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 5 < q)]
  let _ : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let D := orderOf u
  have dvd : D ∣ Nat.totient q := by
    rw [← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have dp : 0 < D := Nat.pos_of_dvd_of_pos dvd (Nat.totient_pos.mpr hk)
  have e : D = orderOf (10 : ZMod q) := by
    simpa [u] using (orderOf_units (y := u)).symm
  let f := fun i : ℕ => 10^n * ((5*10^i) % q) / q
  have sub : Finset.Ico 1 (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp ha
    obtain ⟨i,rfl⟩ := cover a lt pos
    refine Finset.mem_image.mpr ⟨i % D, Finset.mem_range.mpr (Nat.mod_lt i dp), ?_⟩
    have eq : 10^(i%D) % q = 10^i % q := by
      rw [e, ← rem_pow, pow_mod_orderOf, rem_pow]
    unfold f
    rw [Nat.mul_mod, eq, ← Nat.mul_mod]
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Ico, Finset.card_range] at bound
  have upper := Nat.totient_lt q (by omega : 1 < q)
  apply hit co hk _ (by omega) (co.of_dvd_left (by decide : 5 ∣ 10))
  change D = _
  obtain ⟨m,hm⟩ := dvd
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left D (show 2 ≤ m+1+1 by omega)
    omega

private theorem last_gap {n k d : ℕ} (big : 10 ≤ 10^n) (hk : 0 < k)
    (cover : Covers n k) (ten : d ∣ 10) (dvd : d ∣ k) : d*10^n ≤ k := by
  obtain ⟨i,hi⟩ := cover (10^n-1) (by omega)
  have hlo := (Nat.le_div_iff_mul_le hk).mp hi.ge
  rw [Nat.sub_mul, one_mul] at hlo
  have hr := Nat.mod_lt (10^i) hk
  have le : 10^n*k ≤ 10^n*(10^i%k)+k := by omega
  have nk : 10^n ≤ k := by
    have := Nat.mul_le_mul_left (10^n) (show 10^i%k+1 ≤ k by omega)
    nlinarith
  have nz : i ≠ 0 := by
    intro e
    rw [e, pow_zero, Nat.mod_eq_of_lt (by omega : 1 < k), mul_one] at le
    nlinarith
  have dd : d ∣ 10^i % k :=
    (Nat.dvd_mod_iff dvd).mpr (dvd_pow ten nz)
  have diff := Nat.le_of_dvd (by omega : 0 < k-10^i%k) (Nat.dvd_sub dvd dd)
  have := Nat.mul_le_mul_left (10^n) (show 10^i%k+d ≤ k by omega)
  nlinarith

theorem halve {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (small : 2*q < 4*10^n)
    (cover : Covers n (2*q)) : Covers n q := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have lower := last_gap big (by omega) cover (by decide : 2 ∣ 10) (dvd_mul_right 2 q)
  have lo : 10^n ≤ q := by omega
  have h := tail big lower cover
  have co := tail_coprime big lo (by omega) h
  obtain ⟨j,hj⟩ := five big lo (by omega) co h
  intro a ha
  by_cases zero : a = 0
  · obtain ⟨m,hm⟩ := odd_of_coprime co
    have even : 2 ∣ 10^n := dvd_pow (by decide : 2 ∣ 10) (by omega)
    refine ⟨0, ?_⟩
    rw [pow_zero, Nat.mod_eq_of_lt (by omega : 1 < q), mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < q), zero]
  obtain ⟨i,hi⟩ := h a ha (by omega)
  refine ⟨j+i, ?_⟩
  rw [pow_add, Nat.mul_mod, hj, ← Nat.mod_eq_of_lt (by omega : 5 < q), ← Nat.mul_mod]
  exact hi

theorem least_coprime {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (small : k < 4*10^n)
    (cover : Covers n k) (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have h5 : ¬5 ∣ k := by
    intro h
    have := last_gap big hk cover (by decide : 5 ∣ 10) h
    omega
  have h2 : ¬2 ∣ k := by
    rintro ⟨q,rfl⟩
    have := least q (by omega) (halve hn (by omega) small cover)
    omega
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h2, (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5⟩


private theorem combine_periods {a b s t : ℕ} (cop : a.Coprime b)
    (hs : 10^s ≡ 1 [MOD a]) (ht : 10^t ≡ 1 [MOD b]) :
    10^(s.lcm t) ≡ 1 [MOD a*b] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · obtain ⟨i,hi⟩ := Nat.dvd_lcm_left s t
    rw [hi, pow_mul]
    simpa using hs.pow i
  · obtain ⟨i,hi⟩ := Nat.dvd_lcm_right s t
    rw [hi, pow_mul]
    simpa using ht.pow i

private theorem split_period {a b : ℕ} (ha : 2 < a) (hb : 2 < b)
    (cop : a.Coprime b) (co : Nat.Coprime 10 (a*b)) :
    ∃ t : ℕ, 0 < t ∧ Even t ∧ 2*t ≤ (a*b).totient ∧ 10^t ≡ 1 [MOD a*b] := by
  obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_right.mp co
  have ea := (Nat.totient_even ha).two_dvd
  have eb := (Nat.totient_even hb).two_dvd
  have pos := Nat.lcm_pos (Nat.totient_pos.mpr (by omega : 0 < a))
    (Nat.totient_pos.mpr (by omega : 0 < b))
  refine ⟨_,pos,even_iff_two_dvd.mpr (ea.trans (Nat.dvd_lcm_left _ _)), ?_,
    combine_periods cop (Nat.ModEq.pow_totient ca) (Nat.ModEq.pow_totient cb)⟩
  rw [Nat.totient_mul cop, ← Nat.gcd_mul_lcm a.totient b.totient]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.totient_pos.mpr (by omega))) (Nat.dvd_gcd ea eb))

private theorem period_lower {n k t : ℕ} (cover : Covers n k)
    (ht : 0 < t) (period : 10^t ≡ 1 [MOD k]) : 10^n ≤ t := by
  let f := fun i : ℕ => 10^n * (10^i % k) / k
  have sub : Finset.range (10^n) ⊆ (Finset.range t).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    refine Finset.mem_image.mpr ⟨i % t, Finset.mem_range.mpr (Nat.mod_lt i ht), ?_⟩
    have e : 10^i ≡ 10^(i%t) [MOD k] := by
      conv_lhs => arg 2; rw [← Nat.mod_add_div i t]
      rw [pow_add, pow_mul]
      simpa using (period.pow (i/t)).mul_left (10^(i%t))
    unfold f
    rw [show 10^i % k = 10^(i%t) % k from e]
  simpa using (Finset.card_le_card sub).trans Finset.card_image_le

/-- A split into three pairwise coprime factors greater than two requires
at least four times the block count, even without a minimality hypothesis. -/
theorem three_factors {n a b c : ℕ} (ha : 2 < a) (hb : 2 < b) (hc : 2 < c)
    (ab : a.Coprime b) (abc : (a*b).Coprime c)
    (co : Nat.Coprime 10 (a*b*c)) (cover : Covers n (a*b*c)) :
    4*10^n < a*b*c := by
  obtain ⟨cab,cc⟩ := Nat.coprime_mul_iff_right.mp co
  obtain ⟨t,pt,et,bt,ht⟩ := split_period ha hb ab cab
  have pc := Nat.totient_pos.mpr (by omega : 0 < c)
  have lower := period_lower cover (Nat.lcm_pos pt pc)
    (combine_periods abc ht (Nat.ModEq.pow_totient cc))
  have g : 2 ≤ Nat.gcd t c.totient := Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ pt) (Nat.dvd_gcd et.two_dvd (Nat.totient_even hc).two_dvd)
  calc
    4*10^n ≤ 2*(Nat.gcd t c.totient * Nat.lcm t c.totient) := by
      have := Nat.mul_le_mul g lower
      omega
    _ = 2*t*c.totient := by rw [Nat.gcd_mul_lcm, mul_assoc]
    _ ≤ (a*b*c).totient := by rw [Nat.totient_mul abc]; exact Nat.mul_le_mul_right _ bt
    _ < a*b*c := by
      apply Nat.totient_lt
      have h : 1 < a*b := by nlinarith
      nlinarith

/-- For any nontrivial coprime split of an odd cover below 4N, the
two totients have gcd two and the decimal period is their lcm. -/
theorem split_order {n a b : ℕ} (ha : 2 < a) (hb : 2 < b)
    (cop : a.Coprime b) (small : a*b < 4*10^n) (cover : Covers n (a*b))
    (co : Nat.Coprime 10 (a*b)) :
    Nat.gcd a.totient b.totient = 2 ∧
    orderOf (10 : ZMod (a*b)) = Nat.lcm a.totient b.totient := by
  have hk : 1 < a*b := by nlinarith
  obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_right.mp co
  have period := combine_periods cop (Nat.ModEq.pow_totient ca) (Nat.ModEq.pow_totient cb)
  have pos := Nat.lcm_pos (Nat.totient_pos.mpr (by omega : 0 < a))
    (Nat.totient_pos.mpr (by omega : 0 < b))
  have lower := period_lower cover pos period
  have upper := Nat.totient_lt _ hk
  rw [Nat.totient_mul cop, ← Nat.gcd_mul_lcm a.totient b.totient] at upper
  have g : Nat.gcd a.totient b.totient = 2 := by
    have e := Nat.dvd_gcd (Nat.totient_even ha).two_dvd (Nat.totient_even hb).two_dvd
    have p := Nat.gcd_pos_of_pos_left b.totient (Nat.totient_pos.mpr (by omega : 0 < a))
    by_contra ne
    have := Nat.mul_le_mul (show 4 ≤ Nat.gcd a.totient b.totient by omega) lower
    omega
  rw [g] at upper
  refine ⟨g, ?_⟩
  have dvd : orderOf (10 : ZMod (a*b)) ∣ Nat.lcm a.totient b.totient := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr period
  have hp := Nat.pos_of_dvd_of_pos dvd pos
  have h := period_lower cover hp (by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [pow_orderOf_eq_one])
  obtain ⟨m,hm⟩ := dvd
  rcases m with _ | _ | m
  · simp at hm; omega
  · simpa using hm.symm
  · have := Nat.mul_le_mul_left (orderOf (10 : ZMod (a*b))) (show 2 ≤ m+1+1 by omega)
    omega

private theorem extract {k : ℕ} (hk : 1 < k) (odd : Odd k) (np : ¬ IsPrimePow k) :
    ∃ a b : ℕ, k = a*b ∧ 2 < a ∧ 2 < b ∧ IsPrimePow a ∧ a.Coprime b := by
  let p := k.minFac
  let m := k.factorization p
  let b := k / p^m
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hm : 0 < m := by
    simp [m, pos_iff_ne_zero, ← Finsupp.mem_support_iff, Nat.support_factorization,
      show k ≠ 0 by omega, hp, show p ∣ k from Nat.minFac_dvd k]
  have he : p^m*b = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hb : b ≠ 1 := by
    intro e
    apply np
    exact (exists_ordCompl_eq_one_iff_isPrimePow (by omega)).mpr ⟨p,hp,e⟩
  have ha := Nat.one_lt_pow hm.ne' hp.one_lt
  have bp : 0 < b := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at he; omega)
  rw [← he, Nat.odd_mul] at odd
  obtain ⟨u,hu⟩ := odd.1
  obtain ⟨v,hv⟩ := odd.2
  exact ⟨_,_,he.symm,by omega,by omega,⟨p,m,hp.prime,hm,rfl⟩,
    (Nat.coprime_ordCompl hp (show k ≠ 0 by omega)).pow_left m⟩

/-- An odd cover below 4N has at most two prime-power components. In the
two-component case the powers of ten visit exactly half of the units. -/
theorem odd_classification {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : k < 4*10^n) (cover : Covers n k)
    (odd : Odd k) :
    IsPrimePow k ∨ ∃ a b : ℕ, k = a*b ∧ IsPrimePow a ∧ IsPrimePow b ∧
      a.Coprime b ∧ Nat.gcd a.totient b.totient = 2 ∧
      2 * orderOf (10 : ZMod k) = k.totient := by
  have co : Nat.Coprime 10 k := by
    have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
    have h5 : ¬5 ∣ k := by
      intro h
      have := last_gap big hk cover (by decide : 5 ∣ 10) h
      omega
    obtain ⟨j,hj⟩ := odd
    exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (by omega),
        (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5⟩
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have nontriv : 1 < k := by
    by_contra! h
    obtain ⟨i,hi⟩ := cover 1 (by omega)
    simp [show k = 1 by omega] at hi
    omega
  by_cases np : IsPrimePow k
  · exact Or.inl np
  obtain ⟨a,b,rfl,ha,hb,pa,cop⟩ := extract nontriv (odd_of_coprime co) np
  obtain ⟨g,ord⟩ := split_order ha hb cop small cover co
  refine Or.inr ⟨a,b,rfl,pa,?_,cop,g,?_⟩
  · by_contra nb
    have ob := odd_of_coprime (Nat.coprime_mul_iff_right.mp co).2
    obtain ⟨u,v,rfl,hu,hv,_,uv⟩ := extract (by omega) ob nb
    rw [← mul_assoc] at co cover small
    obtain ⟨au,av⟩ := Nat.coprime_mul_iff_right.mp cop
    exact small.not_ge (three_factors ha hu hv au
      (Nat.coprime_mul_iff_left.mpr ⟨av,uv⟩) co cover).le
  · rw [ord, Nat.totient_mul cop, ← g, Nat.gcd_mul_lcm]

/-- A least cover below 4N has at most two prime-power components. In the
two-component case the powers of ten visit exactly half of the units. -/
theorem least_classification {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (small : k < 4*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    IsPrimePow k ∨ ∃ a b : ℕ, k = a*b ∧ IsPrimePow a ∧ IsPrimePow b ∧
      a.Coprime b ∧ Nat.gcd a.totient b.totient = 2 ∧
      2 * orderOf (10 : ZMod k) = k.totient := by
  exact odd_classification hn hk small cover
    (odd_of_coprime (least_coprime hn hk small cover least))


/-- The ceiling of the left endpoint of the block interval. -/
def firstPoint (n k a : ℕ) := (a*k + 10^n - 1) / 10^n

private theorem offset {n k a r B : ℕ} (hk : 0 < k) (small : k < B*10^n)
    (block : 10^n*r / k = a) : ∃ j : Fin B, r = firstPoint n k a + j.val := by
  have pos : 0 < 10^n := by positivity
  have lo := (Nat.le_div_iff_mul_le hk).mp block.ge
  have hi := (Nat.div_lt_iff_lt_mul hk).mp (show 10^n*r / k < a+1 by omega)
  rw [add_mul, one_mul] at hi
  have le : firstPoint n k a ≤ r := by
    apply (Nat.div_le_iff_le_mul pos).mpr
    rw [mul_comm r]
    omega
  have ceil : a*k ≤ firstPoint n k a * 10^n := by
    have := (Nat.div_le_iff_le_mul pos).mp (le_refl (firstPoint n k a))
    omega
  have lt : r < firstPoint n k a + B := by
    by_contra! h
    have := Nat.mul_le_mul_right (10^n) h
    rw [add_mul, mul_comm r] at this
    omega
  exact ⟨⟨r-firstPoint n k a, by omega⟩, by simp; omega⟩

private theorem power_test {G : Type} [CommGroup G] [Finite G] (u v : G)
    {m : ℕ} (idx : (Subgroup.zpowers u).index = m) (hm : 0 < m) :
    (∃ i : ℕ, u^i = v) ↔ ∃ j : Fin m, ∃ w : G, u^j.val * w^m = v := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨⟨i%m, Nat.mod_lt _ hm⟩, u^(i/m), ?_⟩
    rw [← pow_mul, mul_comm (i/m), ← pow_add]
    exact congrArg (u ^ ·) (Nat.mod_add_div i m)
  · rintro ⟨j,w,rfl⟩
    have h := (Subgroup.zpowers u).pow_index_mem w
    rw [idx] at h
    obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr h
    change u^i = w^m at hi
    exact ⟨j.val+i, by rw [pow_add, hi]⟩

/-- At each block only B consecutive remainders need testing. For
index two the residue test is a square or ten times a square. -/
theorem local_criterion {n k B : ℕ} (hk : 0 < k) (small : k < B*10^n)
    (co : Nat.Coprime 10 k) :
    Covers n k ↔
      ∃ m : ℕ, 1 ≤ m ∧ m < B ∧ m * orderOf (10 : ZMod k) = k.totient ∧
        ∀ a < 10^n, ∃ j : Fin B,
          let r := firstPoint n k a + j.val
          r < k ∧ 10^n*r/k = a ∧
          ∃ e : Fin m, ∃ w : (ZMod k)ˣ, (10 : ZMod k)^e.val * (w : ZMod k)^m = r := by
  let _ : NeZero k := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let H := Subgroup.zpowers u
  have card : H.index * orderOf (10 : ZMod k) = k.totient := by
    have h := H.index_mul_card
    unfold H at *
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ← orderOf_units] at h
    simpa [u] using h
  have hp := Nat.totient_pos.mpr hk
  have pos : 0 < orderOf (10 : ZMod k) := Nat.pos_of_dvd_of_pos
    (dvd_of_mul_left_eq _ card) hp
  constructor
  · intro cover
    have hm : 0 < H.index := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ card) hp
    have lower := period_lower cover pos (by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp [pow_orderOf_eq_one])
    refine ⟨H.index,hm,?_,card,?_⟩
    · by_contra! h
      have := Nat.mul_le_mul (show B ≤ H.index by omega) lower
      have := Nat.totient_le k
      omega
    intro a ha
    obtain ⟨i,hi⟩ := cover a ha
    obtain ⟨j,hj⟩ := offset hk small hi
    refine ⟨j, ?_⟩
    dsimp only
    rw [← hj]
    refine ⟨Nat.mod_lt _ hk,hi,?_⟩
    obtain ⟨e,w,hw⟩ := (power_test u (u^i) rfl hm).mp ⟨i,rfl⟩
    refine ⟨e,w,?_⟩
    simpa [u] using congrArg (fun v : (ZMod k)ˣ => (v : ZMod k)) hw
  · rintro ⟨m,hm,_,eq,test⟩ a ha
    have idx : H.index = m := Nat.eq_of_mul_eq_mul_right pos (card.trans eq.symm)
    obtain ⟨j,hr,block,e,w,hw⟩ := test a ha
    obtain ⟨i,hi⟩ := (power_test u (u^e.val*w^m) idx hm).mpr ⟨e,w,rfl⟩
    have cast := congrArg (fun v : (ZMod k)ˣ => (v : ZMod k)) hi
    have h : (10 : ZMod k)^i = ↑(firstPoint n k a + j.val) := by
      exact Eq.trans (by simpa [u] using cast : (10 : ZMod k)^i = (10 : ZMod k)^e.val * (w : ZMod k)^m) hw
    refine ⟨i,?_⟩
    rw [← rem_pow, h, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
    exact block


/-- After four digits, a denominator d*q with d dividing 10000 has
the same blocks as the shifted numerator c = 10000/d over q. -/
private theorem shift_four {d c q : ℕ} (hd : 0 < d) (eq : 10^4 = d*c)
    (n i : ℕ) :
    10^n * (10^(4+i) % (d*q)) / (d*q) = 10^n * (c*10^i % q) / q := by
  rw [pow_add, eq, mul_assoc d, Nat.mul_mod_mul_left, mul_left_comm,
    Nat.mul_div_mul_left _ _ hd]

private theorem prefix_count {n d c q : ℕ} (hd : 0 < d) (eq : 10^4 = d*c)
    (cover : Covers n (d*q)) (f : ℕ → ℕ) (s : ℕ)
    (tail : ∀ i : ℕ, ∃ j < s, f j = 10^n * (c*10^i % q) / q) :
    10^n ≤ 4+s := by
  let g := fun i : ℕ => 10^n * (10^i % (d*q)) / (d*q)
  have sub : Finset.range (10^n) ⊆
      (Finset.range 4).image g ∪ (Finset.range s).image f := by
    intro a ha
    obtain ⟨i,rfl⟩ := cover a (Finset.mem_range.mp ha)
    apply Finset.mem_union.mpr
    by_cases h : i < 4
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [shift_four hd eq]
    obtain ⟨l,hl,e⟩ := tail j
    exact Or.inr (Finset.mem_image.mpr ⟨l,Finset.mem_range.mpr hl,e⟩)
  have := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  simpa using this

private theorem scale_bound {n d s : ℕ} (big : 100 ≤ 10^n)
    (low : 10^n ≤ 4+s) (high : d*s < 14*10^n) : d < 15 := by
  by_contra! h
  have := Nat.mul_le_mul_right s h
  omega

/-- All factors of two and five are captured by the first four digits. -/
theorem decimal_split {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 14*10^n) (cover : Covers n k) :
    ∃ d q c : ℕ, k = d*q ∧ 10^4 = d*c ∧
      d ∈ ({1,2,4,5,8,10} : Finset ℕ) ∧ Nat.Coprime 10 q ∧ c.Coprime q := by
  let d := Nat.gcd (10^4) k
  let q := k / d
  let c := 10^4 / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by decide : 0 < 10^4)
  have eq : 10^4 = d*c := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have ek : k = d*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ek; omega)
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have low := prefix_count hd eq (q:=q) (ek ▸ cover) (fun j => 10^n*j/q) q
    (fun i => ⟨_,Nat.mod_lt (c*10^i) hq,rfl⟩)
  have h := scale_bound big low (d:=d) (by omega)
  have dvd : d ∣ 10^4 := ⟨c,eq⟩
  have options : d ∈ ({1,2,4,5,8,10} : Finset ℕ) := by
    have tab : ∀ i : Fin 15, i.val ∣ 10^4 → i.val ∈ ({1,2,4,5,8,10} : Finset ℕ) := by decide
    exact tab ⟨d,h⟩ dvd
  have cc : c.Coprime q := Nat.coprime_div_gcd_div_gcd hd
  refine ⟨d,q,c,ek,eq,options,cc.of_dvd_left ?_,cc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at options
  rcases options with h|h|h|h|h|h <;> rw [h] at eq <;> norm_num at eq <;> omega

/-- Coverage including the initial four positions and the shifted unit orbit.
The product of the discarded factor and the index is at most fourteen. -/
theorem shifted_criterion {n d q c : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (hq : 0 < q)
    (eq : 10^4 = d*c) (small : d*q < 14*10^n) (co : Nat.Coprime 10 q) :
    Covers n (d*q) ↔
      ∃ m : ℕ, 1 ≤ m ∧ d*m ≤ 14 ∧ m * orderOf (10 : ZMod q) = q.totient ∧
        ∀ a < 10^n, (∃ i : Fin 4, 10^n * (10^i.val % (d*q)) / (d*q) = a) ∨
          ∃ j : Fin 14,
            let r := firstPoint n q a + j.val
            r < q ∧ 10^n*r/q = a ∧
            ∃ e : Fin m, ∃ w : (ZMod q)ˣ,
              (c : ZMod q) * (10^e.val * (w : ZMod q)^m) = r := by
  let _ : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let H := Subgroup.zpowers u
  let D := orderOf (10 : ZMod q)
  have card : H.index * D = q.totient := by
    have h := H.index_mul_card
    unfold H at *
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ← orderOf_units] at h
    simpa [u,D] using h
  have hp := Nat.totient_pos.mpr hq
  have pos : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ card) hp
  have qs : q < 14*10^n := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hd) small
  have rem (i : ℕ) : ((c : ZMod q) * 10^i).val = (c*10^i) % q := by
    rw [← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  constructor
  · intro cover
    have hm : 0 < H.index := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ card) hp
    have low : 10^n ≤ 4+D := by
      apply prefix_count hd eq cover (fun j => 10^n * (c*10^j % q) / q)
      intro i
      refine ⟨i%D, Nat.mod_lt _ pos, ?_⟩
      rw [← rem, ← rem]
      unfold D
      rw [pow_mod_orderOf]
    refine ⟨H.index,hm,?_,card,?_⟩
    · have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
      apply Nat.le_of_lt_succ
      apply scale_bound big low
      rw [mul_assoc,card]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left d (Nat.totient_le q)) small
    intro a ha
    obtain ⟨i,hi⟩ := cover a ha
    by_cases h : i < 4
    · exact Or.inl ⟨⟨i,h⟩,hi⟩
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [shift_four hd eq] at hi
    obtain ⟨j,hj⟩ := offset hq qs hi
    refine Or.inr ⟨j,?_⟩
    dsimp only
    rw [← hj]
    refine ⟨Nat.mod_lt _ hq,hi,?_⟩
    obtain ⟨e,w,hw⟩ := (power_test u (u^l) rfl hm).mp ⟨l,rfl⟩
    refine ⟨e,w,?_⟩
    simpa [u] using congrArg (fun v : (ZMod q)ˣ => (c : ZMod q) * (v : ZMod q)) hw
  · rintro ⟨m,hm,_,he,test⟩ a ha
    have idx : H.index = m := Nat.eq_of_mul_eq_mul_right pos (card.trans he.symm)
    rcases test a ha with ⟨i,hi⟩ | ⟨j,hr,block,e,w,hw⟩
    · exact ⟨i.val,hi⟩
    obtain ⟨i,hi⟩ := (power_test u (u^e.val*w^m) idx hm).mpr ⟨e,w,rfl⟩
    have cast : (10 : ZMod q)^i = 10^e.val * (w : ZMod q)^m := by
      simpa [u] using congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) hi
    refine ⟨4+i,?_⟩
    rw [shift_four hd eq, ← rem, cast, hw, ZMod.val_natCast, Nat.mod_eq_of_lt hr]
    exact block

private theorem reflect_block {n q r a : ℕ} (co : Nat.Coprime 10 q)
    (hr : r < q) (pos : 0 < r) (ha : a < 10^n)
    (eq : 10^n * r / q = 10^n - 1 - a) :
    10^n * (q-r) / q = a := by
  have pq : 0 < q := by omega
  have nd : ¬ q ∣ 10^n*r := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt pos hr) ((co.symm.pow_right n).dvd_of_dvd_mul_left h)
  have hlo := (Nat.le_div_iff_mul_le pq).mp eq.ge
  have hhi := (Nat.div_lt_iff_lt_mul pq).mp (Nat.lt_succ_of_le eq.le)
  have ne : (10^n-1-a)*q ≠ 10^n*r := fun e => nd ⟨_,by rw [← e,mul_comm]⟩
  have h := congrArg (· * q) (show 10^n - 1 - a + 1 + a = 10^n by omega)
  simp only [Nat.succ_eq_add_one,add_mul,one_mul] at h hhi
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_sub]; omega
  · rw [Nat.mul_sub,add_mul,one_mul]; omega

/-- A full unit orbit after removing the decimal factor already covers
all blocks. Reflect the upper half to avoid the initial positions. -/
theorem remove_full {n d q c : ℕ} (hn : 2 ≤ n)
    (hd : d ∈ ({1,2,4,5,8,10} : Finset ℕ))
    (hq : 0 < q) (eq : 10^4 = d*c)
    (co : Nat.Coprime 10 q) (cover : Covers n (d*q))
    (period : orderOf (10 : ZMod q) = q.totient) : Covers n q := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have pd : 0 < d := by omega
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have ord : orderOf (ZMod.unitOfCoprime 10 co) = q.totient := by
    rw [← orderOf_units]
    simpa using period
  have low := prefix_count pd eq cover (fun j => 10^n*j/q) q
    (fun i => ⟨_,Nat.mod_lt (c*10^i) hq,rfl⟩)
  have large : 20 < d*q := by nlinarith
  have dvd : d ∣ 10^3 := by
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have upper : ∀ a < 10^n, 10^n ≤ 2*a →
      ∃ r : ℕ, r < q ∧ 0 < r ∧ r.Coprime q ∧ 10^n*r/q = a := by
    intro a ha high
    obtain ⟨i,hi⟩ := cover a ha
    have li := (Nat.le_div_iff_mul_le (by omega : 0 < d*q)).mp hi.ge
    have di : d ∣ 10^i := by
      by_cases h : 3 ≤ i
      · exact dvd.trans (pow_dvd_pow _ h)
      have h1 := Nat.mul_le_mul_right (d*q) high
      by_cases two : i = 2
      · by_cases eight : d = 8
        · have g : 200 < d*q := by rw [eight]; omega
          have h2 := Nat.mul_le_mul_left (10^n) (Nat.mod_le (10^i) (d*q))
          rw [two] at li h2
          nlinarith
        rw [two]
        rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction
      have h10 : 10^i % (d*q) ≤ 10 :=
        (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 10) (show i ≤ 1 by omega))
      have h2 := Nat.mul_le_mul_left (10^n) h10
      exfalso
      nlinarith
    obtain ⟨x,hx⟩ := di
    have cx : x.Coprime q := (co.pow_left i).of_dvd_left ⟨d,by rw [hx,mul_comm]⟩
    rw [hx,Nat.mul_mod_mul_left,mul_left_comm,Nat.mul_div_mul_left _ _ pd] at hi
    refine ⟨x%q,Nat.mod_lt _ hq,?_,cop_mod.mpr cx,hi⟩
    by_contra! h
    rw [show x%q = 0 by omega,mul_zero,Nat.zero_div] at hi
    omega
  intro a ha
  by_cases high : 10^n ≤ 2*a
  · obtain ⟨r,hr,_,cr,er⟩ := upper a ha high
    obtain ⟨i,hi⟩ := hit co hq ord hr cr
    exact ⟨i,by rw [hi,er]⟩
  have even : 2 ∣ 10^n := dvd_pow (by decide : 2 ∣ 10) (by omega)
  obtain ⟨r,hr,pr,cr,er⟩ := upper (10^n-1-a) (by omega) (by omega)
  have rc : (q-r).Coprime q := by
    rw [Nat.coprime_self_sub_left hr.le]
    exact cr
  obtain ⟨i,hi⟩ := hit co hq ord (by omega : q-r < q) rc
  exact ⟨i,by rw [hi]; exact reflect_block co hr pr ha er⟩

/-- A nontrivial decimal factor forces a proper subgroup at the least cover. -/
theorem least_split {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 14*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    ∃ d q m : ℕ, k = d*q ∧ d ∈ ({1,2,4,5} : Finset ℕ) ∧ Nat.Coprime 10 q ∧
      0 < m ∧ d*m ≤ 14 ∧ m * orderOf (10 : ZMod q) = q.totient ∧
      (d ≠ 1 → 2 ≤ m) := by
  obtain ⟨d,q,c,rfl,eq,hd,co,_⟩ := decimal_split hn hk small cover
  have pd := Nat.pos_of_mul_pos_right hk
  have pq := Nat.pos_of_mul_pos_left hk
  obtain ⟨m,pm,bm,om,_⟩ := (shifted_criterion hn pd pq eq small co).mp cover
  have proper : d ≠ 1 → 2 ≤ m := by
    intro ne
    by_contra! h
    rw [show m = 1 by omega, one_mul] at om
    have := least q pq (remove_full hn hd pq eq co cover om)
    nlinarith [show 2 ≤ d by omega]
  refine ⟨d,q,m,rfl,?_,co,pm,bm,om,proper⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega


private theorem square_hit {q t : ℕ} (hq : 0 < q) (co : Nat.Coprime 10 q)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient) (ct : t.Coprime q) :
    ∃ i : ℕ, 10^i ≡ t^2 [MOD q] := by
  let _ : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let H := Subgroup.zpowers u
  have card : H.index * orderOf (10 : ZMod q) = q.totient := by
    have h := H.index_mul_card
    unfold H at *
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ← orderOf_units] at h
    simpa [u] using h
  have pos := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have he : H.index = 2 := Nat.eq_of_mul_eq_mul_right pos (card.trans idx.symm)
  let w := ZMod.unitOfCoprime t ct
  obtain ⟨i,hi⟩ := (power_test u (w^2) he (by decide)).mpr ⟨0,w,by simp⟩
  refine ⟨i,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  simpa [u,w] using congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) hi

/-- At index two, discarding the factor four preserves every block. -/
theorem remove_four {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q) (co : Nat.Coprime 10 q)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (4*q)) : Covers n q := by
  let D := orderOf (10 : ZMod q)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have low := prefix_count (by decide : 0 < 4) (by decide : 10^4 = 4*2500) cover
    (fun j => 10^n*(2500*10^j % q)/q) D (by
      intro i
      refine ⟨i%D,Nat.mod_lt _ dp,?_⟩
      have rem : 10^(i%D) % q = 10^i % q := by
        unfold D
        rw [← rem_pow,pow_mod_orderOf,rem_pow]
      rw [Nat.mul_mod 2500, rem, ← Nat.mul_mod])
  have phi := Nat.totient_le q
  change 2*D = _ at idx
  obtain ⟨j,hj⟩ := square_hit hq co idx (co.of_dvd_left (by decide : 5 ∣ 10))
  let f := fun i : ℕ => 10^n * (10^i % q) / q
  have tail : ∀ a < 10^n, (2 ≤ a ∨ (0 < a ∧ 10*10^n < 4*q)) → ∃ i, f i = a := by
    intro a ha two
    obtain ⟨i,hi⟩ := cover a ha
    by_cases h : i < 2
    · have h10 : 10^i % (4*q) ≤ 10 :=
        (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 10) (show i ≤ 1 by omega))
      have lb := (Nat.le_div_iff_mul_le (by omega : 0 < 4*q)).mp hi.ge
      have := Nat.mul_le_mul_left (10^n) h10
      rcases two with two|⟨pos,large⟩ <;> nlinarith
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [pow_add, show 10^2 = 4*5^2 by decide, mul_assoc 4, Nat.mul_mod_mul_left,
      mul_left_comm, Nat.mul_div_mul_left _ _ (by decide : 0 < 4)] at hi
    refine ⟨j+l,?_⟩
    unfold f
    rw [pow_add, show 10^j*10^l % q = 5^2*10^l % q from hj.mul_right _]
    exact hi
  have zero : f 0 = 0 := by
    unfold f
    rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < q), mul_one,Nat.div_eq_of_lt (by omega)]
  have sub : Finset.range (10^n) ⊆ insert 1 ((Finset.range D).image f) := by
    intro a ha
    by_cases h : a = 1
    · simp [h]
    apply Finset.mem_insert_of_mem
    have ex : ∃ i, f i = a := by
      by_cases z : a = 0
      · exact ⟨0,by rw [zero,z]⟩
      exact tail a (Finset.mem_range.mp ha) (Or.inl (by omega))
    obtain ⟨i,rfl⟩ := ex
    refine Finset.mem_image.mpr ⟨i%D,Finset.mem_range.mpr (Nat.mod_lt _ dp),?_⟩
    unfold f D
    rw [← rem_pow,pow_mod_orderOf,rem_pow]
  have count := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have size := Finset.card_image_le (f:=f) (s:=Finset.range D)
  rw [Finset.card_range] at count size
  have := Nat.totient_lt q (by omega)
  obtain ⟨l,hl⟩ := square_hit hq co idx (co.of_dvd_left (by decide : 2 ∣ 10))
  intro a ha
  by_cases z : a = 0
  · exact ⟨0,zero.trans z.symm⟩
  by_cases o : a = 1
  · subst a
    by_cases edge : q+1 = 2*10^n
    · have h : 10^(l+n) % q = 2 := by
        rw [pow_add, show 10^l*10^n % q = 2^2*10^n % q from hl.mul_right _,
          show 2^2*10^n = 2+2*q by omega, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : 2 < q)]
      exact ⟨l+n,by rw [h]; apply Nat.div_eq_of_lt_le <;> omega⟩
    have odd := odd_of_coprime co
    obtain ⟨v,hv⟩ := odd
    by_cases large : 10*10^n < 4*q
    · exact tail 1 ha (Or.inr ⟨by decide,large⟩)
    refine ⟨l,?_⟩
    rw [show 10^l % q = 4 from Eq.trans hl (Nat.mod_eq_of_lt (by omega : 2^2 < q))]
    apply Nat.div_eq_of_lt_le <;> omega
  exact tail a ha (Or.inl (by omega))

/-- For index two, the shifted orbits of 1/(5q) and 1/(2q) coincide:
multiplication by 25 is a power of ten and 2·25 = 5·10. -/
theorem remove_five {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q) (co : Nat.Coprime 10 q)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (5*q)) : Covers n (2*q) := by
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have low := last_gap (by omega) (by omega) cover (by decide : 5 ∣ 10) (dvd_mul_right 5 q)
  obtain ⟨j,hj⟩ := square_hit hq co idx (co.of_dvd_left (by decide : 5 ∣ 10))
  let D := orderOf (10 : ZMod q)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have cycle : 10^D ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [D,pow_orderOf_eq_one]
  intro a ha
  obtain ⟨i,hi⟩ := cover a ha
  cases i with
  | zero =>
    rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < 5*q),mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < 5*q)] at hi
    exact ⟨0,by rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < 2*q),mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < 2*q),hi]⟩
  | succ i =>
    rw [pow_succ',show 10 * 10^i = 5*(2*10^i) by ring, Nat.mul_mod_mul_left,
      mul_left_comm,Nat.mul_div_mul_left _ _ (by decide : 0 < 5)] at hi
    let t := i+D*(j+1)-j
    have sum : j+t = i+D*(j+1) := by
      have := Nat.mul_le_mul_right (j+1) (show 1 ≤ D by omega)
      unfold t
      omega
    have r : 5*10^(t+1) ≡ 2*10^i [MOD q] := by
      calc
        5*10^(t+1) = 2*(5^2*10^t) := by rw [pow_succ]; ring
        _ ≡ 2*(10^j*10^t) [MOD q] := (hj.symm.mul_right _).mul_left _
        _ = 2*(10^i*(10^D)^(j+1)) := by rw [← pow_add,sum,pow_add,pow_mul]
        _ ≡ 2*10^i [MOD q] := by simpa using ((cycle.pow (j+1)).mul_left (10^i)).mul_left 2
    refine ⟨(t+1)+1,?_⟩
    rw [pow_succ',show 10 * 10^(t+1) = 2*(5*10^(t+1)) by ring, Nat.mul_mod_mul_left,
      mul_left_comm,Nat.mul_div_mul_left _ _ (by decide : 0 < 2),
      show 5*10^(t+1)%q = 2*10^i%q from r,hi]

theorem two_period {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (cover : Covers n (2*q)) :
    10^n ≤ orderOf (10 : ZMod q) + 1 := by
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have low := last_gap (by omega) (by omega) cover (by decide : 2 ∣ 10) (dvd_mul_right 2 q)
  have ex := tail (by omega) low cover
  let D := orderOf (10 : ZMod q)
  let _ : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  have dp : 0 < D := by
    have e : D = orderOf u := by simpa [u,D] using (orderOf_units (y:=u))
    rw [e]
    exact orderOf_pos u
  let f := fun i : ℕ => 10^n * ((5*10^i) % q) / q
  have sub : Finset.Ico 1 (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp ha
    obtain ⟨i,rfl⟩ := ex a lt pos
    refine Finset.mem_image.mpr ⟨i%D, Finset.mem_range.mpr (Nat.mod_lt _ dp), ?_⟩
    have e : 10^(i%D) % q = 10^i % q := by
      unfold D
      rw [← rem_pow,pow_mod_orderOf,rem_pow]
    unfold f
    rw [Nat.mul_mod 5,e,← Nat.mul_mod]
  have b := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Ico, Finset.card_range] at b
  unfold D at b
  omega

/-- Only powers of two can remain in the decimal part of a least cover.
A factor four requires index three, and a factor two needs index 2 to 6. -/
theorem least_decimal_part {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 14*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    ∃ d q m : ℕ, k = d*q ∧ Nat.Coprime 10 q ∧
      m * orderOf (10 : ZMod q) = q.totient ∧
      ((d = 1 ∧ 1 ≤ m ∧ m ≤ 13) ∨ (d = 2 ∧ 2 ≤ m ∧ m ≤ 6) ∨ (d = 4 ∧ m = 3)) := by
  obtain ⟨d,q,m,rfl,hd,co,pm,bm,om,proper⟩ := least_split hn hk small cover least
  have pq : 0 < q := Nat.pos_of_mul_pos_left hk
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  refine ⟨d,q,m,rfl,co,om,?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · rw [one_mul] at cover small
    obtain ⟨j,hj,bj,ej,_⟩ := (local_criterion pq small co).mp cover
    have eq := Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ om) (Nat.totient_pos.mpr pq)) (om.trans ej.symm)
    omega
  · have lower := two_period hn pq co cover
    have phi := Nat.totient_le q
    by_cases h : m = 7
    · subst m
      have even := (Nat.totient_even (show 2 < q by omega)).two_dvd
      have en : 2 ∣ 10^n := dvd_pow (by decide : 2 ∣ 10) (by omega)
      omega
    omega
  · by_cases h : m = 2
    · subst m
      have := least q pq (remove_four hn pq co om cover)
      omega
    omega
  · have h : m = 2 := by omega
    subst m
    have := least (2*q) (by omega) (remove_five hn pq co om cover)
    omega


private theorem window {N q t b y K X L A B M : ℕ} (big : M ≤ N) (lo : L*N < q*A)
    (hi : B*q < K*N) (cop : q.Coprime t) (ht : 0 < t) (dv : t ∣ N)
    (room : (b+1)*t ≤ M) (hy : y < t) (nz : 0 < y ∨ 0 < b)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((X*10^i)%q)/q = a) :
    ∃ s : ℕ, L*t*b < s*A ∧ B*s < K*t*(b+1) ∧ s%t = y ∧
      ∃ i : ℕ, s ≡ t*(X*10^i) [MOD q] := by
  have pq : 0 < q := Nat.pos_of_mul_pos_right (by omega : 0 < q*A)
  have pa : 0 < A := Nat.pos_of_mul_pos_left (by omega : 0 < q*A)
  let _ : NeZero t := ⟨by omega⟩
  let z := ((q : ZMod t)⁻¹ * (-(y : ZMod t))).val
  have zt : z < t := ZMod.val_lt _
  have inv : (q : ZMod t)⁻¹ * q = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul cop
  have ze : (q : ZMod t)*z = -(y : ZMod t) := by
    unfold z
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (q : ZMod t), inv, one_mul]
  obtain ⟨l,hl⟩ := dv
  have bl : b < l := by
    by_contra! h
    have := Nat.mul_le_mul_right t h
    nlinarith
  have bound : z*l+b < N := by
    have := Nat.mul_le_mul_right l (show z+1 ≤ t by omega)
    nlinarith
  have positive : 0 < z*l+b := by
    by_contra! h
    have hz : z = 0 := by nlinarith
    rw [hz,Nat.cast_zero,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at ze
    have := congrArg ZMod.val ze
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hy,ZMod.val_zero] at this
    omega
  obtain ⟨i,e⟩ := tail _ bound positive
  let r := (X*10^i)%q
  have left : (z*l+b)*q ≤ N*r := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp e.ge
  have right : N*r < (z*l+b+1)*q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_of_le e.le)
  have kle := Nat.mul_le_mul_left t left
  have klt := (Nat.mul_lt_mul_left ht).mpr right
  have base : z*q ≤ t*r := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
    rw [hl] at kle ⊢
    linarith only [kle, Nat.zero_le (t*b*q)]
  let s := t*r-z*q
  have es : s + z*q = t*r := Nat.sub_add_cancel base
  have ls : t*b*q ≤ N*s := by
    rw [hl] at kle ⊢
    linarith only [kle, congrArg (fun x => t*l*x) es]
  have us : N*s < t*(b+1)*q := by
    rw [hl] at klt ⊢
    nlinarith [congrArg (fun x => t*l*x) es]
  have sy : s%t = y := by
    have he := congrArg (fun x : ℕ => (x : ZMod t)) es
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,mul_comm (z : ZMod t),ze] at he
    have ee : (s : ZMod t) = y := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using he)
    exact Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp ee) (Nat.mod_eq_of_lt hy)
  refine ⟨s,?_,?_,sy,i,?_⟩
  · rcases Nat.eq_zero_or_pos b with h|h
    · subst b
      simp only [mul_zero]
      exact Nat.mul_pos (by by_contra! h; simp [show s=0 by omega] at sy; omega) pa
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    linarith only [Nat.mul_le_mul_left A ls, Nat.mul_lt_mul_of_pos_left lo (Nat.mul_pos ht h)]
  · apply Nat.lt_of_mul_lt_mul_left (a:=N)
    linarith only [Nat.mul_le_mul_left B us.le, Nat.mul_lt_mul_of_pos_left hi (Nat.mul_pos ht (Nat.succ_pos b))]
  · have eq : s ≡ t*r [MOD q] := by
      rw [← es]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
    exact eq.trans ((Nat.mod_modEq _ _).mul_left t)

theorem color_exists {q d : ℕ} (prime : Nat.Prime d) (size : d=2 ∨ d=3) (hq : 0 < q) (co : Nat.Coprime 10 q)
    (idx : d * orderOf (10 : ZMod q) = q.totient)
    (miss : ¬ ∃ i : ℕ, 10^i ≡ 2 [MOD q]) :
    ∃ C : ℕ → ℕ, (∀ a, C a < d) ∧ C 1 = 0 ∧ C 2 = 1 ∧ C 5 = d-1 ∧
      (∀ a b : ℕ, (a*b).Coprime q → C (a*b) = (C a+C b)%d) ∧
      ∀ t s i : ℕ, t.Coprime q → s ≡ t*(25*10^i) [MOD q] →
        s.Coprime q ∧ C s = (C t+(d-2))%d := by
  let _ : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let H := Subgroup.zpowers u
  have card : H.index * orderOf (10 : ZMod q) = q.totient := by
    have h := H.index_mul_card
    unfold H at *
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ← orderOf_units] at h
    simpa [u] using h
  have pos := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have he : Nat.card ((ZMod q)ˣ ⧸ H) = d :=
    Nat.eq_of_mul_eq_mul_right pos (card.trans idx.symm)
  let v : ℕ → (ZMod q)ˣ := fun a => if h : a.Coprime q then ZMod.unitOfCoprime a h else 1
  let g : ℕ → ((ZMod q)ˣ ⧸ H) := fun a => QuotientGroup.mk (v a)
  have c2 := co.of_dvd_left (by decide : 2 ∣ 10)
  have c5 := co.of_dvd_left (by decide : 5 ∣ 10)
  have ne : g 2 ≠ 1 := by
    intro e
    have mem : v 2 ∈ H := (QuotientGroup.eq_one_iff _).mp e
    obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr mem
    change u^i = v 2 at hi
    apply miss
    refine ⟨i,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    simp only [v,dif_pos c2] at hi
    simpa [u] using congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) hi
  have ord : orderOf (g 2) = d := by
    let _ : Fact (Nat.Prime d) := ⟨prime⟩
    apply orderOf_eq_prime _ ne
    rw [← he]
    exact pow_card_eq_one'
  let f : Fin d → ((ZMod q)ˣ ⧸ H) := fun i => (g 2)^i.val
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, he]
    refine ⟨?_,rfl⟩
    intro i j h
    exact Fin.ext (pow_injOn_Iio_orderOf (x:=g 2) (ord.symm ▸ i.isLt) (ord.symm ▸ j.isLt) h)
  choose L hL using fun a => bij.surjective (g a)
  let C := fun a => (L a).val
  have val (a : ℕ) {b : ℕ} (hb : b < d) (e : g a = g 2 ^ b) : C a = b :=
    congrArg Fin.val (bij.injective (show f (L a) = f ⟨b,hb⟩ from (hL a).trans e))
  have cm (a b : ℕ) (h : (a*b).Coprime q) : C (a*b) = (C a+C b)%d := by
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h
    apply val _ (Nat.mod_lt _ prime.pos)
    have ev : v (a*b) = v a * v b := by
      apply Units.ext
      simp only [v,dif_pos h,dif_pos ha,dif_pos hb,ZMod.coe_unitOfCoprime,Units.val_mul,Nat.cast_mul]
    have em : g (a*b) = g a * g b := by unfold g; rw [ev,QuotientGroup.mk_mul]
    rw [em, ← ord, pow_mod_orderOf, pow_add]
    exact congrArg₂ (· * ·) (hL a).symm (hL b).symm
  have one : C 1 = 0 := by
    apply val _ prime.pos
    have h : v 1 = 1 := by apply Units.ext; simp [v]
    unfold g
    rw [h, QuotientGroup.mk_one,pow_zero]
  have two := val 2 prime.one_lt (pow_one _).symm
  have ten (i : ℕ) : C (10^i) = 0 := by
    apply val _ prime.pos
    rw [pow_zero]
    apply (QuotientGroup.eq_one_iff _).mpr
    refine mem_powers_iff_mem_zpowers.mp ⟨i,?_⟩
    change u^i = v (10^i)
    apply Units.ext
    simp only [v,dif_pos (co.pow_left i)]
    simp [u]
  have five : C 5 = d-1 := by
    have h := cm 2 5 co
    have z := ten 1
    norm_num at h z
    have : C 5 < d := (L 5).isLt
    rcases size with rfl|rfl <;> omega
  refine ⟨C,fun a => (L a).isLt,one,two,five,cm,?_⟩
  intro t s i ht hs
  have c25 : Nat.Coprime 25 q := c5.mul_left c5
  have ci := co.pow_left i
  have cr := ht.mul_left (c25.mul_left ci)
  have cs : s.Coprime q := by
    rw [← cop_mod, show s%q = _ from hs, cop_mod]
    exact cr
  have ev : v s = v (t*(25*10^i)) := by
    apply Units.ext
    simp only [v,dif_pos cs,dif_pos cr,ZMod.coe_unitOfCoprime]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs
  have hc : C s = C (t*(25*10^i)) := by
    apply val _ (L _).isLt
    exact (show g s = g (t*(25*10^i)) from congrArg QuotientGroup.mk ev).trans (hL _).symm
  have h25 := cm 5 5 c25
  have h25 : C 25 = d-2 := by rw [show 25=5*5 by decide,h25,five]; rcases size with rfl|rfl <;> decide
  exact ⟨cs,by rw [hc, cm _ _ cr, cm _ _ (c25.mul_left ci),ten,h25,add_zero,Nat.add_mod_mod]⟩

set_option maxHeartbeats 3000000 in
private theorem incompatible (C : ℕ → ℕ) (bound : ∀ a, C a < 3)
    (h0 : ((1 + 1) % 3) = 1 ∨ 2 = 1 ∨ ((1 + C 3) % 3) = 1)
    (h1 : C 7 = 1 ∨ ((1 + ((1 + 1) % 3)) % 3) = 1 ∨ ((C 3 + C 3) % 3) = 1 ∨ ((1 + 2) % 3) = 1)
    (h2 : C 7 = 2 ∨ ((C 3 + C 3) % 3) = 2 ∨ C 11 = 2 ∨ C 13 = 2)
    (h3 : ((1 + 2) % 3) = 1 ∨ C 11 = 1 ∨ ((1 + ((1 + C 3) % 3)) % 3) = 1 ∨ C 13 = 1)
    (h4 : 1 = 0 ∨ C 7 = 0 ∨ ((1 + ((1 + C 3) % 3)) % 3) = 0 ∨ C 17 = 0)
    (h5 : ((C 3 + C 3) % 3) = 1 ∨ C 19 = 1 ∨ C 29 = 1)
    (h6 : ((2 + 2) % 3) = 2 ∨ ((C 3 + ((C 3 + C 3) % 3)) % 3) = 2 ∨ C 29 = 2 ∨ C 31 = 2 ∨ ((C 3 + C 11) % 3) = 2)
    (h7 : ((2 + 2) % 3) = 0 ∨ C 29 = 0 ∨ ((C 3 + C 11) % 3) = 0 ∨ C 37 = 0 ∨ C 41 = 0)
    (h8 : ((1 + C 17) % 3) = 0 ∨ ((C 3 + C 13) % 3) = 0 ∨ ((1 + ((1 + C 11) % 3)) % 3) = 0 ∨ ((C 7 + C 7) % 3) = 0)
    (h9 : C 17 = 2 ∨ C 37 = 2 ∨ ((C 3 + C 19) % 3) = 2)
    (h10 : 0 = 2 ∨ ((C 3 + C 7) % 3) = 2 ∨ C 41 = 2 ∨ C 61 = 2)
    (h11 : C 31 = 1 ∨ C 41 = 1 ∨ ((C 3 + C 17) % 3) = 1 ∨ C 61 = 1)
    (h12 : 0 = 2 ∨ ((1 + C 13) % 3) = 2 ∨ ((C 3 + C 17) % 3) = 2 ∨ ((1 + ((1 + C 19) % 3)) % 3) = 2) : False := by
  have b3 := bound 3
  have b11 := bound 11
  have b19 := bound 19
  have e3 : C 3 = 0 := by clear * - h0 b3; omega
  have e7 : C 7 = 1 := by clear * - h1 e3; omega
  have e17 : C 17 = 0 := by clear * - h4 e3 e7; omega
  have e11 : C 11 = 1 := by clear * - h2 h3 h8 e3 e7 e17 b11; omega
  have e13 : C 13 = 2 := by clear * - h2 e3 e7 e11; omega
  have e19 : C 19 = 0 := by clear * - h12 e3 e13 e17 b19; omega
  have e29 : C 29 = 1 := by clear * - h5 e3 e19; omega
  have e31 : C 31 = 2 := by clear * - h6 e3 e11 e29; omega
  have e37 : C 37 = 2 := by clear * - h9 e3 e17 e19; omega
  have e41 : C 41 = 0 := by clear * - h7 e3 e11 e29 e37; omega
  have e61 : C 61 = 2 := by clear * - h10 e3 e7 e41; omega
  clear * - h11 e3 e17 e31 e41 e61
  omega

set_option maxHeartbeats 3000000 in
private theorem obstruction {N q : ℕ} (big : 100 ≤ N) (lo : 3*N < q)
    (hi : 2*q < 7*N) (co : Nat.Coprime 10 q) (hundred : 100 ∣ N)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((25*10^i)%q)/q = a)
    (idx : 3 * orderOf (10 : ZMod q) = q.totient)
    (miss : ¬ ∃ i : ℕ, 10^i ≡ 2 [MOD q]) : False := by
  obtain ⟨C,bound,one,two,five,mul,hit⟩ := color_exists (d:=3) (by decide) (by decide) (by omega) co idx miss
  have cop (t : ℕ) (dv : t ∣ 100) : t.Coprime q := (co.pow_left 2).of_dvd_left dv
  have win (t b y : ℕ) (dv : t ∣ 100) (ht : 0 < t) (room : (b+1)*t ≤ 100)
      (hy : y < t) (nz : 0 < y ∨ 0 < b) :=
    window (A:=1) (B:=2) (L:=3) big (by simpa using lo) hi (cop t dv).symm ht (dv.trans hundred) room hy nz tail
  have same (a : ℕ) : a.Coprime q → C a = C a := fun _ => rfl
  have c1 : Nat.Coprime 1 q → C 1 = 0 := fun _ => one
  have c2 : Nat.Coprime 2 q → C 2 = 1 := fun _ => two
  have c5 : Nat.Coprime 5 q → C 5 = 2 := fun _ => five
  have prodC (a b : ℕ) {u v : ℕ} (ca : a.Coprime q → C a = u) (cb : b.Coprime q → C b = v)
      (h : (a*b).Coprime q) : C (a*b) = (u+v)%3 := by
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h
    rw [mul a b h,ca ha,cb hb]
  apply incompatible C bound
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 1 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [c1 ct])
    have cases : s = 4 ∨ s = 5 ∨ s = 6 := by omega
    rcases cases with rfl|rfl|rfl
    · left; exact ((prodC 2 2 c2 c2) cs).symm.trans e
    · right; left; exact (c5 cs).symm.trans e
    · right; right; exact ((prodC 2 3 c2 (same 3)) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 1 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [c1 ct])
    have cases : s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 7) cs).symm.trans e
    · right; left; exact ((prodC 2 4 c2 (prodC 2 2 c2 c2)) cs).symm.trans e
    · right; right; left; exact ((prodC 3 3 (same 3) (same 3)) cs).symm.trans e
    · right; right; right; exact ((prodC 2 5 c2 c5) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 2 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [c2 ct])
    have cases : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 7) cs).symm.trans e
    · right; left; exact ((prodC 3 3 (same 3) (same 3)) cs).symm.trans e
    · right; right; left; exact ((same 11) cs).symm.trans e
    · right; right; right; exact ((same 13) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 1 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [c1 ct])
    have cases : s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((prodC 2 5 c2 c5) cs).symm.trans e
    · right; left; exact ((same 11) cs).symm.trans e
    · right; right; left; exact ((prodC 2 6 c2 (prodC 2 3 c2 (same 3))) cs).symm.trans e
    · right; right; right; exact ((same 13) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 5 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 0 := hs.trans (by rw [c5 ct])
    have cases : s = 2 ∨ s = 7 ∨ s = 12 ∨ s = 17 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact (c2 cs).symm.trans e
    · right; left; exact ((same 7) cs).symm.trans e
    · right; right; left; exact ((prodC 2 6 c2 (prodC 2 3 c2 (same 3))) cs).symm.trans e
    · right; right; right; exact ((same 17) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 10 0 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 10 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [(prodC 2 5 c2 c5) ct])
    have cases : s = 9 ∨ s = 19 ∨ s = 29 := by omega
    rcases cases with rfl|rfl|rfl
    · left; exact ((prodC 3 3 (same 3) (same 3)) cs).symm.trans e
    · right; left; exact ((same 19) cs).symm.trans e
    · right; right; exact ((same 29) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 2 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [c2 ct])
    have cases : s = 25 ∨ s = 27 ∨ s = 29 ∨ s = 31 ∨ s = 33 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · left; exact ((prodC 5 5 c5 c5) cs).symm.trans e
    · right; left; exact ((prodC 3 9 (same 3) (prodC 3 3 (same 3) (same 3))) cs).symm.trans e
    · right; right; left; exact ((same 29) cs).symm.trans e
    · right; right; right; left; exact ((same 31) cs).symm.trans e
    · right; right; right; right; exact ((prodC 3 11 (same 3) (same 11)) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 4 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 0 := hs.trans (by rw [(prodC 2 2 c2 c2) ct])
    have cases : s = 25 ∨ s = 29 ∨ s = 33 ∨ s = 37 ∨ s = 41 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · left; exact ((prodC 5 5 c5 c5) cs).symm.trans e
    · right; left; exact ((same 29) cs).symm.trans e
    · right; right; left; exact ((prodC 3 11 (same 3) (same 11)) cs).symm.trans e
    · right; right; right; left; exact ((same 37) cs).symm.trans e
    · right; right; right; right; exact ((same 41) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 5 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 0 := hs.trans (by rw [c5 ct])
    have cases : s = 34 ∨ s = 39 ∨ s = 44 ∨ s = 49 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((prodC 2 17 c2 (same 17)) cs).symm.trans e
    · right; left; exact ((prodC 3 13 (same 3) (same 13)) cs).symm.trans e
    · right; right; left; exact ((prodC 2 22 c2 (prodC 2 11 c2 (same 11))) cs).symm.trans e
    · right; right; right; exact ((prodC 7 7 (same 7) (same 7)) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 20 0 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 20 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [(prodC 2 10 c2 (prodC 2 5 c2 c5)) ct])
    have cases : s = 17 ∨ s = 37 ∨ s = 57 := by omega
    rcases cases with rfl|rfl|rfl
    · left; exact ((same 17) cs).symm.trans e
    · right; left; exact ((same 37) cs).symm.trans e
    · right; right; exact ((prodC 3 19 (same 3) (same 19)) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 20 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 20 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [(prodC 2 10 c2 (prodC 2 5 c2 c5)) ct])
    have cases : s = 1 ∨ s = 21 ∨ s = 41 ∨ s = 61 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact (c1 cs).symm.trans e
    · right; left; exact ((prodC 3 7 (same 3) (same 7)) cs).symm.trans e
    · right; right; left; exact ((same 41) cs).symm.trans e
    · right; right; right; exact ((same 61) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 10 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 10 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [(prodC 2 5 c2 c5) ct])
    have cases : s = 31 ∨ s = 41 ∨ s = 51 ∨ s = 61 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 31) cs).symm.trans e
    · right; left; exact ((same 41) cs).symm.trans e
    · right; right; left; exact ((prodC 3 17 (same 3) (same 17)) cs).symm.trans e
    · right; right; right; exact ((same 61) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 25 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 25 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [(prodC 5 5 c5 c5) ct])
    have cases : s = 1 ∨ s = 26 ∨ s = 51 ∨ s = 76 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact (c1 cs).symm.trans e
    · right; left; exact ((prodC 2 13 c2 (same 13)) cs).symm.trans e
    · right; right; left; exact ((prodC 3 17 (same 3) (same 17)) cs).symm.trans e
    · right; right; right; exact ((prodC 2 38 c2 (prodC 2 19 c2 (same 19))) cs).symm.trans e

/-- The remaining index-three case for the factor four. The upper bound
on 4q forces the block width q/N below 7/2. -/
theorem remove_four_three {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : 4*q < 14*10^n)
    (idx : 3 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (4*q)) : Covers n q := by
  let D := orderOf (10 : ZMod q)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have red (i : ℕ) : 10^(i%D) % q = 10^i % q := by
    unfold D
    rw [← rem_pow,pow_mod_orderOf,rem_pow]
  have low := prefix_count (by decide : 0 < 4) (by decide : 10^4 = 4*2500) cover
    (fun j => 10^n*(2500*10^j % q)/q) D (by
      intro i
      refine ⟨i%D,Nat.mod_lt _ dp,?_⟩
      rw [Nat.mul_mod 2500,red,← Nat.mul_mod])
  have phi := Nat.totient_le q
  change 3*D = _ at idx
  have tail : ∀ a < 10^n, 0 < a → ∃ i : ℕ, 10^n*((25*10^i)%q)/q = a := by
    intro a ha pos
    obtain ⟨i,hi⟩ := cover a ha
    by_cases h : i < 2
    · have h10 : 10^i % (4*q) ≤ 10 :=
        (Nat.mod_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 10) (show i ≤ 1 by omega))
      have := Nat.mul_le_mul_left (10^n) h10
      rw [Nat.div_eq_of_lt (by nlinarith : 10^n*(10^i%(4*q)) < 4*q)] at hi
      omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    rw [pow_add, show 10^2 = 4*25 by decide, mul_assoc 4, Nat.mul_mod_mul_left,
      mul_left_comm, Nat.mul_div_mul_left _ _ (by decide : 0 < 4)] at hi
    exact ⟨l,hi⟩
  let f := fun i : ℕ => 10^n*((25*10^i)%q)/q
  have sub : Finset.Ico 1 (10^n) ⊆ (Finset.range D).image f := by
    intro a ha
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp ha
    obtain ⟨i,rfl⟩ := tail a lt pos
    refine Finset.mem_image.mpr ⟨i%D, Finset.mem_range.mpr (Nat.mod_lt _ dp), ?_⟩
    unfold f
    rw [Nat.mul_mod 25,red,← Nat.mul_mod]
  have b := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Ico, Finset.card_range] at b
  have even := (Nat.totient_even (show 2 < q by omega)).two_dvd
  have en : 2 ∣ 10^n := dvd_pow (by decide : 2 ∣ 10) (by omega)
  have upper := Nat.totient_lt q (by omega)
  have lo : 3*10^n < q := by omega
  have two : ∃ j : ℕ, 10^j ≡ 2 [MOD q] := by
    by_contra miss
    exact obstruction big lo (by omega) co (pow_dvd_pow 10 hn) tail idx miss
  obtain ⟨j,hj⟩ := two
  have cycle : 10^D ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [D,pow_orderOf_eq_one]
  let t := D*(j+1)-j
  have sum : j+t = D*(j+1) := by
    have := Nat.mul_le_mul_right (j+1) (show 1 ≤ D by omega)
    unfold t
    omega
  have five : 10^(t+1) ≡ 5 [MOD q] := by
    calc
      10^(t+1) = 2*10^t*5 := by rw [pow_succ]; ring
      _ ≡ 10^j*10^t*5 [MOD q] := (hj.symm.mul_right _).mul_right _
      _ ≡ 5 [MOD q] := by
        rw [← pow_add,sum,pow_mul]
        simpa using (cycle.pow (j+1)).mul_right 5
  intro a ha
  by_cases z : a = 0
  · exact ⟨0,by rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < q),mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < q),z]⟩
  obtain ⟨i,hi⟩ := tail a ha (by omega)
  refine ⟨(t+1)*2+i,?_⟩
  rw [pow_add,pow_mul,show (10^(t+1))^2*10^i % q = 25*10^i % q from
    (five.pow 2).mul_right _,hi]

/-- For at least two digits, every least cover below 14N is either
coprime to ten or twice a number coprime to ten. -/
theorem least_no_four {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 14*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k ∨ ∃ q m : ℕ, k = 2*q ∧ Nat.Coprime 10 q ∧
      2 ≤ m ∧ m ≤ 6 ∧ m * orderOf (10 : ZMod q) = q.totient := by
  obtain ⟨d,q,m,rfl,co,idx,hd⟩ := least_decimal_part hn hk small cover least
  rcases hd with ⟨rfl,_⟩|⟨rfl,low,high⟩|⟨rfl,rfl⟩
  · exact Or.inl (by simpa using co)
  · exact Or.inr ⟨q,m,rfl,co,low,high,idx⟩
  have pq : 0 < q := by omega
  have := least q pq (remove_four_three hn pq co small idx cover)
  omega

set_option maxHeartbeats 3000000 in
private theorem incompatibleFive (C : ℕ → ℕ) (bound : ∀ a, C a < 3)
    (last : (C 3+C 3)%3 = 1)
    (h0 : C 7 = 2 ∨ ((1 + ((1 + 1) % 3)) % 3) = 2 ∨ ((C 3 + C 3) % 3) = 2 ∨ ((1 + 2) % 3) = 2 ∨ C 11 = 2)
    (h1 : C 7 = 0 ∨ ((C 3 + C 3) % 3) = 0 ∨ C 11 = 0 ∨ C 13 = 0 ∨ ((C 3 + 2) % 3) = 0)
    (h2 : ((1 + 2) % 3) = 2 ∨ C 11 = 2 ∨ ((1 + ((1 + C 3) % 3)) % 3) = 2 ∨ C 13 = 2 ∨ ((1 + C 7) % 3) = 2 ∨ ((C 3 + 2) % 3) = 2)
    (h3 : C 3 = 1 ∨ ((1 + ((1 + 1) % 3)) % 3) = 1 ∨ C 13 = 1 ∨ ((1 + ((C 3 + C 3) % 3)) % 3) = 1)
    (h4 : C 7 = 2 ∨ C 17 = 2 ∨ ((C 3 + ((C 3 + C 3) % 3)) % 3) = 2 ∨ C 37 = 2)
    (h5 : C 17 = 1 ∨ ((1 + C 11) % 3) = 1 ∨ ((C 3 + ((C 3 + C 3) % 3)) % 3) = 1 ∨ ((1 + ((1 + ((1 + ((1 + 1) % 3)) % 3)) % 3)) % 3) = 1 ∨ C 37 = 1)
    (h6 : C 17 = 0 ∨ C 37 = 0 ∨ ((C 3 + C 19) % 3) = 0 ∨ ((C 7 + C 11) % 3) = 0)
    (h7 : C 13 = 0 ∨ ((1 + C 19) % 3) = 0 ∨ ((C 3 + ((C 3 + C 7) % 3)) % 3) = 0 ∨ ((1 + ((1 + ((1 + C 11) % 3)) % 3)) % 3) = 0) : False := by
  have b3 := bound 3
  have b7 := bound 7
  have b11 := bound 11
  have b13 := bound 13
  have b19 := bound 19
  have e3 : C 3 = 2 := by clear * - last b3; omega
  have e13 : C 13 = 1 := by clear * - h3 e3; omega
  have e11 : C 11 = 2 := by clear * - h0 h1 h2 e3 e13 b7 b11; omega
  have e7 : C 7 = 0 := by clear * - h1 e11 e3 e13; omega
  have e19 : C 19 = 2 := by clear * - h7 e13 e11 b19 e3 e7; omega
  clear * - e3 e7 e11 e19 h4 h5 h6
  omega

set_option maxHeartbeats 3000000 in
private theorem obstructionFive {N q : ℕ} (big : 100 ≤ N) (lo : 3*N < q)
    (hi : 2*q < 8*N) (co : Nat.Coprime 10 q) (hundred : 100 ∣ N)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a)
    (idx : 3 * orderOf (10 : ZMod q) = q.totient)
    (miss : ¬ ∃ i : ℕ, 10^i ≡ 2 [MOD q]) : False := by
  obtain ⟨C,bound,one,two,five,mul,hit25⟩ := color_exists (d:=3) (by decide) (by decide) (by omega) co idx miss
  have cop (t : ℕ) (dv : t ∣ 100) : t.Coprime q := (co.pow_left 2).of_dvd_left dv
  have win (t b y : ℕ) (dv : t ∣ 100) (ht : 0 < t) (room : (b+1)*t ≤ 100)
      (hy : y < t) (nz : 0 < y ∨ 0 < b) :=
    window (A:=1) (B:=2) (L:=3) big (by simpa using lo) hi (cop t dv).symm ht (dv.trans hundred) room hy nz tail
  have hit (t s i : ℕ) (ct : t.Coprime q) (e : s ≡ t*(5*10^i) [MOD q]) :
      s.Coprime q ∧ C s = (C t+2)%3 := by
    have eq : s*5 ≡ t*(25*10^i) [MOD q] := by
      convert e.mul_right 5 using 1
      ring
    obtain ⟨cs,he⟩ := hit25 _ _ _ ct eq
    rw [mul _ _ cs,five] at he
    have := bound s
    exact ⟨(Nat.coprime_mul_iff_left.mp cs).1,by omega⟩
  have last : (C 3 + C 3)%3 = 1 := by
    obtain ⟨i,e⟩ := tail (N-1) (by omega) (by omega)
    let r := (5*10^i)%q
    have hr : r < q := Nat.mod_lt _ (by omega)
    have h : (N-1)*q ≤ N*r := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp e.ge
    rw [Nat.sub_mul,one_mul] at h
    have gap : q ≤ r+3 := by
      by_contra! hq
      have := Nat.mul_le_mul_left N (show r+4 ≤ q by omega)
      have hle : N*q ≤ N*r+q := by omega
      nlinarith
    have eq : (q-r)^2 ≡ 1*(25*10^(2*i)) [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      have er : (r : ZMod q) = 5*10^i := by simp [r]
      rw [Nat.cast_pow,Nat.cast_sub hr.le,ZMod.natCast_self,zero_sub,er,
        mul_comm 2 i,pow_mul]
      push_cast
      ring
    obtain ⟨cs,hs⟩ := hit25 _ _ _ (Nat.coprime_one_left q) eq
    rw [one] at hs
    rcases (show q-r = 1 ∨ q-r = 2 ∨ q-r = 3 by omega) with z|z|z
    · rw [z] at hs; norm_num [one] at hs
    · rw [z,show 2^2 = 2*2 by decide,mul _ _ (by simpa [z,pow_two] using cs),two] at hs
      norm_num at hs
    · rw [z, pow_two] at hs cs
      exact (mul _ _ cs).symm.trans hs
  have same (a : ℕ) : a.Coprime q → C a = C a := fun _ => rfl
  have c1 : Nat.Coprime 1 q → C 1 = 0 := fun _ => one
  have c2 : Nat.Coprime 2 q → C 2 = 1 := fun _ => two
  have c5 : Nat.Coprime 5 q → C 5 = 2 := fun _ => five
  have prodC (a b : ℕ) {u v : ℕ} (ca : a.Coprime q → C a = u) (cb : b.Coprime q → C b = v)
      (h : (a*b).Coprime q) : C (a*b) = (u+v)%3 := by
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h
    rw [mul a b h,ca ha,cb hb]
  apply incompatibleFive C bound last
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 1 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [c1 ct])
    have cases : s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · left; exact ((same 7) cs).symm.trans e
    · right; left; exact ((prodC 2 4 c2 (prodC 2 2 c2 c2)) cs).symm.trans e
    · right; right; left; exact ((prodC 3 3 (same 3) (same 3)) cs).symm.trans e
    · right; right; right; left; exact ((prodC 2 5 c2 c5) cs).symm.trans e
    · right; right; right; right; exact ((same 11) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 2 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 0 := hs.trans (by rw [c2 ct])
    have cases : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · left; exact ((same 7) cs).symm.trans e
    · right; left; exact ((prodC 3 3 (same 3) (same 3)) cs).symm.trans e
    · right; right; left; exact ((same 11) cs).symm.trans e
    · right; right; right; left; exact ((same 13) cs).symm.trans e
    · right; right; right; right; exact ((prodC 3 5 (same 3) c5) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 1 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [c1 ct])
    have cases : s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · left; exact ((prodC 2 5 c2 c5) cs).symm.trans e
    · right; left; exact ((same 11) cs).symm.trans e
    · right; right; left; exact ((prodC 2 6 c2 (prodC 2 3 c2 (same 3))) cs).symm.trans e
    · right; right; right; left; exact ((same 13) cs).symm.trans e
    · right; right; right; right; left; exact ((prodC 2 7 c2 (same 7)) cs).symm.trans e
    · right; right; right; right; right; exact ((prodC 3 5 (same 3) c5) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 5 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 5 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [c5 ct])
    have cases : s = 3 ∨ s = 8 ∨ s = 13 ∨ s = 18 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 3) cs).symm.trans e
    · right; left; exact ((prodC 2 4 c2 (prodC 2 2 c2 c2)) cs).symm.trans e
    · right; right; left; exact ((same 13) cs).symm.trans e
    · right; right; right; exact ((prodC 2 9 c2 (prodC 3 3 (same 3) (same 3))) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 10 0 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 10 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 2 := hs.trans (by rw [(prodC 2 5 c2 c5) ct])
    have cases : s = 7 ∨ s = 17 ∨ s = 27 ∨ s = 37 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 7) cs).symm.trans e
    · right; left; exact ((same 17) cs).symm.trans e
    · right; right; left; exact ((prodC 3 9 (same 3) (prodC 3 3 (same 3) (same 3))) cs).symm.trans e
    · right; right; right; exact ((same 37) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 5 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 1 := hs.trans (by rw [c5 ct])
    have cases : s = 17 ∨ s = 22 ∨ s = 27 ∨ s = 32 ∨ s = 37 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · left; exact ((same 17) cs).symm.trans e
    · right; left; exact ((prodC 2 11 c2 (same 11)) cs).symm.trans e
    · right; right; left; exact ((prodC 3 9 (same 3) (prodC 3 3 (same 3) (same 3))) cs).symm.trans e
    · right; right; right; left; exact ((prodC 2 16 c2 (prodC 2 8 c2 (prodC 2 4 c2 (prodC 2 2 c2 c2)))) cs).symm.trans e
    · right; right; right; right; exact ((same 37) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 20 0 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 20 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 0 := hs.trans (by rw [(prodC 2 10 c2 (prodC 2 5 c2 c5)) ct])
    have cases : s = 17 ∨ s = 37 ∨ s = 57 ∨ s = 77 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 17) cs).symm.trans e
    · right; left; exact ((same 37) cs).symm.trans e
    · right; right; left; exact ((prodC 3 19 (same 3) (same 19)) cs).symm.trans e
    · right; right; right; exact ((prodC 7 11 (same 7) (same 11)) cs).symm.trans e
  · obtain ⟨s,lb,ub,rem,i,hi⟩ := win 25 0 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 25 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct hi
    have e : C s = 0 := hs.trans (by rw [(prodC 5 5 c5 c5) ct])
    have cases : s = 13 ∨ s = 38 ∨ s = 63 ∨ s = 88 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · left; exact ((same 13) cs).symm.trans e
    · right; left; exact ((prodC 2 19 c2 (same 19)) cs).symm.trans e
    · right; right; left; exact ((prodC 3 21 (same 3) (prodC 3 7 (same 3) (same 7))) cs).symm.trans e
    · right; right; right; exact ((prodC 2 44 c2 (prodC 2 22 c2 (prodC 2 11 c2 (same 11)))) cs).symm.trans e

theorem cover_of_two {n q : ℕ} (lo : 10^n < q) (hq : 1 < q)
    (dp : 0 < orderOf (10 : ZMod q))
    (tail : ∀ a < 10^n, 0 < a → ∃ i : ℕ, 10^n*((5*10^i)%q)/q = a)
    (two : ∃ j : ℕ, 10^j ≡ 2 [MOD q]) : Covers n q := by
  let D := orderOf (10 : ZMod q)
  change 0 < D at dp
  obtain ⟨j,hj⟩ := two
  have cycle : 10^D ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [D,pow_orderOf_eq_one]
  let t := D*(j+1)-j
  have sum : j+t = D*(j+1) := by
    have := Nat.mul_le_mul_right (j+1) (show 1 ≤ D by omega)
    unfold t
    omega
  have five : 10^(t+1) ≡ 5 [MOD q] := by
    calc
      10^(t+1) = 2*10^t*5 := by rw [pow_succ]; ring
      _ ≡ 10^j*10^t*5 [MOD q] := (hj.symm.mul_right _).mul_right _
      _ ≡ 5 [MOD q] := by
        rw [← pow_add,sum,pow_mul]
        simpa using (cycle.pow (j+1)).mul_right 5
  intro a ha
  by_cases z : a = 0
  · exact ⟨0,by rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < q),mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < q),z]⟩
  obtain ⟨i,hi⟩ := tail a ha (by omega)
  refine ⟨t+1+i,?_⟩
  rw [pow_add,show 10^(t+1)*10^i % q = 5*10^i % q from five.mul_right _,hi]

/-- For an index-three orbit below 4N, the shift by five adds no blocks. -/
theorem remove_two_three {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : q < 4*10^n)
    (idx : 3 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (2*q)) : Covers n q := by
  let D := orderOf (10 : ZMod q)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have low := last_gap (by omega) (by omega) cover (by decide : 2 ∣ 10) (dvd_mul_right 2 q)
  have tail := tail (by omega) low cover
  have count := two_period hn hq co cover
  have even := (Nat.totient_even (show 2 < q by omega)).two_dvd
  have en : 2 ∣ 10^n := dvd_pow (by decide : 2 ∣ 10) (by omega)
  have upper := Nat.totient_lt q (by omega)
  have lo : 3*10^n < q := by omega
  have two : ∃ j : ℕ, 10^j ≡ 2 [MOD q] := by
    by_contra miss
    exact obstructionFive big lo (by omega) co (pow_dvd_pow 10 hn) tail idx miss
  exact cover_of_two (by omega) (by omega) dp tail two


/-- Two blocks suffice in the index-two case below 5N. -/
theorem remove_two_two {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : 2*q < 5*10^n)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (2*q)) : Covers n q := by
  by_cases narrow : 2*q < 4*10^n
  · exact halve (by omega) hq narrow cover
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  obtain ⟨v,hv⟩ := odd_of_coprime co
  have lo : 2*10^n < q := by omega
  have h := tail (by omega) (by omega) cover
  have c5 := co.of_dvd_left (by decide : 5 ∣ 10)
  obtain ⟨x,hx⟩ := square_hit hq co idx (co.of_dvd_left (by decide : 2 ∣ 10))
  obtain ⟨y,hy⟩ := square_hit hq co idx c5
  obtain ⟨s,sl,su,_,i,si⟩ := window (A:=1) (B:=2) (t:=1) (b:=1) (y:=0) (L:=2) big (by simpa using lo) small
    (Nat.coprime_one_right q) (by decide) (one_dvd _) (by decide) (by decide) (by decide) h
  rw [one_mul] at si
  obtain ⟨r,rl,ru,rm,j,rj⟩ := window (A:=1) (B:=2) (t:=5) (b:=0) (y:=3) (L:=2) big (by simpa using lo) small
    c5.symm (by decide) (dvd_pow (by decide : 5 ∣ 10) (by omega))
    (by decide) (by decide) (by decide) h
  rw [← mul_assoc] at rj
  have rel : ∃ a b : ℕ, 5*10^a ≡ 10^b [MOD q] := by
    rcases (show s=4 ∨ s=3 by omega) with z|z
    · subst s; exact ⟨i,x,si.symm.trans hx.symm⟩
    subst s
    have e : r ≡ 10^(y+j) [MOD q] := by
      rw [pow_add]
      exact rj.trans (hy.symm.mul_right _)
    rcases (show r=3 ∨ r=8 by omega) with z|z
    · subst r; exact ⟨i,y+j,si.symm.trans e⟩
    subst r
    refine ⟨y+j,x+1,?_⟩
    rw [pow_succ]
    exact (e.symm.mul_left 5).trans (hx.symm.mul_right 10)
  obtain ⟨a,b,ab⟩ := rel
  let D := orderOf (10 : ZMod q)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have cycle : 10^D ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp [D,pow_orderOf_eq_one]
  let t := D*(a+1)-a
  have sum : a+t = D*(a+1) := by
    have := Nat.mul_le_mul_right (a+1) (show 1 ≤ D by omega)
    unfold t
    omega
  have five : 10^(b+t) ≡ 5 [MOD q] := by
    rw [pow_add]
    apply (ab.symm.mul_right _).trans
    rw [mul_assoc, ← pow_add,sum,pow_mul]
    simpa using (cycle.pow (a+1)).mul_left 5
  intro u hu
  by_cases z : u = 0
  · exact ⟨0,by rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < q),mul_one,
      Nat.div_eq_of_lt (by omega : 10^n < q),z]⟩
  obtain ⟨l,hl⟩ := h u hu (by omega)
  exact ⟨b+t+l,by rw [pow_add,show 10^(b+t)*10^l % q = 5*10^l % q from five.mul_right _,hl]⟩


/-- In particular, every least covering denominator below 5N is coprime to ten. -/
theorem least_coprime_five {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 5*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k := by
  rcases least_no_four hn hk (by omega) cover least with co|⟨q,m,rfl,co,hm,_,idx⟩
  · exact co
  have pq : 0 < q := by omega
  have count := two_period hn pq co cover
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have phi := Nat.totient_le q
  have two : m = 2 := by
    by_contra ne
    have := Nat.mul_le_mul_right (orderOf (10 : ZMod q)) (show 3 ≤ m by omega)
    omega
  subst m
  have := least q pq (remove_two_two hn pq co small idx cover)
  omega


private theorem signed_orbit {q : ℕ} (co : Nat.Coprime 10 q)
    (neg : ∃ j : ℕ, (10 : ZMod q)^j = -5) :
    ∃ i : ℕ, (10 : ZMod q)^i = -2 := by
  obtain ⟨j,hj⟩ := neg
  let u := ZMod.unitOfCoprime 10 co
  have inv : ∃ i : ℕ, u^i = (u^j)⁻¹ := by
    have mem : (u^j)⁻¹ ∈ Subgroup.zpowers u :=
      (Subgroup.zpowers u).inv_mem (mem_powers_iff_mem_zpowers.mp ⟨j,rfl⟩)
    exact mem_powers_iff_mem_zpowers.mpr mem
  obtain ⟨i,hi⟩ := inv
  have eq : (10 : ZMod q)^i * 10^j = 1 := by
    have h : u^i * u^j = 1 := by rw [hi, inv_mul_cancel]
    simpa [u] using congrArg (fun w : (ZMod q)ˣ => (w : ZMod q)) h
  rw [hj] at eq
  refine ⟨i+1,?_⟩
  rw [pow_succ]
  linear_combination -2 * eq

/-- A negative shift reverses the order of the blocks. The power giving
minus two recovers the last block, whose reflection would be zero. -/
theorem reflect_tail {n q : ℕ} (hn : 1 ≤ n) (co : Nat.Coprime 10 q)
    (large : 2*10^n < q) (cover : Covers n (2*q))
    (neg : ∃ j : ℕ, (10 : ZMod q)^j = -5) : Covers n q := by
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have pq : 0 < q := by omega
  let _ : NeZero q := ⟨by omega⟩
  have h := tail big (by omega) cover
  have last := signed_orbit co neg
  obtain ⟨j,hj⟩ := neg
  intro a ha
  have mirror (r i : ℕ) (hr : r < q) (pr : 0 < r)
      (b : 10^n*r/q = 10^n-1-a) (eq : (10 : ZMod q)^i = -(r : ZMod q)) :
      ∃ i : ℕ, 10^n*(10^i%q)/q = a := by
    let _ : NeZero (r : ZMod q) :=
      ⟨fun z => Nat.not_dvd_of_pos_of_lt pr hr ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
    refine ⟨i,?_⟩
    rw [← rem_pow,eq,ZMod.val_neg_of_ne_zero,ZMod.val_natCast,Nat.mod_eq_of_lt hr]
    exact reflect_block co hr pr ha b
  by_cases z : 10^n-1-a = 0
  · obtain ⟨i,hi⟩ := last
    exact mirror 2 i (by omega) (by decide)
      (by rw [z,mul_comm,Nat.div_eq_of_lt large]) (by simpa using hi)
  obtain ⟨i,hi⟩ := h (10^n-1-a) (by omega) (by omega)
  have pr : 0 < 5*10^i % q := by
    by_contra! h0
    rw [show 5*10^i%q = 0 by omega,mul_zero,Nat.zero_div] at hi
    omega
  refine mirror _ (j+i) (Nat.mod_lt _ pq) pr hi ?_
  rw [pow_add,hj]
  simp

/-- At index two a failure of halving forces the orbit to contain minus one. -/
theorem index_two_sign {n q : ℕ} (hn : 1 ≤ n) (co : Nat.Coprime 10 q)
    (large : 2*10^n < q) (cover : Covers n (2*q))
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (miss : ¬ Covers n q) : ∃ i : ℕ, (10 : ZMod q)^i = -1 := by
  classical
  have big : 10 ≤ 10^n := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have hq : 0 < q := by omega
  have h := tail big (by omega) cover
  have hp : ¬ ∃ j : ℕ, (10 : ZMod q)^j = 5 := by
    rintro ⟨j,hj⟩
    apply miss
    intro a ha
    by_cases z : a = 0
    · exact ⟨0,by rw [pow_zero,Nat.mod_eq_of_lt (by omega : 1 < q),mul_one,
        Nat.div_eq_of_lt (by omega : 10^n < q),z]⟩
    obtain ⟨i,hi⟩ := h a ha (by omega)
    have e : 10^j ≡ 5 [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hj)
    exact ⟨j+i,by rw [pow_add,show 10^j*10^i % q = 5*10^i % q from e.mul_right _,hi]⟩
  let _ : NeZero q := ⟨by omega⟩
  let u := ZMod.unitOfCoprime 10 co
  let H := Subgroup.zpowers u
  have card : H.index * orderOf (10 : ZMod q) = q.totient := by
    have h := H.index_mul_card
    unfold H at *
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      ← orderOf_units] at h
    simpa [u] using h
  have pos := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have he : Nat.card ((ZMod q)ˣ ⧸ H) = 2 :=
    Nat.eq_of_mul_eq_mul_right pos (card.trans idx.symm)
  let w := ZMod.unitOfCoprime 5 (co.of_dvd_left (by decide : 5 ∣ 10))
  have liftPow (v : (ZMod q)ˣ) (e : (QuotientGroup.mk v : (ZMod q)ˣ ⧸ H) = 1) :
      ∃ i : ℕ, (10 : ZMod q)^i = v := by
    have mem : v ∈ H := (QuotientGroup.eq_one_iff _).mp e
    obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr mem
    change u^i = v at hi
    exact ⟨i, by simpa [u] using congrArg (fun x : (ZMod q)ˣ => (x : ZMod q)) hi⟩
  have wp : (QuotientGroup.mk w : (ZMod q)ˣ ⧸ H) ≠ 1 := by
    intro e
    exact hp (by simpa [w] using liftPow w e)
  have univ : ({1, QuotientGroup.mk w} : Finset ((ZMod q)ˣ ⧸ H)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Nat.card_eq_fintype_card,he]
    simp [Ne.symm wp]
  have m := Finset.mem_univ (QuotientGroup.mk (-w) : (ZMod q)ˣ ⧸ H)
  rw [← univ,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with e|e
  · exact (miss (reflect_tail hn co large cover (by simpa [w] using liftPow (-w) e))).elim
  have mem : w⁻¹ * (-w) ∈ H := QuotientGroup.eq.mp e.symm
  have neg : (-1 : (ZMod q)ˣ) ∈ H := by simpa using mem
  simpa using liftPow (-1) ((QuotientGroup.eq_one_iff _).mpr neg)


set_option maxHeartbeats 3000000 in
private theorem quadraticWindows {N q : ℕ} (big : 100 ≤ N) (lo : 5*N < q*2)
    (hi : 10*q < 29*N) (co : Nat.Coprime 10 q) (hundred : 100 ∣ N)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (miss : ¬ ∃ i : ℕ, 10^i ≡ 2 [MOD q]) : False := by
  obtain ⟨C,bound,one,two,five,mul,hit25⟩ :=
    color_exists (d:=2) (by decide) (by decide) (by omega) co idx miss
  have cop (t : ℕ) (dv : t ∣ 100) : t.Coprime q := (co.pow_left 2).of_dvd_left dv
  have win (t b y : ℕ) (dv : t ∣ 100) (ht : 0 < t) (room : (b+1)*t ≤ 100)
      (hy : y < t) (nz : 0 < y ∨ 0 < b) :=
    window big lo hi (cop t dv).symm ht (dv.trans hundred) room hy nz tail
  have hit (t s i : ℕ) (ct : t.Coprime q) (e : s ≡ t*(5*10^i) [MOD q]) :
      s.Coprime q ∧ C s = (C t+1)%2 := by
    have eq : s*5 ≡ t*(25*10^i) [MOD q] := by
      convert e.mul_right 5 using 1
      ring
    obtain ⟨cs,he⟩ := hit25 _ _ _ ct eq
    rw [mul _ _ cs,five] at he
    have := bound s
    exact ⟨(Nat.coprime_mul_iff_left.mp cs).1,by omega⟩
  have atom (a : ℕ) : a.Coprime q → C a = C a := fun _ => rfl
  have c2 : Nat.Coprime 2 q → C 2 = 1 := fun _ => two
  have c5 : Nat.Coprime 5 q → C 5 = 1 := fun _ => five
  have prodC (a b : ℕ) {u v : ℕ} (ca : a.Coprime q → C a = u) (cb : b.Coprime q → C b = v)
      (h : (a*b).Coprime q) : C (a*b) = (u+v)%2 := by
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h
    rw [mul a b h,ca ha,cb hb]
  have row9 : C 19 = 1 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 10 0 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 10 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [(prodC 2 5 c2 c5) ct] at hs
    have cases : s = 9 ∨ s = 19 := by omega
    rcases cases with rfl|rfl
    · rw [(prodC 3 3 (atom 3) (atom 3)) cs] at hs
      have := bound 3
      omega
    · exact hs
  have row24 : C 3 = 0 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 25 0 24 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 25 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [(prodC 5 5 c5 c5) ct] at hs
    have cases : s = 24 ∨ s = 49 := by omega
    rcases cases with rfl|rfl
    · rw [(prodC 2 12 c2 (prodC 2 6 c2 (prodC 2 3 c2 (atom 3)))) cs] at hs
      have := bound 3
      omega
    · rw [(prodC 7 7 (atom 7) (atom 7)) cs] at hs
      have := bound 7
      omega
  have row20 : C 7 = 1 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 25 1 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 25 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [(prodC 5 5 c5 c5) ct] at hs
    have cases : s = 70 ∨ s = 95 ∨ s = 120 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [(prodC 2 35 c2 (prodC 5 7 c5 (atom 7))) cs] at hs
      have := bound 7
      omega
    · rw [(prodC 5 19 c5 (atom 19)) cs] at hs
      have := bound 3
      omega
    · rw [(prodC 2 60 c2 (prodC 2 30 c2 (prodC 2 15 c2 (prodC 5 3 c5 (atom 3))))) cs] at hs
      have := bound 3
      omega
  have row28 : C 13 = 1 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 50 0 28 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 50 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [(prodC 2 25 c2 (prodC 5 5 c5 c5)) ct] at hs
    have cases : s = 28 ∨ s = 78 ∨ s = 128 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [(prodC 2 14 c2 (prodC 2 7 c2 (atom 7))) cs] at hs
      have := bound 3
      omega
    · rw [(prodC 2 39 c2 (prodC 3 13 (atom 3) (atom 13))) cs] at hs
      have := bound 13
      omega
    · rw [(prodC 2 64 c2 (prodC 2 32 c2 (prodC 2 16 c2 (prodC 2 8 c2 (prodC 2 4 c2 (prodC 2 2 c2 c2)))))) cs] at hs
      have := bound 3
      omega
  have row46 : C 23 = 1 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 50 0 46 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 50 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [(prodC 2 25 c2 (prodC 5 5 c5 c5)) ct] at hs
    have cases : s = 46 ∨ s = 96 := by omega
    rcases cases with rfl|rfl
    · rw [(prodC 2 23 c2 (atom 23)) cs] at hs
      have := bound 23
      omega
    · rw [(prodC 2 48 c2 (prodC 2 24 c2 (prodC 2 12 c2 (prodC 2 6 c2 (prodC 2 3 c2 (atom 3)))))) cs] at hs
      have := bound 3
      omega
  have row30 : False := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 50 1 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 50 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [(prodC 2 25 c2 (prodC 5 5 c5 c5)) ct] at hs
    have cases : s = 130 ∨ s = 180 ∨ s = 230 ∨ s = 280 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · rw [(prodC 2 65 c2 (prodC 5 13 c5 (atom 13))) cs] at hs
      have := bound 3
      omega
    · rw [(prodC 2 90 c2 (prodC 2 45 c2 (prodC 5 9 c5 (prodC 3 3 (atom 3) (atom 3))))) cs] at hs
      have := bound 3
      omega
    · rw [(prodC 2 115 c2 (prodC 5 23 c5 (atom 23))) cs] at hs
      have := bound 3
      omega
    · rw [(prodC 2 140 c2 (prodC 2 70 c2 (prodC 2 35 c2 (prodC 5 7 c5 (atom 7))))) cs] at hs
      have := bound 3
      omega
  exact row30

/-- At index two a shift by five adds no coverage below 29N/10. -/
theorem remove_two_extended {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : 10*q < 29*10^n)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (2*q)) : Covers n q := by
  by_cases narrow : 2*q < 5*10^n
  · exact remove_two_two hn hq co narrow idx cover
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have hundred : 100 ∣ 10^n := pow_dvd_pow 10 hn
  have lo : 5*10^n < q*2 := by
    obtain ⟨v,hv⟩ := odd_of_coprime co
    omega
  have tail := tail (by omega) (by omega : 2*10^n ≤ 2*q) cover
  have hit : ∃ j : ℕ, 10^j ≡ 2 [MOD q] := by
    by_contra miss
    exact quadraticWindows big lo (by omega) co hundred tail idx miss
  let D := orderOf (10 : ZMod q)
  have dp : 0 < D := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  exact cover_of_two (by omega) (by omega) dp tail hit

/-- A least covering denominator below 29N/5 is coprime to ten. -/
theorem least_coprime_extended {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : 5*k < 29*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k := by
  by_cases narrow : k < 5*10^n
  · exact least_coprime_five hn hk narrow cover least
  rcases least_no_four hn hk (by omega) cover least with co|⟨q,m,rfl,co,hm,_,idx⟩
  · exact co
  have hq : 0 < q := by omega
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have count := two_period hn hq co cover
  have phi := Nat.totient_le q
  have two : m = 2 := by
    by_contra ne
    have := Nat.mul_le_mul_right (orderOf (10 : ZMod q)) (show 3 ≤ m by omega)
    omega
  subst m
  have := least q hq (remove_two_extended hn hq co (by omega) idx cover)
  omega


/-- Combining even component periods saves at least one factor of two
at each coprime product. The witness for modulus one is two. -/
private theorem component_period (q : ℕ) (co : Nat.Coprime 10 q) :
    ∃ t : ℕ, 0 < t ∧ Even t ∧ 2^q.primeFactors.card*t ∣ 2*q.totient ∧
      10^t ≡ 1 [MOD q] := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp at co
  | prime_pow p e hp =>
    by_cases h : e = 0
    · subst e
      exact ⟨2, by decide, by decide, by simp, by simp [Nat.ModEq]⟩
    have big : 2 < p^e := by
      have cp := co.of_dvd_right (dvd_pow_self p h)
      have : p ≠ 2 := by rintro rfl; norm_num at cp
      have := hp.two_le
      exact lt_of_lt_of_le (by omega : 2 < p) (Nat.le_self_pow h p)
    exact ⟨_,Nat.totient_pos.mpr (by omega : 0 < p^e),Nat.totient_even big,
      by simp [Nat.primeFactors_prime_pow h hp],Nat.ModEq.pow_totient co⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨ca,cb⟩ := Nat.coprime_mul_iff_right.mp co
    obtain ⟨s,ps,es,ds,hs⟩ := ia ca
    obtain ⟨t,pt,et,dt,ht⟩ := ib cb
    refine ⟨_,Nat.lcm_pos ps pt,even_iff_two_dvd.mpr (es.two_dvd.trans
      (Nat.dvd_lcm_left _ _)),?_,combine_periods cop hs ht⟩
    rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint
      cop.disjoint_primeFactors, pow_add, Nat.totient_mul cop]
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    have g := Nat.dvd_gcd es.two_dvd et.two_dvd
    have d := Nat.mul_dvd_mul g (dvd_refl (Nat.lcm s t))
    rw [Nat.gcd_mul_lcm] at d
    rw [show 2*(2*(a.totient*b.totient)) = 2*a.totient*(2*b.totient) by ring]
    apply dvd_trans _ (Nat.mul_dvd_mul ds dt)
    rw [mul_mul_mul_comm (2^a.primeFactors.card) s, mul_left_comm 2]
    exact Nat.mul_dvd_mul (dvd_refl _) d

theorem index_support {q m : ℕ} (co : Nat.Coprime 10 q)
    (idx : m * orderOf (10 : ZMod q) = q.totient) : 2^q.primeFactors.card ∣ 2*m := by
  obtain ⟨t,pt,_,dt,ht⟩ := component_period q co
  have dvd : orderOf (10 : ZMod q) ∣ t := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  rw [← idx, ← mul_assoc] at dt
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos dvd pt)
    ((Nat.mul_dvd_mul (dvd_refl _) dvd).trans dt)

/-- Four distinct factors force one of two exact indices. -/
theorem support_cases {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 14*10^n) (cover : Covers n k) :
    k.primeFactors.card ≤ 3 ∨
    (k.primeFactors.card = 4 ∧
      ((Nat.Coprime 10 k ∧ 8 * orderOf (10 : ZMod k) = k.totient) ∨
       ∃ q : ℕ, k = 2*q ∧ Nat.Coprime 10 q ∧ 4 * orderOf (10 : ZMod q) = q.totient)) := by
  obtain ⟨d,q,c,rfl,eq,hd,co,_⟩ := decimal_split hn hk small cover
  have pd := Nat.pos_of_mul_pos_right hk
  have pq := Nat.pos_of_mul_pos_left hk
  obtain ⟨m,pm,bm,om,_⟩ := (shifted_criterion hn pd pq eq small co).mp cover
  have dv := index_support co om
  have le := Nat.le_of_dvd (by omega : 0 < 2*m) dv
  have bound : 2^(d*q).primeFactors.card ≤ 2^d.primeFactors.card * (2*m) := by
    rw [Nat.primeFactors_mul pd.ne' pq.ne']
    apply le_trans _ (Nat.mul_le_mul_left _ le)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Finset.card_union_le _ _)
  have c2 : (2:ℕ).primeFactors.card = 1 := by simp [Nat.prime_two.primeFactors]
  have c4 : (4:ℕ).primeFactors.card = 1 := by
    rw [show 4 = 2^2 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
    simp
  have c5 : (5:ℕ).primeFactors.card = 1 := by simp [(by decide : Nat.Prime 5).primeFactors]
  have c8 : (8:ℕ).primeFactors.card = 1 := by
    rw [show 8 = 2^3 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
    simp
  have c10 : (10:ℕ).primeFactors.card = 2 := by
    rw [show 10 = 2*5 by decide, Nat.primeFactors_mul (by decide) (by decide),
      Finset.card_union_of_disjoint (by decide : Nat.Coprime 2 5).disjoint_primeFactors, c2, c5]
  by_cases few : (d*q).primeFactors.card ≤ 3
  · exact .inl few
  have low := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ (d*q).primeFactors.card by omega)
  have cut : (d*q).primeFactors.card ≤ 4 := by
    by_contra! h
    have high := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 5 ≤ (d*q).primeFactors.card by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    have b : 2^d.primeFactors.card ≤ d := by
      rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.primeFactors_one, Finset.card_empty, c2, c4, c5, c8, c10] <;> decide
    have bd := bound.trans (Nat.mul_le_mul_right _ b)
    rw [mul_left_comm] at bd
    omega
  refine .inr ⟨by omega,?_⟩
  have size := low.trans bound
  have loose := Finset.card_union_le d.primeFactors q.primeFactors
  rw [← Nat.primeFactors_mul pd.ne' pq.ne'] at loose
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [one_mul] at cut few ⊢
    rw [show q.primeFactors.card = 4 by omega] at dv
    rw [show m = 8 by omega] at om
    exact .inl ⟨co,om⟩
  · rw [c2] at size loose
    have t : 3 ≤ q.primeFactors.card := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show q.primeFactors.card ≤ 2 by omega)
      omega
    have := (pow_dvd_pow 2 t).trans dv
    rw [show m = 4 by omega] at om
    exact .inr ⟨q,rfl,co,om⟩
  · rw [c4] at size
    omega
  · rw [c5] at size
    omega
  · rw [c8] at size
    omega
  · rw [c10] at size
    omega

/-- For z = 1 or 2 use the first whole block after zN/3.
Since N ≡ 1 mod 3, its endpoints have offsets 3-z and 6-z. -/
private theorem thirds {N q : ℕ} (big : 100 ≤ N) (hn : N % 3 = 1)
    (lo : 29*N < q*10) (hi : q < 3*N)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a)
    (z : ℕ) (hz : z = 1 ∨ z = 2) :
    ∃ s : ℕ, 9 ≤ s + 3*z ∧ s + 3*z < 18 ∧ (s+z*q)%3 = 0 ∧
      ∃ i : ℕ, s ≡ 3*(5*10^i) [MOD q] := by
  let a := z*(N/3)+1
  have ha : 3*a + z = z*N + 3 := by unfold a; rcases hz with rfl|rfl <;> omega
  obtain ⟨i,e⟩ := tail a (by unfold a; rcases hz with rfl|rfl <;> omega)
    (by unfold a; omega)
  let r := (5*10^i)%q
  have left : a*q ≤ N*r := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp e.ge
  have right : N*r < (a+1)*q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_of_le e.le)
  have mid := congrArg (fun x => x*q) ha
  have base : z*q ≤ 3*r := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
    rcases hz with rfl|rfl <;> linarith
  let s := 3*r-z*q
  have es : s + z*q = 3*r := Nat.sub_add_cancel base
  have eq := congrArg (fun x => N*x) es
  refine ⟨s,?_,?_,by rw [es]; omega,i,?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left N (show s + 3*z ≤ 8 by omega)
    rcases hz with rfl|rfl <;> linarith
  · by_contra! h
    have := Nat.mul_le_mul_left N h
    rcases hz with rfl|rfl <;> linarith
  · have eq' : s ≡ 3*r [MOD q] := by
      rw [← es]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
    exact eq'.trans ((Nat.mod_modEq _ _).mul_left 3)

set_option maxHeartbeats 3000000 in
private theorem thirdWindows {N q : ℕ} (big : 100 ≤ N) (lo : 29*N < q*10)
    (hi : 1*q < 3*N) (co : Nat.Coprime 10 q) (hundred : 100 ∣ N)
    (hn : N % 3 = 1) (c3 : Nat.Coprime 3 q)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (miss : ¬ ∃ i : ℕ, 10^i ≡ 2 [MOD q]) : False := by
  obtain ⟨C,bound,one,two,five,mul,hit25⟩ :=
    color_exists (d:=2) (by decide) (by decide) (by omega) co idx miss
  have cop (t : ℕ) (dv : t ∣ 100) : t.Coprime q := (co.pow_left 2).of_dvd_left dv
  have win (t b y : ℕ) (dv : t ∣ 100) (ht : 0 < t) (room : (b+1)*t ≤ 100)
      (hy : y < t) (nz : 0 < y ∨ 0 < b) :=
    window big lo hi (cop t dv).symm ht (dv.trans hundred) room hy nz tail
  have hit (t s i : ℕ) (ct : t.Coprime q) (e : s ≡ t*(5*10^i) [MOD q]) :
      s.Coprime q ∧ C s = (C t+1)%2 := by
    have eq : s*5 ≡ t*(25*10^i) [MOD q] := by
      convert e.mul_right 5 using 1
      ring
    obtain ⟨cs,he⟩ := hit25 _ _ _ ct eq
    rw [mul _ _ cs,five] at he
    have := bound s
    exact ⟨(Nat.coprime_mul_iff_left.mp cs).1,by omega⟩
  have atom (a : ℕ) : a.Coprime q → C a = C a := fun _ => rfl
  have c2 : Nat.Coprime 2 q → C 2 = 1 := fun _ => two
  have c5 : Nat.Coprime 5 q → C 5 = 1 := fun _ => five
  have prodC (a b : ℕ) {u v : ℕ} (ca : a.Coprime q → C a = u) (cb : b.Coprime q → C b = v)
      (h : (a*b).Coprime q) : C (a*b) = (u+v)%2 := by
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp h
    rw [mul a b h,ca ha,cb hb]
  have row13 : C 11 = 1 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 1 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [one] at hs
    have cases : s = 9 ∨ s = 10 ∨ s = 11 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [(prodC 3 3 (atom 3) (atom 3)) cs] at hs
      clear * - hs bound
      have := bound 3
      omega
    · rw [(prodC 2 5 c2 c5) cs] at hs
      clear * - hs bound
      have := bound 3
      omega
    · clear * - hs bound
      have := bound 3
      have := bound 11
      omega
  have row52 : C 17 = 1 ∨ C 3 = C 13 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 5 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [c5 ct] at hs
    have cases : s = 34 ∨ s = 39 ∨ s = 44 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [(prodC 2 17 c2 (atom 17)) cs] at hs
      clear * - hs bound row13
      have := bound 3
      have := bound 17
      omega
    · rw [(prodC 3 13 (atom 3) (atom 13)) cs] at hs
      clear * - hs bound row13
      have := bound 3
      have := bound 13
      omega
    · rw [(prodC 2 22 c2 (prodC 2 11 c2 (atom 11))) cs] at hs
      clear * - hs bound row13
      have := bound 3
      have := bound 11
      omega
  have row22 : C 13 = 0 ∨ C 3 = 1 ∨ C 17 = 0 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 2 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 2 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [c2 ct] at hs
    have cases : s = 13 ∨ s = 15 ∨ s = 17 := by omega
    rcases cases with rfl|rfl|rfl
    · clear * - hs bound row13
      have := bound 3
      have := bound 13
      omega
    · rw [(prodC 3 5 (atom 3) c5) cs] at hs
      clear * - hs bound row13
      have := bound 3
      omega
    · clear * - hs bound row13
      have := bound 3
      have := bound 17
      omega
  have row24 : C 3 = 1 ∨ C 13 = 1 ∨ C 7 = 0 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 2 4 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 2 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [c2 ct] at hs
    have cases : s = 24 ∨ s = 26 ∨ s = 28 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [(prodC 2 12 c2 (prodC 2 6 c2 (prodC 2 3 c2 (atom 3)))) cs] at hs
      clear * - hs bound row13
      have := bound 3
      omega
    · rw [(prodC 2 13 c2 (atom 13)) cs] at hs
      clear * - hs bound row13
      have := bound 3
      have := bound 13
      omega
    · rw [(prodC 2 14 c2 (prodC 2 7 c2 (atom 7))) cs] at hs
      clear * - hs bound row13
      have := bound 3
      have := bound 7
      omega
  have row50 : C 7 = 0 ∨ C 3 = 0 := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := win 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have ct := cop 5 (by decide)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    rw [c5 ct] at hs
    have cases : s = 2 ∨ s = 7 ∨ s = 12 := by omega
    rcases cases with rfl|rfl|rfl
    · norm_num [two] at hs
    · clear * - hs bound row13
      have := bound 3
      have := bound 7
      omega
    · rw [(prodC 2 6 c2 (prodC 2 3 c2 (atom 3))) cs] at hs
      clear * - hs bound row13
      have := bound 3
      omega
  have row31 : (q%3 = 1 ∧ (C 3 = 0 ∨ C 7 = 1)) ∨ (q%3 = 2 ∧ (C 3 = 1 ∨ C 7 = 1 ∨ C 13 = 1)) := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := thirds big hn lo (by omega) tail 1 (by decide)
    have ct := c3
    have nq : q%3 ≠ 0 := fun h => (Nat.prime_three.coprime_iff_not_dvd.mp c3) (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    have cases : s = 7 ∨ s = 8 ∨ s = 10 ∨ s = 11 ∨ s = 13 ∨ s = 14 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · clear * - hs bound row13 rem nq
      have := bound 3
      have := bound 7
      omega
    · rw [(prodC 2 4 c2 (prodC 2 2 c2 c2)) cs] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      omega
    · rw [(prodC 2 5 c2 c5) cs] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      omega
    · clear * - hs bound row13 rem nq
      have := bound 3
      have := bound 11
      omega
    · clear * - hs bound row13 rem nq
      have := bound 3
      have := bound 13
      omega
    · rw [(prodC 2 7 c2 (atom 7)) cs] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      have := bound 7
      omega
  have row32 : (q%3 = 1 ∧ (C 3 = 1 ∨ C 7 = 1)) ∨ (q%3 = 2 ∧ C 3 = 0) := by
    obtain ⟨s,lb,ub,rem,i,he⟩ := thirds big hn lo (by omega) tail 2 (by decide)
    have ct := c3
    have nq : q%3 ≠ 0 := fun h => (Nat.prime_three.coprime_iff_not_dvd.mp c3) (Nat.dvd_of_mod_eq_zero h)
    obtain ⟨cs,hs⟩ := hit _ _ _ ct he
    have cases : s = 4 ∨ s = 5 ∨ s = 7 ∨ s = 8 ∨ s = 10 ∨ s = 11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [(prodC 2 2 c2 c2) cs] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      omega
    · rw [five] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      omega
    · clear * - hs bound row13 rem nq
      have := bound 3
      have := bound 7
      omega
    · rw [(prodC 2 4 c2 (prodC 2 2 c2 c2)) cs] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      omega
    · rw [(prodC 2 5 c2 c5) cs] at hs
      clear * - hs bound row13 rem nq
      have := bound 3
      omega
    · clear * - hs bound row13 rem nq
      have := bound 3
      have := bound 11
      omega
  clear * - row52 row22 row24 row50 row31 row32 bound
  have := bound 7
  have := bound 13
  omega

theorem remove_two_six {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : q < 3*10^n)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (2*q)) : Covers n q := by
  by_cases narrow : 10*q < 29*10^n
  · exact remove_two_extended hn hq co narrow idx cover
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have hundred : 100 ∣ 10^n := pow_dvd_pow 10 hn
  have lo : 29*10^n < q*10 := by
    obtain ⟨v,hv⟩ := odd_of_coprime co
    obtain ⟨w, hw⟩ := hundred
    omega
  by_contra fail
  obtain ⟨i,hi⟩ := index_two_sign (by omega) co (by omega) cover idx fail
  have c3 : Nat.Coprime 3 q := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    intro h
    have d : q ∣ 10^i+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hi, neg_add_cancel]
    have bad : (10^i+1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h.trans d)
    have one : 10^i ≡ 1 [MOD 3] := by
      simpa using (show 10 ≡ 1 [MOD 3] by decide).pow i
    change 10^i % 3 = 1 at one
    omega
  have hn3 : 10^n ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow n
  have tail := tail (by omega) (by omega : 2*10^n ≤ 2*q) cover
  have dp : 0 < orderOf (10 : ZMod q) :=
    Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  exact thirdWindows big lo (by omega) co hundred hn3 c3 tail idx
    (fun h => fail (cover_of_two (by omega) (by omega) dp tail h))

theorem least_coprime_six {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (small : k < 6*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k := by
  rcases least_no_four hn hk (by omega) cover least with co|⟨q,m,rfl,co,hm,_,idx⟩
  · exact co
  have hq : 0 < q := by omega
  have big : 100 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have count := two_period hn hq co cover
  have phi := Nat.totient_le q
  have two : m = 2 ∨ m = 3 := by
    by_contra ne
    have := Nat.mul_le_mul_right (orderOf (10 : ZMod q)) (show 4 ≤ m by omega)
    omega
  have h : Covers n q := by
    rcases two with rfl|rfl
    · exact remove_two_six hn hq co (by omega) idx cover
    · exact remove_two_three hn hq co (by omega) idx cover
  have := least q hq h
  omega


theorem remove_two_2393 {n q : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : 800*q < 2393*10^n)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (2*q)) : Covers n q :=
  remove_two_six (by omega) hq co (by omega) idx cover

theorem least_coprime_2393 {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    (small : 400*k < 2393*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k :=
  least_coprime_six (by omega) hk (by omega) cover least

end ShortCover

namespace ShortCover

/-- A window with denominator t need not divide N. The caller supplies
the offset u from the rational origin z*N/t, in units of 1/t. -/
theorem shifted_window {N q t z a u L K : ℕ}
    (big : 0 < N) (lo : L*N < q*100) (hi : 100*q < K*N)
    (ht : 0 < t) (ha : a < N) (pos : 0 < a) (offset : t*a = z*N + u)
    (nz : 0 < u ∨ ¬ t ∣ z*q)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a) :
    ∃ s : ℕ, L*u < 100*s ∧ 100*s < K*(u+t) ∧ t ∣ s+z*q ∧
      ∃ i : ℕ, s ≡ t*(5*10^i) [MOD q] := by
  obtain ⟨i,e⟩ := tail a ha pos
  let r := (5*10^i)%q
  have left : a*q ≤ N*r := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp e.ge
  have right : N*r < (a+1)*q :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_of_le e.le)
  have kle := Nat.mul_le_mul_left t left
  have klt := (Nat.mul_lt_mul_left ht).mpr right
  have mid := congrArg (fun x => x*q) offset
  have base : z*q ≤ t*r := by
    apply Nat.le_of_mul_le_mul_left _ big
    linarith only [kle, mid, Nat.zero_le (u*q)]
  let s := t*r-z*q
  have es : s + z*q = t*r := Nat.sub_add_cancel base
  have h := congrArg (fun x => N*x) es
  have ls : u*q ≤ N*s := by linarith only [kle, mid, h]
  have us : N*s < (u+t)*q := by linarith only [klt, mid, h]
  have dv : t ∣ s+z*q := es.symm ▸ dvd_mul_right t r
  refine ⟨s,?_,?_,dv,i,?_⟩
  · rcases Nat.eq_zero_or_pos u with hu|hu
    · have hp : 0 < s := by
        by_contra! h
        exact (nz.resolve_left (by omega)) (by simpa [show s = 0 by omega] using dv)
      rw [hu,mul_zero]
      omega
    apply Nat.lt_of_mul_lt_mul_left (a:=N)
    linarith only [Nat.mul_le_mul_left 100 ls, Nat.mul_lt_mul_of_pos_left lo hu]
  · apply Nat.lt_of_mul_lt_mul_left (a:=N)
    linarith only [Nat.mul_le_mul_left 100 us.le, Nat.mul_lt_mul_of_pos_left hi (by omega : 0 < u+t)]
  · have eq : s ≡ t*r [MOD q] := by
      rw [← es]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
    exact eq.trans ((Nat.mod_modEq _ _).mul_left t)


/-- The nonintegral shift is determined by the residue of q modulo three.
The parameter h is the least nonnegative residue of -1000*y*res modulo t. -/
theorem decimal_window {N q t b y h res L K : ℕ}
    (big : 1000 ≤ N) (hn : N ≡ 1000 [MOD 3000])
    (lo : L*N < q*100) (hi : 100*q < K*N)
    (cop : q.Coprime t) (qr : q*res ≡ 1 [MOD 3])
    (dv : t ∣ 3000) (room : (b+1)*t ≤ 1000) (hy : y < t) (nz : 0 < y ∨ 0 < b)
    (hh : h < t) (shift : t ∣ h + y*res*1000) (nonneg : h ≤ t*b)
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a) :
    ∃ s : ℕ, L*(t*b-h) < 100*s ∧ 100*s < K*(t*b-h+t) ∧ s%t = y ∧
      ∃ i : ℕ, s ≡ t*(5*10^i) [MOD q] := by
  let _ : NeZero t := ⟨by omega⟩
  let z := ((q : ZMod t)⁻¹ * (-(y : ZMod t))).val
  have zt : z < t := ZMod.val_lt _
  have inv : (q : ZMod t)⁻¹ * q = 1 := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.val_inv_mul cop
  have ze : (q : ZMod t)*z = -(y : ZMod t) := by
    unfold z
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_comm (q : ZMod t), inv, one_mul]
  have modN : (N : ZMod t) = 1000 := by
    simpa using (ZMod.natCast_eq_natCast_iff N 1000 t).mpr (hn.of_dvd dv)
  have modq : (q : ZMod t)*res*1000 = 1000 := by
    have e : q*res*1000 ≡ 1*1000 [MOD 3000] := qr.mul_right' 1000
    simpa using (ZMod.natCast_eq_natCast_iff _ _ t).mpr (e.of_dvd dv)
  have mh := (ZMod.natCast_eq_zero_iff _ _).mpr shift
  push_cast at mh
  have modz : (z : ZMod t)*N = h := by
    rw [modN]
    calc
      _ = z * ((q : ZMod t)*res*1000) := by rw [modq]
      _ = (q : ZMod t)*z*res*1000 := by ring
      _ = h := by rw [ze]; linear_combination -mh
  have rem : z*N%t = h := by
    have e : z*N ≡ h [MOD t] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact modz)
    exact Eq.trans e (Nat.mod_eq_of_lt hh)
  let a := z*N/t+b
  have off : t*a = z*N+(t*b-h) := by
    unfold a
    rw [mul_add]
    have := Nat.mod_add_div (z*N) t
    omega
  have room' : (b+1)*t ≤ N := room.trans big
  have ha : a < N := by
    apply Nat.lt_of_mul_lt_mul_left (a:=t)
    have h1 := Nat.mul_le_mul_right N (show z+1 ≤ t by omega)
    rw [off]
    nlinarith [Nat.sub_le (t*b) h]
  have no : 0 < t*b-h ∨ ¬ t ∣ z*q := by
    by_cases yy : y = 0
    · left
      have := Nat.mul_le_mul_left t (show 1 ≤ b by omega)
      omega
    right
    intro e
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr e
    rw [Nat.cast_mul,mul_comm,ze,neg_eq_zero] at eq
    exact yy (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp eq) hy)
  have pos : 0 < a := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at off
    have hz : z = 0 := by nlinarith
    exact (no.resolve_left (by omega)) (by simp [hz])
  obtain ⟨s,lb,ub,ds,i,he⟩ := shifted_window (by omega) lo hi (by omega) ha pos off no tail
  have ms := (ZMod.natCast_eq_zero_iff _ _).mpr ds
  rw [Nat.cast_add,Nat.cast_mul,mul_comm (z : ZMod t),ze] at ms
  have eq : (s : ZMod t) = y := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using ms)
  exact ⟨s,lb,ub,Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) (Nat.mod_eq_of_lt hy),i,he⟩

end ShortCover

namespace ShortCover.Parity

/-- A mask denotes the XOR of its selected labels. Bit zero denotes true. -/
def eval (C : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => m.testBit 0
  | n+1, m => eval C n m ^^ (m.testBit (n+1) && C (n+1))

theorem linear (C : ℕ → Bool) (n a b : ℕ) :
    eval C n (a ^^^ b) = (eval C n a ^^ eval C n b) := by
  induction n with
  | zero => exact Nat.testBit_xor a b 0
  | succ n ih =>
    simp only [eval, ih, Nat.testBit_xor]
    generalize eval C n a = x, eval C n b = y, a.testBit (n+1) = u,
      b.testBit (n+1) = v, C (n+1) = w
    cases x <;> cases y <;> cases u <;> cases v <;> cases w <;> decide

@[simp] theorem eval_zero (C : ℕ → Bool) (n : ℕ) : eval C n 0 = false := by
  induction n <;> simp_all [eval]

@[simp] theorem eval_one (C : ℕ → Bool) (n : ℕ) : eval C n 1 = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Nat.testBit 1 (n+1) = false := by
      simpa using (Nat.testBit_two_pow (n:=0) (m:=n+1))
    simp [eval, ih, h]

theorem single (C : ℕ → Bool) (n p : ℕ) (hp : 0 < p) (h : p ≤ n) :
    eval C n (2^p) = C p := by
  have below (j : ℕ) (hj : j < p) : eval C j (2^p) = false := by
    induction j with
    | zero => simp [eval, hp.ne']
    | succ j ih => simp [eval, ih (by omega), hj.ne']
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : p = n+1
    · rw [eval, below n (by omega), Nat.testBit_two_pow]; simp [eq]
    · simp [eval, ih (by omega), eq]

abbrev Context := List (ℕ × ℕ)

def reduce (ctx : Context) (m : ℕ) : ℕ :=
  ctx.foldl (fun x p => if x.testBit p.1 then x ^^^ p.2 else x) m

inductive Cert where
  | close (row : ℕ)
  | force (row bit expr : ℕ) (next : Cert)
  | split (bit expr : ℕ) (yes no : Cert)

def check (rows : List (List ℕ)) (ctx : Context) : Cert → Bool
  | .close i => (rows[i]?.getD [1]).all (fun x => reduce ctx x == 0)
  | .force i bit e next =>
    (rows[i]?.getD [1]).all (fun x => let a := reduce ctx x; a == 0 || a == e) &&
    check rows (ctx ++ [(bit, e ^^^ 1)]) next
  | .split bit e yes no =>
    check rows (ctx ++ [(bit, e ^^^ 1)]) yes && check rows (ctx ++ [(bit,e)]) no

theorem sound (C : ℕ → Bool) (n : ℕ) (rows : List (List ℕ))
    (sat : ∀ i : ℕ, ∃ x ∈ rows[i]?.getD [1], eval C n x = true)
    (ctx : Context) (ok : ∀ x, eval C n (reduce ctx x) = eval C n x)
    (cert : Cert) (pass : check rows ctx cert = true) : False := by
  have extend (c : Context) (h : ∀ x, eval C n (reduce c x) = eval C n x)
      (bit e : ℕ) (he : eval C n e = false) (x : ℕ) :
      eval C n (reduce (c ++ [(bit,e)]) x) = eval C n x := by
    simp only [reduce, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · rw [linear, he, Bool.xor_false]; exact h x
    · exact h x
  induction cert generalizing ctx with
  | close i =>
    obtain ⟨x,hx,t⟩ := sat i
    rw [check] at pass
    have e := eq_of_beq (List.all_eq_true.mp pass x hx)
    rw [← ok x,e,eval_zero] at t
    contradiction
  | force i bit e next ih =>
    rw [check,Bool.and_eq_true] at pass
    obtain ⟨x,hx,t⟩ := sat i
    have a := List.all_eq_true.mp pass.1 x hx
    simp only [Bool.or_eq_true, beq_iff_eq] at a
    rw [← ok x] at t
    rcases a with h|h
    · simp [h] at t
    · rw [h] at t
      exact ih _ (extend ctx ok bit _ (by rw [linear,t,eval_one]; rfl)) pass.2
  | split bit e yes no iy ino =>
    rw [check,Bool.and_eq_true] at pass
    cases h : eval C n e with
    | false => exact ino _ (extend ctx ok bit e h) pass.2
    | true => exact iy _ (extend ctx ok bit _ (by rw [linear,h,eval_one]; rfl)) pass.1

end ShortCover.Parity

namespace ShortCover.Parity

structure Row where
  factors : List ℕ
  b : ℕ
  y : ℕ
  h : ℕ
  choices : List (List ℕ)

def mask : List ℕ → ℕ
  | [] => 0
  | p :: ps => (if p = 2 ∨ p = 5 then 1 else 2^p) ^^^ mask ps

def Row.bits (r : Row) : List ℕ :=
  r.choices.map (fun v => mask v ^^^ mask r.factors)

def Row.valid (e L K : ℕ) (r : Row) : Bool :=
  let t := r.factors.prod
  let u := t*r.b-r.h
  decide (t ∣ 3000 ∧ (r.b+1)*t ≤ 1000 ∧ r.y < t ∧ (0 < r.y ∨ 0 < r.b) ∧
    r.h < t ∧ t ∣ r.h + r.y*e*1000 ∧ r.h ≤ t*r.b) &&
  (List.range (4*(r.b+1))).all fun j =>
    let s := r.y + t*j
    decide (L*u < 100*s ∧ 100*s < K*(u+t)) == false ||
      r.choices.any (fun v => v.prod == s)

def verify (e L K : ℕ) (rows : List Row) (proof : Cert) : Bool :=
  rows.all (Row.valid e L K) && check (rows.map Row.bits) [] proof

variable {q : ℕ} (C : ℕ → ℕ)
  (bound : ∀ a, C a < 2) (one : C 1 = 0) (two : C 2 = 1) (five : C 5 = 1)
  (mul : ∀ a b : ℕ, (a*b).Coprime q → C (a*b) = (C a+C b)%2)

include bound one two five mul in
theorem factor (l : List ℕ) (hp : 0 < l.prod) (le : l.prod ≤ 4000) (co : l.prod.Coprime q) :
    eval (fun a => decide (C a = 1)) 4000 (mask l) = decide (C l.prod = 1) := by
  induction l with
  | nil => simp [mask, one]
  | cons p ps ih =>
    rw [List.prod_cons] at hp le co ⊢
    obtain ⟨cp,cs⟩ := Nat.coprime_mul_iff_left.mp co
    have pp := Nat.pos_of_mul_pos_right hp
    have sp := Nat.pos_of_mul_pos_left hp
    have pl : p ≤ 4000 := (Nat.le_mul_of_pos_right _ sp).trans le
    have sl : ps.prod ≤ 4000 := (Nat.le_mul_of_pos_left _ pp).trans le
    rw [mask, linear, ih sp sl cs, mul _ _ co]
    have h : eval (fun a => decide (C a = 1)) 4000
        (if p = 2 ∨ p = 5 then 1 else 2^p) = decide (C p = 1) := by
      split
      · next h => rcases h with rfl|rfl <;> simp [two,five]
      · exact single _ _ _ pp pl
    rw [h]
    have := bound p
    have := bound ps.prod
    rcases (show C p = 0 ∨ C p = 1 by omega) with a|a <;>
      rcases (show C ps.prod = 0 ∨ C ps.prod = 1 by omega) with b|b <;> rw [a,b] <;> decide

include bound one two five mul in
theorem exclude {N e L K : ℕ} (big : 1000 ≤ N) (hn : N ≡ 1000 [MOD 3000])
    (lo : L*N < q*100) (hi : 100*q < K*N) (top : K ≤ 400)
    (cop : Nat.Coprime 3000 q) (qr : q*e ≡ 1 [MOD 3])
    (tail : ∀ a < N, 0 < a → ∃ i : ℕ, N*((5*10^i)%q)/q = a)
    (hit : ∀ t s i : ℕ, t.Coprime q → s ≡ t*(5*10^i) [MOD q] →
      s.Coprime q ∧ C s = (C t+1)%2)
    (rows : List Row) (proof : Cert) (pass : verify e L K rows proof = true) : False := by
  rw [verify, Bool.and_eq_true, List.all_eq_true] at pass
  refine sound (fun a => decide (C a = 1)) 4000 _ ?_ [] (fun x => rfl) proof pass.2
  intro i
  rw [List.getElem?_map]
  cases h : rows[i]? with
  | none => exact ⟨1,by simp,eval_one _ _⟩
  | some r =>
    have ok := pass.1 r (List.mem_of_getElem? h)
    simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨⟨dv,room,hy,nz,hh,shift,nonneg⟩,test⟩ := ok
    have ct := cop.of_dvd_left dv
    obtain ⟨s,lb,ub,sy,j,hj⟩ := decimal_window big hn lo hi ct.symm qr dv room hy nz
      hh shift nonneg tail
    obtain ⟨cs,he⟩ := hit _ _ _ ct hj
    have ht : 0 < r.factors.prod := by omega
    have us : s < 4*((r.b+1)*r.factors.prod) := by
      have := Nat.mul_le_mul_right (r.factors.prod*r.b-r.h+r.factors.prod) top
      rw [add_mul,one_mul,mul_comm r.b]
      omega
    have js : s / r.factors.prod < 4*(r.b+1) := by
      rw [Nat.div_lt_iff_lt_mul ht, mul_assoc]
      exact us
    have chk := test _ (List.mem_range.mpr js)
    have es : r.y+r.factors.prod*(s/r.factors.prod) = s := by
      rw [← sy, Nat.mod_add_div]
    simp [es, lb, ub] at chk
    obtain ⟨v,hv,eq⟩ := chk
    refine ⟨mask v ^^^ mask r.factors, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨v,hv,rfl⟩
    have ts : r.factors.prod ≤ 1000 := (Nat.le_mul_of_pos_left _ (Nat.succ_pos r.b)).trans room
    rw [linear, factor C bound one two five mul v (by omega) (by omega) (eq.symm ▸ cs),
      factor C bound one two five mul _ ht (by omega) ct, eq, he]
    have := bound r.factors.prod
    rcases (show C r.factors.prod = 0 ∨ C r.factors.prod = 1 by omega) with a|a <;>
      rw [a] <;> decide

end ShortCover.Parity

namespace ShortCover.Parity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_300 : List Row := [
  ⟨[3, 5], 4, 7, 5, [[2, 2, 43], [11, 17], [2, 101], [7, 31]]⟩,
  ⟨[2, 5], 3, 1, 0, [[7, 13], [101], [3, 37], [11, 11]]⟩,
  ⟨[2, 5], 1, 7, 0, [[37], [47], [3, 19]]⟩,
  ⟨[2, 5], 0, 9, 0, [[3, 3], [19], [29]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23]]⟩,
  ⟨[2, 2, 2], 1, 7, 0, [[31], [3, 13], [47]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[3, 3, 3], [5, 7], [43], [3, 17]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7]]⟩,
  ⟨[2, 3], 3, 4, 2, [[2, 2, 13], [2, 29], [2, 2, 2, 2, 2, 2], [2, 5, 7]]⟩,
  ⟨[2, 3], 2, 1, 2, [[31], [37], [43], [7, 7]]⟩,
  ⟨[5], 1, 3, 0, [[2, 3, 3], [23], [2, 2, 7]]⟩,
  ⟨[5], 1, 2, 0, [[17], [2, 11], [3, 3, 3]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3]]⟩,
  ⟨[3], 1, 2, 1, [[2, 2, 2], [11], [2, 7]]⟩,
  ⟨[3], 1, 1, 2, [[2, 2], [7], [2, 5]]⟩,
  ⟨[2], 5, 1, 0, [[31], [3, 11], [5, 7], [37]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_300Cert : Cert := .split 3 9 (.force 14 7 128 (.force 7 13 8193 (.force 4 23 8388608 (.close 10)))) (.force 12 7 129 (.force 7 13 8193 (.force 8 29 536870913 (.force 3 19 524288 (.force 13 11 2049 (.force 11 17 131073 (.force 6 43 8796093022209 (.split 31 2147483648 (.force 5 47 140737488355329 (.force 2 37 137438953472 (.close 15))) (.force 0 101 2535301200456458802993406410753 (.force 1 37 137438953473 (.close 9)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_300Ok : verify 1 300 320 w1_300 w1_300Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_320 : List Row := [
  ⟨[2, 2, 5], 0, 14, 0, [[2, 7], [2, 17], [2, 3, 3, 3]]⟩,
  ⟨[2, 2, 5], 0, 11, 0, [[11], [31], [3, 17]]⟩,
  ⟨[2], 5, 1, 0, [[3, 11], [5, 7], [37], [3, 13]]⟩,
  ⟨[3], 1, 2, 1, [[2, 2, 2], [11], [2, 7]]⟩,
  ⟨[3], 3, 1, 2, [[5, 5], [2, 2, 7], [31]]⟩,
  ⟨[2, 3], 2, 1, 2, [[37], [43], [7, 7]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[3, 3, 3], [5, 7], [43], [3, 17]]⟩,
  ⟨[2, 2], 0, 3, 0, [[3], [7], [11]]⟩,
  ⟨[2, 2], 2, 3, 0, [[3, 3, 3], [31], [5, 7], [3, 13]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3]]⟩,
  ⟨[5], 1, 1, 0, [[3, 7], [2, 13], [31]]⟩,
  ⟨[5], 1, 2, 0, [[17], [2, 11], [3, 3, 3], [2, 2, 2, 2, 2]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_320Cert : Cert := .split 3 9 (.split 7 128 (.force 6 13 8193 (.force 9 31 2147483648 (.close 11))) (.force 0 17 131072 (.force 4 31 2147483648 (.force 1 11 2049 (.close 8))))) (.force 10 7 129 (.force 3 11 2049 (.force 6 13 8193 (.force 2 37 137438953473 (.force 5 43 8796093022208 (.force 7 17 131072 (.close 12)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_320Ok : verify 1 320 340 w1_320 w1_320Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_340 : List Row := [
  ⟨[5, 5], 0, 14, 0, [[2, 7], [3, 13], [2, 2, 2, 2, 2, 2], [89]]⟩,
  ⟨[], 6, 0, 0, [[3, 7], [2, 11], [23], [2, 2, 2, 3], [5, 5]]⟩,
  ⟨[2, 2, 2], 0, 3, 0, [[3], [11], [19], [3, 3, 3]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7]]⟩,
  ⟨[2, 2, 2], 0, 6, 0, [[2, 3], [2, 7], [2, 11]]⟩,
  ⟨[2, 2, 2], 3, 0, 0, [[2, 2, 2, 11], [2, 2, 2, 2, 2, 3], [2, 2, 2, 13], [2, 2, 2, 2, 7]]⟩,
  ⟨[2, 5], 0, 9, 0, [[3, 3], [19], [29]]⟩,
  ⟨[2, 5], 1, 2, 0, [[2, 3, 7], [2, 2, 13], [2, 31]]⟩,
  ⟨[2, 2, 5], 0, 17, 0, [[17], [37], [3, 19]]⟩,
  ⟨[5], 5, 4, 0, [[89], [2, 47], [3, 3, 11], [2, 2, 2, 13]]⟩,
  ⟨[3, 5], 1, 2, 10, [[2, 2, 2, 2, 2], [47], [2, 31]]⟩,
  ⟨[2, 3], 3, 4, 2, [[2, 29], [2, 2, 2, 2, 2, 2], [2, 5, 7], [2, 2, 19]]⟩,
  ⟨[2, 2, 3], 2, 4, 8, [[2, 2, 2, 2, 2, 2], [2, 2, 19], [2, 2, 2, 11], [2, 2, 5, 5]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5]]⟩,
  ⟨[5], 1, 2, 0, [[2, 11], [3, 3, 3], [2, 2, 2, 2, 2]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13]]⟩,
  ⟨[2, 2, 3], 1, 1, 8, [[5, 5], [37], [7, 7]]⟩,
  ⟨[2, 3], 2, 4, 2, [[2, 2, 2, 5], [2, 23], [2, 2, 13]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_340Cert : Cert := .split 3 9 (.force 16 37 137438953472 (.split 7 129 (.force 4 11 2048 (.force 12 19 524288 (.force 8 17 131073 (.close 13)))) (.force 3 13 8193 (.force 0 89 618970019642690137449562112 (.force 5 11 2048 (.force 7 31 2147483649 (.force 9 47 140737488355328 (.close 10)))))))) (.force 14 11 2048 (.force 2 19 524289 (.force 6 29 536870912 (.force 11 7 128 (.force 1 23 8388608 (.force 13 17 131072 (.force 8 37 137438953473 (.force 15 13 8193 (.close 17)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_340Ok : verify 1 340 360 w1_340 w1_340Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_360 : List Row := [
  ⟨[2, 5, 5], 0, 41, 0, [[41], [7, 13], [3, 47]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 2, 2, 5], 0, 26, 0, [[2, 13], [2, 3, 11], [2, 53], [2, 73]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[3], 1, 1, 2, [[2, 2], [7], [2, 5], [13]]⟩,
  ⟨[2, 2, 2, 3], 3, 16, 8, [[2, 2, 2, 29], [2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 7], [2, 2, 2, 2, 19], [2, 2, 2, 41]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5], [29]]⟩,
  ⟨[2, 2], 5, 3, 0, [[3, 5, 5], [79], [83], [3, 29], [7, 13]]⟩,
  ⟨[3, 5], 1, 7, 5, [[37], [2, 2, 13], [67], [2, 41]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[5], 5, 4, 0, [[2, 47], [3, 3, 11], [2, 2, 2, 13], [109]]⟩,
  ⟨[2, 2, 2], 0, 3, 0, [[3], [11], [19], [3, 3, 3]]⟩,
  ⟨[2, 3, 5], 1, 19, 20, [[7, 7], [79], [109], [139]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[2, 2, 3], 1, 1, 8, [[5, 5], [37], [7, 7]]⟩,
  ⟨[2, 2, 5], 0, 7, 0, [[7], [3, 3, 3], [47], [67]]⟩,
  ⟨[2, 3], 2, 2, 4, [[2, 2, 2, 2, 2], [2, 19], [2, 2, 11], [2, 5, 5]]⟩,
  ⟨[5, 5], 1, 16, 0, [[7, 13], [2, 2, 29], [3, 47], [2, 83]]⟩,
  ⟨[2, 2, 2], 1, 5, 0, [[29], [37], [3, 3, 5], [53]]⟩,
  ⟨[2, 2, 5], 0, 17, 0, [[17], [37], [3, 19]]⟩,
  ⟨[2, 2, 3], 5, 8, 4, [[2, 2, 53], [2, 2, 2, 2, 2, 7], [2, 2, 59], [2, 2, 2, 31]]⟩,
  ⟨[2, 2, 2], 1, 7, 0, [[31], [3, 13], [47], [5, 11]]⟩,
  ⟨[5, 5], 0, 17, 0, [[17], [2, 3, 7], [67], [2, 2, 23]]⟩,
  ⟨[2, 3], 3, 1, 2, [[61], [67], [73], [79]]⟩,
  ⟨[5, 5], 0, 23, 0, [[23], [2, 2, 2, 2, 3], [73]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩,
  ⟨[2, 2, 2, 3], 1, 19, 8, [[67], [7, 13], [5, 23], [139]]⟩,
  ⟨[2, 5], 0, 9, 0, [[3, 3], [19], [29]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23]]⟩,
  ⟨[5, 5], 0, 3, 0, [[3], [2, 2, 7], [53], [2, 3, 13]]⟩,
  ⟨[3, 5], 1, 2, 10, [[2, 2, 2, 2, 2], [47], [2, 31]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_360Cert : Cert := .force 3 41 2199023255552 (.split 3 8 (.force 9 13 8193 (.force 25 37 137438953473 (.force 1 11 2176 (.force 8 67 147573952589676412928 (.split 7 128 (.force 0 47 140737488355328 (.close 15)) (.force 11 19 524289 (.force 5 29 536870913 (.close 30)))))))) (.force 14 37 137438953472 (.split 13 8193 (.force 4 7 128 (.force 0 47 140737488355329 (.force 31 23 8388609 (.force 13 11 2048 (.force 10 109 649037107316853453566312041152513 (.force 16 19 524288 (.force 19 17 131073 (.force 22 67 147573952589676412928 (.force 24 73 9444732965739290427392 (.force 29 139 696898287454081973172991196020261297061889 (.force 12 79 604462909807314587353088 (.force 23 61 2305843009213693953 (.close 28))))))))))))) (.split 7 129 (.force 0 47 140737488355329 (.force 32 53 9007199254740992 (.force 18 29 536870913 (.force 6 17 131072 (.force 19 19 524289 (.close 30)))))) (.force 27 29 536870913 (.force 30 19 524288 (.force 19 17 131073 (.force 26 59 576460752303423489 (.force 31 23 8388609 (.force 22 67 147573952589676412928 (.force 24 73 9444732965739290427392 (.split 79 604462909807314587353088 (.force 23 61 2305843009213693953 (.close 28)) (.force 7 83 9671406556917033397649408 (.force 17 47 140737488355328 (.force 33 31 2147483648 (.force 20 53 9007199254740992 (.force 2 11 2049 (.close 21))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_360Ok : verify 1 360 380 w1_360 w1_360Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_380 : List Row := [
  ⟨[3], 4, 1, 2, [[2, 2, 2, 5], [43], [2, 23], [7, 7]]⟩,
  ⟨[2, 2], 1, 3, 0, [[19], [23], [3, 3, 3]]⟩,
  ⟨[2, 2, 5], 0, 6, 0, [[2, 3], [2, 13], [2, 23], [2, 3, 11]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[2, 2, 2, 5], 0, 13, 0, [[13], [53], [3, 31], [7, 19]]⟩,
  ⟨[5], 2, 1, 0, [[41], [2, 23], [3, 17], [2, 2, 2, 7]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 2, 2, 5], 1, 7, 0, [[167], [3, 3, 23], [13, 19], [7, 41]]⟩,
  ⟨[2, 2, 2, 5], 1, 9, 0, [[13, 13], [11, 19], [3, 83], [17, 17]]⟩,
  ⟨[2, 3], 3, 5, 4, [[59], [5, 13], [71]]⟩,
  ⟨[2, 3], 5, 4, 2, [[2, 2, 2, 2, 7], [2, 59], [2, 2, 31], [2, 5, 13]]⟩,
  ⟨[2, 2, 2, 5], 3, 15, 0, [[3, 3, 5, 11], [5, 107], [5, 5, 23], [3, 5, 41]]⟩,
  ⟨[2, 2, 2], 0, 3, 0, [[3], [11], [19], [3, 3, 3]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[5, 7], [43], [3, 17], [59]]⟩,
  ⟨[2, 2, 2], 2, 5, 0, [[61], [3, 23], [7, 11], [5, 17]]⟩,
  ⟨[2, 2, 2], 5, 7, 0, [[3, 53], [167], [5, 5, 7], [3, 61]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩,
  ⟨[5, 5], 1, 19, 0, [[7, 17], [2, 2, 2, 2, 3, 3], [13, 13]]⟩,
  ⟨[2, 2, 2, 5], 6, 1, 0, [[3, 307], [31, 31], [7, 11, 13], [3, 347]]⟩,
  ⟨[2, 5], 1, 6, 0, [[2, 23], [2, 2, 2, 7], [2, 3, 11], [2, 2, 19]]⟩,
  ⟨[2, 5], 1, 9, 0, [[3, 13], [7, 7], [59], [3, 23]]⟩,
  ⟨[2, 3, 5], 1, 14, 10, [[2, 2, 2, 13], [2, 67], [2, 2, 41]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩,
  ⟨[2, 2, 2, 3], 4, 11, 16, [[17, 19], [347], [7, 53], [5, 79]]⟩,
  ⟨[2, 5, 5], 1, 47, 0, [[197], [13, 19], [3, 3, 3, 11], [347]]⟩,
  ⟨[2, 2, 3], 1, 5, 4, [[41], [53], [5, 13]]⟩,
  ⟨[5, 5], 6, 14, 0, [[19, 31], [2, 307], [3, 3, 71], [2, 2, 2, 83]]⟩,
  ⟨[2, 5, 5], 0, 11, 0, [[11], [61], [3, 37], [7, 23]]⟩,
  ⟨[5, 5], 0, 17, 0, [[17], [2, 3, 7], [67], [2, 2, 23]]⟩,
  ⟨[5, 5], 3, 21, 0, [[2, 2, 2, 37], [3, 107], [2, 173], [7, 53]]⟩,
  ⟨[2, 2, 3], 4, 5, 4, [[173], [5, 37], [197], [11, 19]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_380Cert : Cert := .force 5 41 2199023255552 (.force 22 17 131200 (.split 3 8 (.force 4 13 8193 (.force 20 37 137438953473 (.force 9 11 2176 (.force 26 67 147573952589676412928 (.force 8 31 2147483648 (.force 30 53 9007199254740993 (.force 6 19 524416 (.force 11 83 9671406556917033397649409 (.force 15 7 128 (.force 24 23 8388609 (.force 10 167 187072209578355573530071658587684226515959365500928 (.force 18 61 2305843009213693953 (.close 19))))))))))))) (.split 23 8388608 (.force 0 43 8796093022208 (.force 16 7 129 (.force 17 59 576460752303423489 (.close 27)))) (.force 1 19 524288 (.force 7 7 128 (.force 33 67 147573952589676412928 (.force 8 31 2147483648 (.split 11 2049 (.force 2 13 8192 (.force 3 59 576460752303423489 (.close 13))) (.force 11 83 9671406556917033397649408 (.force 14 107 162259276829213363391578010288129 (.split 13 8192 (.force 3 59 576460752303423489 (.close 13)) (.force 9 37 137438953472 (.force 25 59 576460752303423488 (.force 12 71 2361183241434822606849 (.force 31 307 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864129 (.force 23 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819328 (.force 29 197 200867255532373784442745261542645325315275374222849104412673 (.force 32 61 2305843009213693953 (.force 21 79 604462909807314587353089 (.force 28 53 9007199254740992 (.force 34 173 11972621413014756705924586149611790497021399392059393 (.close 35))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_380Ok : verify 1 380 385 w1_380 w1_380Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_385 : List Row := [
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[5, 5, 5], 0, 119, 0, [[7, 17], [2, 2, 61], [3, 3, 41]]⟩,
  ⟨[5, 5, 5], 0, 67, 0, [[67], [2, 2, 2, 2, 2, 2, 3], [317], [2, 13, 17]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩,
  ⟨[2, 2, 5, 5], 0, 61, 0, [[61], [7, 23], [3, 3, 29], [19, 19]]⟩,
  ⟨[2, 2, 5, 5], 0, 17, 0, [[17], [3, 3, 13], [7, 31], [317]]⟩,
  ⟨[5, 5], 0, 6, 0, [[2, 3], [31], [2, 2, 2, 7], [3, 3, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 5, 20, 0, [[2, 2, 3, 5, 13], [2, 2, 5, 41], [2, 2, 5, 43], [2, 2, 3, 3, 5, 5]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[5, 7], [43], [3, 17], [59]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23], [31]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[2, 2, 3], 3, 2, 4, [[2, 67], [2, 73], [2, 79], [2, 5, 17]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 3], 5, 2, 4, [[2, 2, 2, 13], [2, 5, 11], [2, 2, 29], [2, 61]]⟩,
  ⟨[2, 3], 3, 4, 2, [[2, 2, 2, 2, 2, 2], [2, 5, 7], [2, 2, 19], [2, 41]]⟩,
  ⟨[5, 5], 1, 21, 0, [[11, 11], [2, 73], [3, 3, 19]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3], [7, 11]]⟩,
  ⟨[5], 3, 3, 0, [[2, 29], [3, 3, 7], [2, 2, 17], [73]]⟩,
  ⟨[2, 3, 5], 1, 2, 10, [[2, 2, 23], [2, 61], [2, 2, 2, 19], [2, 7, 13]]⟩,
  ⟨[5, 5], 0, 13, 0, [[13], [2, 19], [3, 3, 7], [2, 2, 2, 11]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5], [29]]⟩,
  ⟨[2, 2], 2, 2, 0, [[2, 17], [2, 19], [2, 3, 7], [2, 23]]⟩,
  ⟨[5, 5], 0, 17, 0, [[17], [2, 3, 7], [67], [2, 2, 23]]⟩,
  ⟨[2, 5, 5], 0, 39, 0, [[3, 13], [89], [139], [3, 3, 3, 7]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[5, 5], 0, 23, 0, [[23], [2, 2, 2, 2, 3], [73]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[3], 5, 2, 1, [[2, 2, 2, 7], [59], [2, 31], [5, 13]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3], [17]]⟩,
  ⟨[2, 2, 2, 5], 6, 32, 0, [[2, 2, 2, 7, 17], [2, 2, 2, 2, 2, 31], [2, 2, 2, 3, 43], [2, 2, 2, 2, 67]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[5], 1, 4, 0, [[2, 2, 2, 3], [29], [2, 17]]⟩,
  ⟨[2, 2], 5, 3, 0, [[79], [83], [3, 29], [7, 13]]⟩,
  ⟨[3], 4, 1, 2, [[2, 2, 2, 5], [43], [2, 23], [7, 7]]⟩,
  ⟨[2, 3], 2, 2, 4, [[2, 2, 2, 2, 2], [2, 19], [2, 2, 11], [2, 5, 5]]⟩,
  ⟨[2, 2, 2, 5], 0, 9, 0, [[3, 3], [7, 7], [89], [3, 43]]⟩,
  ⟨[2, 5, 5], 5, 12, 0, [[2, 2, 11, 23], [2, 3, 3, 59], [2, 2, 2, 139], [2, 7, 83]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_385Cert : Cert := .force 24 41 2199023255552 (.split 3 9 (.split 7 129 (.split 13 8192 (.force 7 43 8796093022209 (.force 34 23 8388609 (.force 25 73 9444732965739290427392 (.force 15 19 524288 (.force 18 61 2305843009213693953 (.force 4 29 536870912 (.force 31 59 576460752303423489 (.force 32 17 131072 (.close 38))))))))) (.split 17 131073 (.force 20 29 536870912 (.close 32)) (.force 1 61 2305843009213693953 (.force 38 59 576460752303423488 (.force 8 43 8796093022209 (.force 34 23 8388609 (.force 4 29 536870912 (.force 13 11 2049 (.force 25 73 9444732965739290427392 (.force 15 19 524288 (.force 0 31 2147483649 (.close 3)))))))))))) (.split 17 131072 (.split 13 8193 (.split 23 8388609 (.force 25 73 9444732965739290427392 (.force 15 19 524288 (.force 17 29 536870912 (.force 18 61 2305843009213693953 (.force 0 31 2147483649 (.force 3 11 2048 (.close 13))))))) (.force 9 31 2147483649 (.force 21 19 524289 (.force 3 11 2048 (.close 35))))) (.force 7 43 8796093022209 (.force 10 29 536870913 (.force 17 73 9444732965739290427393 (.force 25 23 8388608 (.close 34)))))) (.force 1 61 2305843009213693953 (.force 32 29 536870913 (.force 4 23 8388609 (.force 22 67 147573952589676412928 (.force 25 73 9444732965739290427392 (.force 11 79 604462909807314587353089 (.force 15 19 524288 (.split 13 8193 (.force 0 31 2147483649 (.force 3 11 2049 (.close 16))) (.force 7 43 8796093022209 (.force 31 59 576460752303423489 (.force 27 31 2147483649 (.force 16 11 2048 (.force 33 83 9671406556917033397649408 (.force 36 89 618970019642690137449562112 (.force 23 139 696898287454081973172991196020261297061889 (.close 37)))))))))))))))))) (.force 12 37 137438953473 (.force 26 13 8193 (.force 7 43 8796093022209 (.force 28 11 2176 (.split 7 128 (.force 6 31 2147483648 (.force 29 17 131073 (.force 1 61 2305843009213693953 (.force 5 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 (.force 2 67 147573952589676412929 (.close 30)))))) (.force 14 19 524288 (.close 19))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_385Ok : verify 1 385 390 w1_385 w1_385Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_390 : List Row := [
  ⟨[2, 2], 3, 1, 0, [[7, 7], [53], [3, 19], [61]]⟩,
  ⟨[2, 2], 5, 1, 0, [[3, 3, 3, 3], [5, 17], [89], [3, 31]]⟩,
  ⟨[2, 2, 2, 5], 0, 15, 0, [[3, 5], [5, 11], [5, 19], [3, 3, 3, 5]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3], [17]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 2, 2, 5], 1, 9, 0, [[13, 13], [11, 19], [3, 83], [17, 17]]⟩,
  ⟨[5], 3, 3, 0, [[3, 3, 7], [2, 2, 17], [73], [2, 3, 13]]⟩,
  ⟨[5], 4, 4, 0, [[79], [2, 2, 3, 7], [89], [2, 47]]⟩,
  ⟨[5], 6, 3, 0, [[2, 59], [3, 41], [2, 2, 2, 2, 2, 2, 2], [7, 19]]⟩,
  ⟨[2, 3], 2, 2, 4, [[2, 2, 2, 2, 2], [2, 19], [2, 2, 11], [2, 5, 5]]⟩,
  ⟨[2, 3], 4, 2, 4, [[2, 2, 2, 2, 5], [2, 43], [2, 2, 23], [2, 7, 7]]⟩,
  ⟨[2, 2, 2, 5], 4, 24, 0, [[2, 2, 2, 83], [2, 2, 2, 2, 2, 2, 11], [2, 2, 2, 3, 31]]⟩,
  ⟨[2, 5], 0, 1, 0, [[], [11], [3, 7], [31]]⟩,
  ⟨[2, 2, 2], 2, 4, 0, [[2, 2, 17], [2, 2, 19], [2, 2, 3, 7], [2, 2, 23]]⟩,
  ⟨[2, 5, 5], 0, 22, 0, [[2, 11], [2, 2, 2, 3, 3], [2, 61], [2, 2, 43]]⟩,
  ⟨[2, 5], 1, 9, 0, [[7, 7], [59], [3, 23]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[3], 1, 1, 2, [[2, 2], [7], [2, 5], [13]]⟩,
  ⟨[2, 2, 2, 3], 1, 10, 8, [[2, 41], [2, 53], [2, 5, 13], [2, 7, 11]]⟩,
  ⟨[3, 5, 5], 1, 19, 50, [[13, 13], [2, 2, 61], [11, 29]]⟩,
  ⟨[2, 2, 2, 3], 3, 2, 16, [[2, 11, 11], [2, 7, 19], [2, 5, 29]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩,
  ⟨[5, 5, 5], 0, 119, 0, [[7, 17], [2, 2, 61], [3, 3, 41]]⟩,
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[5, 5, 5], 0, 124, 0, [[2, 2, 31], [3, 83], [2, 11, 17]]⟩,
  ⟨[2, 2, 5, 5], 0, 61, 0, [[61], [7, 23], [3, 3, 29], [19, 19]]⟩,
  ⟨[5, 5], 0, 23, 0, [[23], [2, 2, 2, 2, 3], [73]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 2, 2, 5], 5, 20, 0, [[2, 2, 5, 41], [2, 2, 5, 43], [2, 2, 3, 3, 5, 5], [2, 2, 5, 47]]⟩,
  ⟨[5, 5], 1, 21, 0, [[11, 11], [2, 73], [3, 3, 19]]⟩,
  ⟨[2, 2, 3, 5], 3, 40, 20, [[2, 2, 2, 2, 2, 2, 2, 5], [2, 2, 5, 5, 7], [2, 2, 2, 5, 19], [2, 2, 5, 41]]⟩,
  ⟨[5, 5], 3, 16, 0, [[2, 2, 79], [11, 31], [2, 3, 61], [17, 23]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_390Cert : Cert := .force 28 41 2199023255552 (.split 3 8 (.force 4 13 8193 (.force 29 37 137438953473 (.force 5 11 2176 (.force 19 53 9007199254740993 (.split 19 524289 (.force 31 73 9444732965739290427393 (.force 32 7 128 (.force 3 17 131073 (.force 6 83 9671406556917033397649409 (.force 13 31 2147483648 (.close 25)))))) (.force 0 61 2305843009213693952 (.force 2 7 128 (.force 3 17 131073 (.close 23))))))))) (.split 61 2305843009213693952 (.force 23 17 131201 (.split 7 129 (.force 18 13 8192 (.split 19 524288 (.force 9 59 576460752303423488 (.close 17)) (.force 10 11 2049 (.force 6 83 9671406556917033397649408 (.force 12 31 2147483649 (.close 13)))))) (.split 11 2049 (.split 31 2147483648 (.force 12 83 9671406556917033397649409 (.force 6 19 524288 (.force 14 23 8388609 (.force 16 59 576460752303423488 (.force 17 13 8193 (.force 7 73 9444732965739290427393 (.close 27))))))) (.force 1 89 618970019642690137449562112 (.split 19 524288 (.force 14 23 8388609 (.force 16 59 576460752303423488 (.force 17 13 8193 (.close 22)))) (.force 6 83 9671406556917033397649408 (.force 9 59 576460752303423488 (.force 31 73 9444732965739290427393 (.force 27 23 8388608 (.force 11 43 8796093022208 (.force 22 13 8192 (.force 30 47 140737488355329 (.force 8 79 604462909807314587353089 (.close 33)))))))))))) (.force 10 19 524288 (.force 6 83 9671406556917033397649408 (.force 14 23 8388609 (.force 16 59 576460752303423488 (.force 17 13 8193 (.force 5 37 137438953472 (.force 7 73 9444732965739290427393 (.close 27))))))))))) (.force 20 29 536872960 (.split 13 8192 (.split 19 524288 (.force 17 59 576460752303423489 (.force 9 7 128 (.force 16 23 8388608 (.force 11 43 8796093022208 (.force 14 17 131073 (.force 15 11 2048 (.close 26))))))) (.force 0 53 9007199254740992 (.force 10 11 2049 (.force 6 83 9671406556917033397649408 (.force 12 31 2147483649 (.force 13 7 128 (.force 9 59 576460752303423488 (.force 15 43 8796093022209 (.force 11 23 8388609 (.force 27 73 9444732965739290427392 (.close 31))))))))))) (.force 18 7 128 (.split 19 524288 (.force 21 11 2048 (.force 5 37 137438953472 (.force 6 83 9671406556917033397649408 (.force 24 31 2147483649 (.force 26 23 8388609 (.force 16 59 576460752303423488 (.force 22 17 131072 (.force 1 89 618970019642690137449562112 (.force 7 73 9444732965739290427393 (.close 27)))))))))) (.force 0 53 9007199254740992 (.force 9 59 576460752303423488 (.force 10 11 2049 (.force 6 83 9671406556917033397649408 (.force 12 31 2147483649 (.force 15 43 8796093022209 (.force 11 23 8388609 (.force 27 73 9444732965739290427392 (.close 31)))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_390Ok : verify 1 390 392 w1_390 w1_390Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_392 : List Row := [
  ⟨[3], 1, 1, 2, [[2, 2], [7], [2, 5], [13]]⟩,
  ⟨[5, 5], 4, 21, 0, [[2, 2, 3, 3, 11], [421], [2, 223], [3, 157]]⟩,
  ⟨[2, 2, 5, 5], 1, 29, 0, [[3, 11, 13], [23, 23], [17, 37], [3, 3, 3, 3, 3, 3]]⟩,
  ⟨[3, 5], 3, 10, 5, [[2, 2, 2, 2, 2, 5], [5, 5, 7], [2, 5, 19], [5, 41]]⟩,
  ⟨[5, 5], 1, 21, 0, [[11, 11], [2, 73], [3, 3, 19], [2, 2, 7, 7]]⟩,
  ⟨[3, 5], 1, 1, 5, [[2, 23], [61], [2, 2, 19], [7, 13]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[5, 5], 0, 13, 0, [[13], [2, 19], [3, 3, 7], [2, 2, 2, 11]]⟩,
  ⟨[5, 5], 0, 11, 0, [[11], [2, 2, 3, 3], [61], [2, 43]]⟩,
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[5, 5, 5], 0, 67, 0, [[67], [2, 2, 2, 2, 2, 2, 3], [317], [2, 13, 17]]⟩,
  ⟨[5, 5, 5], 0, 46, 0, [[2, 23], [3, 3, 19], [2, 2, 2, 37], [421]]⟩,
  ⟨[2, 2, 5, 5], 0, 61, 0, [[61], [7, 23], [3, 3, 29], [19, 19]]⟩,
  ⟨[5, 5], 0, 6, 0, [[2, 3], [31], [2, 2, 2, 7], [3, 3, 3, 3]]⟩,
  ⟨[5, 5, 5], 0, 119, 0, [[7, 17], [2, 2, 61], [3, 3, 41]]⟩,
  ⟨[5, 5], 0, 1, 0, [[], [2, 13], [3, 17], [2, 2, 19]]⟩,
  ⟨[2, 2, 5], 6, 16, 0, [[2, 2, 7, 17], [2, 2, 2, 2, 31], [2, 2, 3, 43], [2, 2, 2, 67]]⟩,
  ⟨[2, 5], 1, 9, 0, [[7, 7], [59], [3, 23]]⟩,
  ⟨[2, 2, 5, 5], 0, 23, 0, [[23], [3, 41], [223], [17, 19]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[2, 2, 5, 5], 0, 19, 0, [[19], [7, 17], [3, 73], [11, 29]]⟩,
  ⟨[3], 4, 1, 2, [[2, 2, 2, 5], [43], [2, 23], [7, 7]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[2, 3], 5, 2, 4, [[2, 2, 2, 13], [2, 5, 11], [2, 2, 29], [2, 61]]⟩,
  ⟨[2, 2, 2], 2, 4, 0, [[2, 2, 17], [2, 2, 19], [2, 2, 3, 7], [2, 2, 23]]⟩,
  ⟨[2, 2, 2, 5], 0, 39, 0, [[3, 13], [79], [7, 17]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[5], 6, 3, 0, [[2, 59], [3, 41], [2, 2, 2, 2, 2, 2, 2], [7, 19]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13], [157]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23], [31]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[2, 2, 5], 2, 4, 0, [[2, 2, 41], [2, 2, 2, 23], [2, 2, 3, 17], [2, 2, 2, 2, 2, 7]]⟩,
  ⟨[2, 3], 2, 2, 4, [[2, 2, 2, 2, 2], [2, 19], [2, 2, 11], [2, 5, 5]]⟩,
  ⟨[2, 2, 5], 0, 8, 0, [[2, 2, 2], [2, 2, 7], [2, 2, 2, 2, 3], [2, 2, 17]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[2, 2, 5, 5], 0, 17, 0, [[17], [3, 3, 13], [7, 31], [317]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_392Cert : Cert := .force 30 41 2199023255552 (.split 3 8 (.force 6 37 137438953473 (.force 26 13 8193 (.split 7 128 (.force 13 31 2147483648 (.force 33 17 131073 (.force 2 11 2049 (.force 14 61 2305843009213693953 (.force 8 43 8796093022209 (.force 16 67 147573952589676412928 (.force 10 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867073 (.close 36)))))))) (.force 3 19 524288 (.force 7 11 2049 (.force 22 59 576460752303423489 (.force 17 23 8388609 (.force 11 421 5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465153 (.force 28 157 182687704666362864775460604089535377456991567872 (.force 1 223 13479973333575319897333507543509815336818572211270286240551805124609 (.force 18 17 131073 (.close 31)))))))))))) (.split 13 8192 (.split 19 524288 (.force 22 59 576460752303423489 (.force 17 23 8388608 (.force 21 43 8796093022208 (.force 27 7 128 (.force 24 17 131073 (.force 14 61 2305843009213693953 (.force 8 11 2048 (.force 2 37 137438953472 (.force 12 29 536870912 (.close 35)))))))))) (.force 4 73 9444732965739290427393 (.force 15 17 131072 (.force 32 11 2049 (.split 61 2305843009213693952 (.force 14 7 128 (.force 20 29 536870912 (.close 35))) (.force 8 43 8796093022209 (.force 9 31 2147483649 (.force 21 23 8388609 (.force 17 59 576460752303423488 (.force 31 7 128 (.force 20 29 536870912 (.close 35)))))))))))) (.force 0 7 128 (.split 19 524289 (.force 4 73 9444732965739290427393 (.force 27 59 576460752303423488 (.force 32 11 2049 (.force 2 37 137439084544 (.force 19 23 8388608 (.force 21 43 8796093022208 (.force 8 61 2305843009213693952 (.force 14 17 131072 (.force 20 29 536870912 (.force 25 79 604462909807314587353088 (.force 29 31 2147483649 (.close 34)))))))))))) (.split 23 8388608 (.force 21 43 8796093022208 (.force 24 17 131073 (.force 14 61 2305843009213693953 (.force 8 11 2048 (.force 9 31 2147483649 (.force 12 29 536870912 (.close 23))))))) (.force 5 61 2305843009213693953 (.force 9 31 2147483649 (.force 17 59 576460752303423488 (.force 19 11 2048 (.force 23 29 536870913 (.force 34 17 131072 (.force 25 79 604462909807314587353088 (.close 37)))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_392Ok : verify 1 392 394 w1_392 w1_392Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_394 : List Row := [
  ⟨[2, 2, 2, 5, 5, 5], 0, 997, 0, [[997], [1997], [3, 3, 3, 3, 37]]⟩,
  ⟨[2, 2, 2, 5, 5, 5], 0, 183, 0, [[3, 61], [7, 13, 13], [37, 59], [3, 1061]]⟩,
  ⟨[2, 5, 5, 5], 0, 97, 0, [[97], [347], [3, 199], [7, 11, 11]]⟩,
  ⟨[2, 2, 5, 5], 1, 29, 0, [[3, 11, 13], [23, 23], [17, 37], [3, 3, 3, 3, 3, 3]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 2, 3, 5], 3, 25, 20, [[5, 137], [5, 149], [5, 7, 23], [5, 173]]⟩,
  ⟨[3], 2, 2, 1, [[2, 2, 5], [23], [2, 13], [29]]⟩,
  ⟨[3, 5, 5], 4, 22, 50, [[997], [2, 2, 2, 2, 67], [31, 37], [2, 13, 47]]⟩,
  ⟨[5, 5, 5], 4, 122, 0, [[1997], [2, 1061], [3, 7, 107], [2, 2, 593]]⟩,
  ⟨[5, 5, 5], 0, 93, 0, [[3, 31], [2, 109], [7, 7, 7], [2, 2, 3, 3, 13]]⟩,
  ⟨[3], 1, 1, 2, [[2, 2], [7], [2, 5], [13]]⟩,
  ⟨[3], 4, 1, 2, [[2, 2, 2, 5], [43], [2, 23], [7, 7]]⟩,
  ⟨[2, 2, 2, 5], 5, 10, 0, [[2, 3, 3, 3, 3, 5], [2, 5, 5, 17], [2, 5, 89], [2, 3, 5, 31]]⟩,
  ⟨[5, 5, 5], 0, 119, 0, [[7, 17], [2, 2, 61], [3, 3, 41], [2, 13, 19]]⟩,
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23], [31]]⟩,
  ⟨[5, 5, 5], 0, 48, 0, [[2, 2, 2, 2, 3], [173], [2, 149], [3, 3, 47]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[5, 7], [43], [3, 17], [59]]⟩,
  ⟨[5, 5, 5], 0, 41, 0, [[41], [2, 83], [3, 97], [2, 2, 2, 2, 2, 13]]⟩,
  ⟨[2, 2, 2, 5], 6, 24, 0, [[2, 2, 2, 3, 41], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 7, 19], [2, 2, 2, 2, 3, 23]]⟩,
  ⟨[2, 5, 5], 0, 33, 0, [[3, 11], [83], [7, 19], [3, 61]]⟩,
  ⟨[2, 2, 5, 5], 0, 23, 0, [[23], [3, 41], [223], [17, 19]]⟩,
  ⟨[2, 5], 3, 3, 0, [[3, 41], [7, 19], [11, 13], [3, 3, 17]]⟩,
  ⟨[2, 2, 5, 5], 1, 37, 0, [[19, 23], [3, 179], [7, 7, 13], [11, 67]]⟩,
  ⟨[5, 5], 0, 4, 0, [[2, 2], [29], [2, 3, 3, 3], [79]]⟩,
  ⟨[5, 5], 0, 14, 0, [[2, 7], [3, 13], [2, 2, 2, 2, 2, 2], [89]]⟩,
  ⟨[2, 2, 2, 5], 0, 17, 0, [[17], [3, 19], [97], [137]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩,
  ⟨[2, 5], 1, 8, 0, [[2, 2, 2, 2, 3], [2, 29], [2, 2, 17], [2, 3, 13]]⟩,
  ⟨[5, 5], 0, 1, 0, [[], [2, 13], [3, 17], [2, 2, 19]]⟩,
  ⟨[2, 5], 2, 1, 0, [[3, 3, 3, 3], [7, 13], [101], [3, 37]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3], [17]]⟩,
  ⟨[2, 2, 2], 3, 5, 0, [[101], [109], [3, 3, 13], [5, 5, 5]]⟩,
  ⟨[5, 5], 1, 23, 0, [[3, 41], [2, 2, 37], [173]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13], [157]]⟩,
  ⟨[2, 2, 3], 1, 1, 8, [[5, 5], [37], [7, 7], [61]]⟩,
  ⟨[2, 2, 2, 5], 0, 39, 0, [[3, 13], [79], [7, 17]]⟩,
  ⟨[2, 2, 5], 0, 17, 0, [[17], [37], [3, 19], [7, 11]]⟩,
  ⟨[3, 5], 1, 10, 5, [[2, 2, 2, 5], [5, 11], [2, 5, 7], [5, 17]]⟩,
  ⟨[5, 5], 2, 22, 0, [[2, 3, 37], [13, 19], [2, 2, 2, 2, 17]]⟩,
  ⟨[5], 2, 1, 0, [[41], [2, 23], [3, 17], [2, 2, 2, 7]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59], [79]]⟩,
  ⟨[2, 5, 5], 0, 39, 0, [[3, 13], [89], [139], [3, 3, 3, 7]]⟩,
  ⟨[2, 2, 5, 5], 1, 93, 0, [[17, 29], [593], [3, 3, 7, 11]]⟩,
  ⟨[2, 2, 5], 1, 5, 0, [[5, 17], [3, 5, 7], [5, 5, 5], [5, 29]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3], [7, 11]]⟩,
  ⟨[3, 5], 2, 14, 10, [[89], [2, 2, 2, 13], [7, 17], [2, 67]]⟩,
  ⟨[5, 5, 5], 0, 28, 0, [[2, 2, 7], [3, 3, 17], [2, 139], [13, 31]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩,
  ⟨[2, 2, 2], 2, 4, 0, [[2, 2, 17], [2, 2, 19], [2, 2, 3, 7], [2, 2, 23]]⟩,
  ⟨[5, 5], 1, 19, 0, [[7, 17], [2, 2, 2, 2, 3, 3], [13, 13], [2, 97]]⟩,
  ⟨[5], 4, 3, 0, [[83], [2, 2, 2, 11], [3, 31], [2, 7, 7]]⟩,
  ⟨[2, 5, 5], 1, 47, 0, [[13, 19], [3, 3, 3, 11], [347]]⟩,
  ⟨[2, 2, 2, 3, 5], 0, 3, 0, [[3], [3, 41], [3, 3, 3, 3, 3], [3, 11, 11]]⟩,
  ⟨[3, 5], 3, 4, 5, [[13, 13], [2, 2, 2, 23], [199], [2, 107]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩,
  ⟨[3, 5], 3, 10, 5, [[2, 2, 2, 2, 2, 5], [5, 5, 7], [2, 5, 19], [5, 41]]⟩,
  ⟨[5, 5, 5], 0, 54, 0, [[2, 3, 3, 3], [179], [2, 2, 2, 2, 19], [3, 11, 13]]⟩,
  ⟨[2, 3, 5], 1, 14, 10, [[2, 2, 2, 13], [2, 67], [2, 2, 41], [2, 97]]⟩,
  ⟨[5, 5, 5], 0, 46, 0, [[2, 23], [3, 3, 19], [2, 2, 2, 37], [421]]⟩,
  ⟨[2, 3, 5], 1, 2, 10, [[2, 2, 23], [2, 61], [2, 2, 2, 19], [2, 7, 13]]⟩,
  ⟨[2, 3], 2, 2, 4, [[2, 2, 2, 2, 2], [2, 19], [2, 2, 11], [2, 5, 5]]⟩,
  ⟨[5, 5], 4, 21, 0, [[2, 2, 3, 3, 11], [421], [2, 223], [3, 157]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w1_394Cert : Cert := .force 54 41 2199023255552 (.split 3 9 (.split 13 8192 (.split 19 524289 (.force 29 17 131072 (.force 62 11 2049 (.split 7 129 (.force 41 23 8388608 (.force 11 43 8796093022208 (.force 17 59 576460752303423489 (.close 56)))) (.force 19 23 8388608 (.force 11 43 8796093022208 (.force 15 31 2147483649 (.force 12 89 618970019642690137449562112 (.force 43 139 696898287454081973172991196020261297061889 (.close 48))))))))) (.split 7 128 (.split 17 131073 (.force 13 61 2305843009213693953 (.force 27 79 604462909807314587353089 (.force 28 29 536870913 (.force 36 37 137438953472 (.close 40))))) (.force 50 23 8388609 (.force 51 97 158456325028528675187087900673 (.split 11 2048 (.force 3 37 137438953473 (.force 30 101 2535301200456458802993406410752 (.force 32 109 649037107316853453566312041152513 (.force 9 31 2147483649 (.force 12 89 618970019642690137449562112 (.force 36 61 2305843009213693952 (.force 43 139 696898287454081973172991196020261297061889 (.close 48)))))))) (.force 38 37 137438953473 (.force 30 101 2535301200456458802993406410752 (.force 32 109 649037107316853453566312041152513 (.force 9 31 2147483649 (.force 12 89 618970019642690137449562112 (.force 36 61 2305843009213693952 (.force 43 139 696898287454081973172991196020261297061889 (.close 48)))))))))))) (.force 19 23 8388608 (.force 11 43 8796093022208 (.split 17 131073 (.force 28 29 536870913 (.close 45)) (.force 13 61 2305843009213693953 (.force 17 59 576460752303423489 (.close 56)))))))) (.force 10 7 128 (.force 25 89 618970019642690137449562112 (.split 19 524289 (.force 19 23 8388608 (.force 11 43 8796093022208 (.force 15 31 2147483649 (.force 49 17 133121 (.force 62 11 2049 (.force 3 37 137438953472 (.close 40))))))) (.split 11 2048 (.force 53 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819329 (.force 58 179 766247770432944429179173513575154591809369561091801089 (.split 23 8388609 (.force 61 61 2305843009213693953 (.force 14 31 2147483649 (.force 27 79 604462909807314587353089 (.force 36 37 137438953472 (.force 37 17 131073 (.close 49)))))) (.force 11 43 8796093022208 (.force 15 31 2147483649 (.force 23 67 147573952589676412929 (.force 47 17 131072 (.close 50)))))))) (.force 3 37 137439084544 (.split 17 131073 (.force 47 67 147573952589676412928 (.force 46 31 2147483648 (.force 14 61 2305843009213693952 (.force 15 23 8388609 (.close 61))))) (.force 36 61 2305843009213693952 (.force 37 79 604462909807314587353088 (.force 50 23 8388609 (.close 61))))))))))) (.force 4 37 137438953473 (.force 33 173 11972621413014756705924586149611790497021399392059392 (.force 34 13 8193 (.split 7 128 (.force 31 17 131073 (.force 3 11 2049 (.force 22 19 524289 (.close 40)))) (.force 57 19 524288 (.split 11 2048 (.force 3 17 131072 (.close 39)) (.force 35 157 182687704666362864775460604089535377456991567872 (.force 53 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819329 (.split 23 8388609 (.force 41 17 131072 (.force 21 223 13479973333575319897333507543509815336818572211270286240551805124608 (.force 60 421 5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465153 (.close 63)))) (.force 6 29 536870913 (.force 24 79 604462909807314587353088 (.force 42 59 576460752303423489 (.force 50 17 131073 (.force 44 593 32418090381882757488378186435087196492284736189394038281216072888208225089163344893747711319899248392876545989150787415487462117776654494592866209641515341305165482839074293153792 (.force 51 97 158456325028528675187087900673 (.force 2 199 803469022129495137770981046170581301261101496891396417650689 (.force 18 83 9671406556917033397649408 (.force 20 61 2305843009213693952 (.force 1 1061 24707306311927565716857342128774085333197833223161879682238935306082805123046306993647507776054336486228891340858985829027076261887914242781617846672453431386903982455635542158748401823985988322905245077938567513252198179128990807936780194781391547404884040101606295111368825026273254703636026307207764436438929167613953 (.force 26 137 174224571863520493293247799005065324265472 (.force 5 149 713623846352979940529142984724747568191373313 (.force 16 47 140737488355329 (.force 52 31 2147483648 (.force 55 107 162259276829213363391578010288129 (.force 8 1997 14351633690928181552910415014721024800278971276108690005970534210322078267404628923208243578956328373980574557987343284668088987010788191642824141952083164817391248643164035000086097393530005608928615873757935780597701932955798545493414628255058294246363124569770299851118078700702913956192020527746291585168021113623057313200297435600989257362616847062553625339588328228815251016529535161470158485414650824874424552265877722482300505269981647906442611179237761490069369722948709004895010244652078822844422553197965751941043598302429006813614409472985328146929441100102855346352245681720273106393628673 (.force 0 997 1339385758982834151185531311325002263201756014631917009304687985462938813906170153116497973519619822659493341146941433531483931607115392554498072196837321850491820971853028873177634325632796392734744272769130809372947742658424845944895692993259632864321399559710817770957553728956578048354650708508672 (.force 7 67 147573952589676412929 (.close 59)))))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w1_394Ok : verify 1 394 396 w1_394 w1_394Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_300 : List Row := [
  ⟨[3], 1, 1, 1, [[7], [2, 5], [13]]⟩,
  ⟨[2], 2, 1, 0, [[13], [3, 5], [17], [19]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13]]⟩,
  ⟨[5], 1, 2, 0, [[17], [2, 11], [3, 3, 3]]⟩,
  ⟨[5], 1, 3, 0, [[2, 3, 3], [23], [2, 2, 7]]⟩,
  ⟨[2, 5], 1, 7, 0, [[37], [47], [3, 19]]⟩,
  ⟨[3], 2, 1, 1, [[2, 2, 2, 2], [19], [2, 11], [5, 5]]⟩,
  ⟨[3, 5], 1, 8, 5, [[2, 19], [53], [2, 2, 17]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3]]⟩,
  ⟨[2, 2, 2], 0, 3, 0, [[3], [11], [19]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[3, 3, 3], [5, 7], [43], [3, 17]]⟩,
  ⟨[3], 6, 2, 2, [[2, 5, 5], [53], [2, 2, 2, 7], [59]]⟩,
  ⟨[2, 2, 2], 1, 7, 0, [[31], [3, 13], [47]]⟩,
  ⟨[2, 3], 1, 1, 4, [[7], [13], [19], [5, 5]]⟩,
  ⟨[5], 2, 4, 0, [[2, 17], [3, 13], [2, 2, 11]]⟩,
  ⟨[2, 3], 2, 1, 4, [[5, 5], [31], [37], [43]]⟩,
  ⟨[3, 5], 1, 14, 5, [[2, 2, 11], [59], [2, 37]]⟩,
  ⟨[], 3, 0, 0, [[2, 5], [11], [2, 2, 3]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_300Cert : Cert := .split 3 9 (.force 18 11 2048 (.force 6 19 524288 (.split 13 8193 (.force 0 7 128 (.force 4 23 8388609 (.close 8))) (.force 1 17 131073 (.close 15))))) (.force 2 13 8193 (.force 9 7 129 (.force 14 19 524288 (.force 10 11 2049 (.force 3 17 131073 (.force 7 53 9007199254740992 (.force 11 43 8796093022209 (.force 12 59 576460752303423489 (.force 17 37 137438953473 (.force 5 47 140737488355328 (.force 13 31 2147483649 (.close 16))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_300Ok : verify 2 300 320 w2_300 w2_300Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_320 : List Row := [
  ⟨[5], 1, 1, 0, [[3, 7], [2, 13], [31]]⟩,
  ⟨[2, 2], 0, 3, 0, [[3], [7], [11]]⟩,
  ⟨[2], 2, 1, 0, [[13], [3, 5], [17], [19]]⟩,
  ⟨[3], 1, 1, 1, [[7], [2, 5], [13], [2, 2, 2, 2]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[3, 3, 3], [5, 7], [43], [3, 17]]⟩,
  ⟨[2], 5, 1, 0, [[3, 11], [5, 7], [37], [3, 13]]⟩,
  ⟨[5], 0, 2, 0, [[2], [7], [2, 2, 3]]⟩,
  ⟨[3], 1, 2, 2, [[5], [2, 2, 2], [11]]⟩,
  ⟨[2, 5], 0, 7, 0, [[7], [17], [3, 3, 3]]⟩,
  ⟨[3], 2, 1, 1, [[19], [2, 11], [5, 5]]⟩,
  ⟨[5], 1, 2, 0, [[17], [2, 11], [3, 3, 3], [2, 2, 2, 2, 2]]⟩,
  ⟨[2, 3], 2, 1, 4, [[31], [37], [43]]⟩,
  ⟨[2, 2], 2, 3, 0, [[3, 3, 3], [31], [5, 7], [3, 13]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_320Cert : Cert := .split 3 8 (.force 6 7 129 (.force 7 11 2049 (.force 10 17 131073 (.force 4 43 8796093022209 (.force 13 13 8193 (.force 0 31 2147483649 (.force 5 37 137438953473 (.close 11)))))))) (.split 7 128 (.force 13 13 8193 (.force 0 31 2147483649 (.close 12))) (.force 1 11 2048 (.force 3 13 8192 (.force 5 37 137438953473 (.force 8 17 131072 (.force 2 19 524289 (.close 9)))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_320Ok : verify 2 320 340 w2_320 w2_320Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_340 : List Row := [
  ⟨[5], 1, 1, 0, [[3, 7], [2, 13], [31]]⟩,
  ⟨[5, 5], 1, 19, 0, [[2, 47], [7, 17], [2, 2, 2, 2, 3, 3], [13, 13]]⟩,
  ⟨[5, 5], 0, 17, 0, [[17], [2, 3, 7], [67]]⟩,
  ⟨[5, 5], 0, 14, 0, [[2, 7], [3, 13], [2, 2, 2, 2, 2, 2], [89]]⟩,
  ⟨[5, 5], 0, 3, 0, [[3], [2, 2, 7], [53], [2, 3, 13]]⟩,
  ⟨[2, 2], 2, 3, 0, [[31], [5, 7], [3, 13], [43]]⟩,
  ⟨[5], 1, 3, 0, [[2, 3, 3], [23], [2, 2, 7], [3, 11]]⟩,
  ⟨[2, 2], 3, 0, 0, [[2, 2, 11], [2, 2, 2, 2, 3], [2, 2, 13], [2, 2, 2, 7]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7]]⟩,
  ⟨[3], 1, 1, 1, [[7], [2, 5], [13], [2, 2, 2, 2]]⟩,
  ⟨[2, 2, 5], 0, 13, 0, [[13], [3, 11], [53]]⟩,
  ⟨[2, 2, 2, 3], 1, 19, 16, [[43], [67], [7, 13], [5, 23]]⟩,
  ⟨[2, 3], 1, 4, 4, [[2, 5], [2, 2, 2, 2], [2, 11], [2, 2, 7]]⟩,
  ⟨[5], 1, 2, 0, [[2, 11], [3, 3, 3], [2, 2, 2, 2, 2]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5]]⟩,
  ⟨[2, 5], 0, 4, 0, [[2, 2], [2, 7], [2, 2, 2, 3], [2, 17]]⟩,
  ⟨[5], 5, 4, 0, [[89], [2, 47], [3, 3, 11], [2, 2, 2, 13]]⟩,
  ⟨[2, 2, 2, 3], 0, 18, 0, [[2, 3, 3], [2, 3, 7], [2, 3, 11]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_340Cert : Cert := .split 7 129 (.split 3 9 (.force 9 13 8192 (.force 4 53 9007199254740992 (.force 10 11 2049 (.close 17)))) (.force 8 13 8193 (.force 0 31 2147483649 (.force 12 11 2049 (.close 13))))) (.split 3 8 (.force 13 11 2048 (.force 14 17 131072 (.close 15))) (.force 8 13 8193 (.force 0 31 2147483649 (.force 3 89 618970019642690137449562112 (.force 5 43 8796093022208 (.force 7 11 2048 (.force 6 23 8388609 (.force 11 67 147573952589676412929 (.force 2 17 131072 (.force 1 47 140737488355329 (.close 16)))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_340Ok : verify 2 340 360 w2_340 w2_340Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_360 : List Row := [
  ⟨[2, 3, 5], 4, 9, 0, [[3, 3, 3, 17], [3, 163], [3, 173], [3, 3, 61]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[2, 2, 2], 1, 7, 0, [[31], [3, 13], [47], [5, 11]]⟩,
  ⟨[2, 5], 2, 2, 0, [[2, 41], [2, 2, 23], [2, 3, 17], [2, 2, 2, 2, 7]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 2, 3], 1, 11, 8, [[23], [5, 7], [47], [59]]⟩,
  ⟨[5, 5], 0, 1, 0, [[], [2, 13], [3, 17], [2, 2, 19]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[3, 5], 4, 7, 10, [[11, 17], [2, 101], [7, 31], [2, 2, 2, 29]]⟩,
  ⟨[5, 5], 0, 6, 0, [[2, 3], [31], [2, 2, 2, 7], [3, 3, 3, 3]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5], [29]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[5, 5], 0, 17, 0, [[17], [2, 3, 7], [67], [2, 2, 23]]⟩,
  ⟨[5, 5], 0, 23, 0, [[23], [2, 2, 2, 2, 3], [73]]⟩,
  ⟨[2, 2, 2, 5], 0, 25, 0, [[5, 5], [5, 13], [3, 5, 7], [5, 29]]⟩,
  ⟨[2, 3], 1, 4, 4, [[2, 5], [2, 2, 2, 2], [2, 11], [2, 2, 7]]⟩,
  ⟨[3], 1, 1, 1, [[2, 5], [13], [2, 2, 2, 2]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23]]⟩,
  ⟨[5, 5], 0, 12, 0, [[2, 2, 3], [37], [2, 31], [3, 29]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩,
  ⟨[2, 5], 0, 9, 0, [[3, 3], [19], [29]]⟩,
  ⟨[3, 5], 3, 8, 5, [[2, 79], [173], [2, 2, 47], [7, 29]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[5], 1, 4, 0, [[19], [2, 2, 2, 3], [29], [2, 17]]⟩,
  ⟨[2, 3], 1, 1, 4, [[13], [19], [5, 5]]⟩,
  ⟨[2, 2, 5], 4, 3, 0, [[3, 101], [17, 19], [7, 7, 7], [3, 11, 11]]⟩,
  ⟨[3, 5], 1, 1, 10, [[31], [2, 23], [61]]⟩,
  ⟨[2, 3], 1, 5, 2, [[17], [23], [29], [5, 7]]⟩,
  ⟨[5, 5], 5, 6, 0, [[2, 2, 2, 3, 19], [13, 37], [2, 11, 23], [3, 3, 59], [2, 2, 139]]⟩,
  ⟨[2, 2, 2, 3], 2, 19, 16, [[139], [163], [11, 17], [211]]⟩,
  ⟨[2, 2, 2, 5], 3, 24, 0, [[2, 2, 2, 2, 29], [2, 2, 2, 3, 3, 7], [2, 2, 2, 2, 2, 17], [2, 2, 2, 73]]⟩,
  ⟨[5, 5], 2, 11, 0, [[2, 3, 31], [211], [2, 2, 59], [3, 3, 29]]⟩,
  ⟨[5], 3, 2, 0, [[3, 19], [2, 31], [67], [2, 2, 2, 3, 3]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_360Cert : Cert := .force 7 41 2199023255552 (.split 3 9 (.force 16 13 8192 (.split 29 536870912 (.force 14 7 129 (.split 19 524289 (.force 6 17 131072 (.force 3 23 8388608 (.close 27))) (.force 1 59 576460752303423489 (.force 19 17 131073 (.close 23))))) (.force 20 19 524288 (.force 1 59 576460752303423489 (.split 7 129 (.force 10 17 131072 (.close 19)) (.force 17 23 8388609 (.force 5 47 140737488355328 (.force 13 73 9444732965739290427392 (.force 30 17 131073 (.force 12 67 147573952589676412928 (.force 32 31 2147483648 (.force 2 11 2048 (.force 18 37 137438953472 (.force 26 61 2305843009213693953 (.force 28 139 696898287454081973172991196020261297061888 (.force 31 211 3291009114642412084309938365114701009965471731267159726697218048 (.force 29 163 11692013098647223345629478661730264157247460343809 (.force 0 173 11972621413014756705924586149611790497021399392059392 (.force 21 79 604462909807314587353088 (.close 33)))))))))))))))))))) (.force 11 37 137438953473 (.force 22 13 8193 (.force 4 11 2176 (.force 15 7 128 (.force 9 31 2147483648 (.force 2 47 140737488355329 (.force 24 19 524288 (.force 1 59 576460752303423489 (.force 19 17 131073 (.force 10 29 536870912 (.force 8 101 2535301200456458802993406410753 (.close 25)))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_360Ok : verify 2 360 380 w2_360 w2_360Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_380 : List Row := [
  ⟨[3, 5, 5], 1, 34, 25, [[7, 37], [2, 167], [409]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩,
  ⟨[5, 5], 5, 6, 0, [[13, 37], [2, 11, 23], [3, 3, 59], [2, 2, 139]]⟩,
  ⟨[2, 2, 2, 5], 5, 21, 0, [[11, 71], [821], [3, 7, 41], [17, 53]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[2, 2, 3], 1, 10, 4, [[2, 17], [2, 23], [2, 29], [2, 5, 7]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23]]⟩,
  ⟨[2, 2, 5], 1, 3, 0, [[83], [103], [3, 41], [11, 13]]⟩,
  ⟨[2, 2, 2, 5], 0, 9, 0, [[3, 3], [7, 7], [89], [3, 43]]⟩,
  ⟨[2, 2, 2, 5], 1, 9, 0, [[13, 13], [11, 19], [3, 83], [17, 17]]⟩,
  ⟨[3, 5], 1, 7, 10, [[2, 11], [37], [2, 2, 13], [67]]⟩,
  ⟨[2, 2, 2], 6, 3, 0, [[11, 17], [3, 5, 13], [7, 29], [211]]⟩,
  ⟨[2, 2, 2, 3, 5], 1, 17, 80, [[257], [13, 29], [7, 71]]⟩,
  ⟨[3, 5], 1, 4, 10, [[2, 17], [7, 7], [2, 2, 2, 2, 2, 2]]⟩,
  ⟨[5], 2, 1, 0, [[41], [2, 23], [3, 17], [2, 2, 2, 7]]⟩,
  ⟨[2, 5, 5], 1, 47, 0, [[197], [13, 19], [3, 3, 3, 11], [347]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[5, 7], [43], [3, 17], [59]]⟩,
  ⟨[5, 5], 0, 23, 0, [[23], [2, 2, 2, 2, 3], [73]]⟩,
  ⟨[2, 5, 5], 4, 21, 0, [[3, 257], [821], [13, 67], [3, 307]]⟩,
  ⟨[5, 5], 1, 19, 0, [[7, 17], [2, 2, 2, 2, 3, 3], [13, 13]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩,
  ⟨[2, 5, 5], 0, 39, 0, [[3, 13], [89], [139], [3, 3, 3, 7]]⟩,
  ⟨[3, 5], 1, 13, 10, [[2, 2, 7], [43], [2, 29], [73]]⟩,
  ⟨[3, 5], 1, 1, 10, [[31], [2, 23], [61], [2, 2, 19]]⟩,
  ⟨[2, 5, 5], 4, 1, 0, [[3, 3, 89], [23, 37], [17, 53], [3, 317]]⟩,
  ⟨[5, 5], 1, 16, 0, [[2, 2, 29], [3, 47], [2, 83], [191]]⟩,
  ⟨[2, 5], 3, 3, 0, [[3, 41], [7, 19], [11, 13], [3, 3, 17]]⟩,
  ⟨[2, 2, 2, 3, 5], 6, 103, 40, [[43, 61], [13, 211], [7, 409], [19, 157]]⟩,
  ⟨[2, 5], 0, 9, 0, [[3, 3], [19], [29]]⟩,
  ⟨[3, 5], 6, 4, 10, [[11, 29], [2, 167], [349], [2, 2, 7, 13]]⟩,
  ⟨[2, 3], 1, 1, 4, [[13], [19], [5, 5]]⟩,
  ⟨[5, 5], 3, 24, 0, [[13, 23], [2, 2, 3, 3, 3, 3], [349], [2, 11, 17]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 3, 5], 3, 22, 10, [[2, 7, 23], [2, 2, 2, 2, 2, 11], [2, 191], [2, 2, 103]]⟩,
  ⟨[2, 3], 4, 2, 2, [[2, 43], [2, 2, 23], [2, 7, 7], [2, 2, 2, 13]]⟩,
  ⟨[5], 1, 4, 0, [[2, 2, 2, 3], [29], [2, 17]]⟩,
  ⟨[5, 5], 6, 14, 0, [[19, 31], [2, 307], [3, 3, 71], [2, 2, 2, 83]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 1, 37, 0, [[157], [197], [3, 79], [277]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[5, 5], 0, 17, 0, [[17], [2, 3, 7], [67], [2, 2, 23]]⟩,
  ⟨[2, 2, 5, 5], 0, 29, 0, [[29], [3, 43], [229], [7, 47]]⟩,
  ⟨[5, 5], 0, 12, 0, [[2, 2, 3], [37], [2, 31], [3, 29]]⟩,
  ⟨[2, 2, 5, 5], 0, 17, 0, [[17], [3, 3, 13], [7, 31], [317]]⟩,
  ⟨[2, 2, 2, 3, 5], 3, 65, 80, [[5, 229], [5, 11, 23], [5, 277], [5, 7, 43]]⟩,
  ⟨[2, 2, 2, 5], 6, 1, 0, [[3, 307], [31, 31], [7, 11, 13], [3, 347]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_380Cert : Cert := .force 19 17 131200 (.force 20 41 2199023255552 (.split 3 8 (.force 13 7 128 (.force 21 13 8193 (.force 32 19 524288 (.force 4 59 576460752303423489 (.force 28 11 2048 (.force 9 83 9671406556917033397649409 (.force 34 37 137438953472 (.close 41)))))))) (.split 7 129 (.force 1 59 576460752303423488 (.force 14 23 8388608 (.force 5 29 536870913 (.force 16 43 8796093022209 (.force 8 89 618970019642690137449562112 (.force 30 19 524288 (.force 4 13 8193 (.close 36)))))))) (.force 6 23 8388609 (.force 17 73 9444732965739290427392 (.force 37 29 536870913 (.force 24 43 8796093022209 (.force 8 89 618970019642690137449562112 (.force 30 19 524288 (.force 43 67 147573952589676412928 (.force 39 31 2147483648 (.force 25 61 2305843009213693953 (.force 22 79 604462909807314587353089 (.force 45 37 137438953472 (.split 11 2049 (.force 10 13 8193 (.close 42)) (.force 9 83 9671406556917033397649408 (.split 13 8192 (.force 4 59 576460752303423489 (.force 2 139 696898287454081973172991196020261297061888 (.close 23))) (.force 7 103 10141204801825835211973625643009 (.force 11 211 3291009114642412084309938365114701009965471731267159726697218049 (.force 33 349 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277312 (.force 31 167 187072209578355573530071658587684226515959365500928 (.force 0 409 1322111937580497197903830616065542079656809365928562438569297590548811582472622691650378420879430569695182424050046716608512 (.force 29 157 182687704666362864775460604089535377456991567873 (.force 35 191 3138550867693340381917894711603833208051177722232017256449 (.force 27 47 140737488355328 (.force 44 229 862718293348820473429344482784628181556388621521298319395315527974912 (.force 46 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867072 (.force 26 53 9007199254740993 (.force 47 277 242833611528216133864932738352939863330300854881517440156476551217363035650651062273 (.force 40 197 200867255532373784442745261542645325315275374222849104412672 (.force 15 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819329 (.force 48 307 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864128 (.force 38 71 2361183241434822606848 (.force 3 821 13983839803942852150595109342614667231797724205161451430391332862456574221363722734055314582922181823940116947860839707067576592166539734717014172871857704892828551908192974659309961553456532605588398441519406859119106715628289835749686907766833152 (.force 12 257 231584178474632390847141970017375815706539969331281128078915168015826259279872 (.close 18))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_380Ok : verify 2 380 385 w2_380 w2_380Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_385 : List Row := [
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[2, 3], 2, 2, 2, [[2, 2, 11], [2, 5, 5], [2, 2, 2, 7], [2, 31]]⟩,
  ⟨[2, 2, 2, 5], 0, 13, 0, [[13], [53], [3, 31], [7, 19]]⟩,
  ⟨[2, 5], 3, 3, 0, [[3, 41], [7, 19], [11, 13], [3, 3, 17]]⟩,
  ⟨[5, 5, 5], 0, 124, 0, [[2, 2, 31], [3, 83], [2, 11, 17]]⟩,
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[5, 5, 5], 0, 119, 0, [[7, 17], [2, 2, 61], [3, 3, 41]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 2, 5, 5], 1, 29, 0, [[3, 11, 13], [23, 23], [17, 37], [3, 3, 3, 3, 3, 3]]⟩,
  ⟨[3], 1, 1, 1, [[2, 5], [13], [2, 2, 2, 2], [19]]⟩,
  ⟨[2, 2, 2, 5], 1, 9, 0, [[13, 13], [11, 19], [3, 83], [17, 17]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5], [29]]⟩,
  ⟨[2], 5, 1, 0, [[3, 13], [41], [43], [3, 3, 5]]⟩,
  ⟨[5, 5, 5], 3, 13, 0, [[17, 89], [2, 3, 3, 7, 13], [41, 43], [2, 2, 2, 2, 2, 59]]⟩,
  ⟨[5, 5], 1, 8, 0, [[2, 2, 3, 3, 3], [7, 19], [2, 79], [3, 61]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[2, 2], 2, 2, 0, [[2, 17], [2, 19], [2, 3, 7], [2, 23]]⟩,
  ⟨[2, 5, 5], 1, 4, 0, [[2, 2, 3, 17], [2, 127], [2, 2, 2, 2, 19], [2, 3, 59]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[2, 2, 2, 5], 0, 9, 0, [[3, 3], [7, 7], [89], [3, 43]]⟩,
  ⟨[2, 5], 0, 1, 0, [[], [11], [3, 7], [31]]⟩,
  ⟨[3, 5], 1, 4, 10, [[2, 17], [7, 7], [2, 2, 2, 2, 2, 2]]⟩,
  ⟨[2, 2, 2, 5], 0, 39, 0, [[3, 13], [79], [7, 17]]⟩,
  ⟨[2, 5], 0, 9, 0, [[3, 3], [19], [29]]⟩,
  ⟨[5, 5, 5], 0, 2, 0, [[2], [127], [2, 2, 3, 3, 7], [13, 29]]⟩,
  ⟨[2, 2, 2], 1, 5, 0, [[37], [3, 3, 5], [53], [61]]⟩,
  ⟨[5], 1, 4, 0, [[2, 2, 2, 3], [29], [2, 17]]⟩,
  ⟨[2, 2, 5, 5], 0, 61, 0, [[61], [7, 23], [3, 3, 29], [19, 19]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_385Cert : Cert := .force 0 41 2199023255552 (.split 3 8 (.force 2 37 137438953473 (.force 3 13 8193 (.force 10 11 2176 (.force 16 43 8796093022209 (.force 25 17 131073 (.force 11 7 128 (.force 6 19 524289 (.force 9 61 2305843009213693953 (.force 13 83 9671406556917033397649409 (.force 7 31 2147483649 (.close 24))))))))))) (.split 13 8192 (.force 16 43 8796093022209 (.force 23 89 618970019642690137449562112 (.split 7 128 (.force 22 29 536870913 (.force 27 19 524288 (.force 14 59 576460752303423489 (.force 17 17 131072 (.force 20 23 8388609 (.force 21 127 170141183460469231731687303715884105728 (.close 28))))))) (.split 19 524288 (.force 14 59 576460752303423489 (.force 32 17 131073 (.force 15 29 536870912 (.close 30)))) (.force 27 29 536870912 (.force 30 17 131072 (.force 9 61 2305843009213693953 (.force 8 31 2147483649 (.force 4 11 2049 (.close 24)))))))))) (.force 12 19 524288 (.split 7 128 (.split 61 2305843009213693952 (.force 9 17 131072 (.force 20 23 8388609 (.force 19 11 2048 (.force 10 37 137438953472 (.force 13 83 9671406556917033397649408 (.force 7 31 2147483649 (.force 5 53 9007199254740992 (.close 29)))))))) (.force 8 31 2147483649 (.force 5 53 9007199254740992 (.force 18 79 604462909807314587353089 (.force 26 17 131073 (.force 30 29 536870913 (.force 31 23 8388609 (.force 1 11 2049 (.close 19))))))))) (.split 11 2048 (.force 4 31 2147483648 (.force 8 61 2305843009213693952 (.force 9 17 131073 (.force 13 83 9671406556917033397649408 (.force 15 29 536870912 (.close 30)))))) (.force 10 37 137438953472 (.force 11 17 131073 (.force 15 29 536870912 (.close 30)))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_385Ok : verify 2 385 390 w2_385 w2_385Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_390 : List Row := [
  ⟨[2, 2, 2, 3], 1, 19, 16, [[43], [67], [7, 13], [5, 23]]⟩,
  ⟨[2, 5], 4, 7, 0, [[157], [167], [3, 59], [11, 17]]⟩,
  ⟨[2, 2, 3, 5], 6, 37, 40, [[1297], [23, 59], [13, 109], [7, 211]]⟩,
  ⟨[3], 1, 1, 1, [[2, 5], [13], [2, 2, 2, 2], [19]]⟩,
  ⟨[2, 3, 5], 3, 2, 20, [[2, 151], [2, 2, 83], [2, 181]]⟩,
  ⟨[5, 5], 0, 13, 0, [[13], [2, 19], [3, 3, 7], [2, 2, 2, 11]]⟩,
  ⟨[2, 2, 2, 5], 0, 13, 0, [[13], [53], [3, 31], [7, 19]]⟩,
  ⟨[2, 3], 1, 5, 2, [[17], [23], [29], [5, 7]]⟩,
  ⟨[2, 5], 1, 9, 0, [[7, 7], [59], [3, 23]]⟩,
  ⟨[5, 5], 0, 12, 0, [[2, 2, 3], [37], [2, 31], [3, 29]]⟩,
  ⟨[3, 5], 1, 4, 10, [[2, 17], [7, 7], [2, 2, 2, 2, 2, 2]]⟩,
  ⟨[3, 5], 4, 7, 10, [[2, 101], [7, 31], [2, 2, 2, 29], [13, 19]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[5, 5], 0, 23, 0, [[23], [2, 2, 2, 2, 3], [73]]⟩,
  ⟨[5, 5], 0, 11, 0, [[11], [2, 2, 3, 3], [61], [2, 43]]⟩,
  ⟨[2, 5], 0, 1, 0, [[], [11], [3, 7], [31]]⟩,
  ⟨[5, 5], 0, 1, 0, [[], [2, 13], [3, 17], [2, 2, 19]]⟩,
  ⟨[3, 5, 5], 2, 11, 50, [[461], [2, 2, 2, 67], [13, 47]]⟩,
  ⟨[2, 2, 3], 4, 4, 4, [[2, 2, 43], [2, 2, 2, 23], [2, 2, 7, 7], [2, 2, 2, 2, 13]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[2, 3], 2, 2, 2, [[2, 2, 11], [2, 5, 5], [2, 2, 2, 7], [2, 31]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23], [31]]⟩,
  ⟨[2, 2, 2, 5], 0, 31, 0, [[31], [71], [3, 37], [151]]⟩,
  ⟨[2, 5], 4, 5, 0, [[3, 5, 11], [5, 5, 7], [5, 37], [3, 5, 13]]⟩,
  ⟨[2, 2, 2, 5], 0, 27, 0, [[3, 3, 3], [67], [107], [3, 7, 7]]⟩,
  ⟨[2, 5], 4, 6, 0, [[2, 83], [2, 2, 2, 2, 11], [2, 3, 31]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13]]⟩,
  ⟨[2, 2, 2, 5], 5, 20, 0, [[2, 2, 5, 41], [2, 2, 5, 43], [2, 2, 3, 3, 5, 5], [2, 2, 5, 47]]⟩,
  ⟨[5, 5], 3, 2, 0, [[2, 151], [3, 109], [2, 2, 2, 2, 2, 11], [13, 29]]⟩,
  ⟨[2, 5], 5, 4, 0, [[2, 2, 3, 17], [2, 107], [2, 2, 2, 2, 2, 7], [2, 3, 3, 13]]⟩,
  ⟨[5], 3, 1, 0, [[61], [2, 3, 11], [71], [2, 2, 19]]⟩,
  ⟨[2, 2, 2, 5], 1, 21, 0, [[181], [13, 17], [3, 3, 29], [7, 43]]⟩,
  ⟨[3, 5], 2, 14, 5, [[2, 2, 2, 13], [7, 17], [2, 67], [149]]⟩,
  ⟨[2, 2, 2, 5], 1, 9, 0, [[13, 13], [11, 19], [3, 83], [17, 17]]⟩,
  ⟨[2, 2, 2], 1, 5, 0, [[37], [3, 3, 5], [53], [61]]⟩,
  ⟨[2, 2, 3], 2, 1, 4, [[5, 17], [97], [109], [11, 11]]⟩,
  ⟨[2, 2, 2], 3, 5, 0, [[101], [109], [3, 3, 13], [5, 5, 5]]⟩,
  ⟨[5, 5], 0, 14, 0, [[2, 7], [3, 13], [2, 2, 2, 2, 2, 2], [89]]⟩,
  ⟨[2, 2, 2, 5], 6, 3, 0, [[3, 3, 107], [17, 59], [7, 149], [3, 19, 19]]⟩,
  ⟨[2, 2], 2, 2, 0, [[2, 17], [2, 19], [2, 3, 7], [2, 23]]⟩,
  ⟨[3, 5, 5], 6, 2, 50, [[19, 83], [2, 2, 7, 59], [11, 157], [2, 17, 53]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩,
  ⟨[2, 2, 2, 5], 6, 26, 0, [[2, 11, 43], [2, 17, 29], [2, 3, 3, 3, 19], [2, 13, 41]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[3, 5, 5], 1, 71, 50, [[2, 73], [13, 17], [2, 2, 2, 37], [7, 53]]⟩,
  ⟨[5, 5], 1, 21, 0, [[11, 11], [2, 73], [3, 3, 19]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 2, 2], 6, 3, 0, [[3, 5, 13], [7, 29], [211], [3, 73]]⟩,
  ⟨[3, 5, 5], 1, 28, 25, [[11, 23], [2, 2, 2, 41], [13, 31], [2, 239]]⟩,
  ⟨[2, 5, 5], 0, 7, 0, [[7], [3, 19], [107], [157]]⟩,
  ⟨[3, 5, 5], 4, 22, 25, [[31, 37], [2, 13, 47], [1297]]⟩,
  ⟨[5, 5], 1, 19, 0, [[7, 17], [2, 2, 2, 2, 3, 3], [13, 13], [2, 97]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[3, 5], 1, 10, 10, [[5, 5], [2, 2, 2, 5], [5, 11], [2, 5, 7]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3], [7, 11]]⟩,
  ⟨[2, 2, 5], 1, 5, 0, [[5, 17], [3, 5, 7], [5, 5, 5], [5, 29]]⟩,
  ⟨[2, 5, 5], 5, 7, 0, [[19, 53], [7, 151], [3, 3, 3, 41], [13, 89]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[2, 2, 3], 2, 2, 8, [[2, 37], [2, 43], [2, 7, 7]]⟩,
  ⟨[2, 2], 2, 3, 0, [[5, 7], [3, 13], [43], [47]]⟩,
  ⟨[2, 2, 2], 5, 7, 0, [[3, 53], [167], [5, 5, 7], [3, 61]]⟩,
  ⟨[5, 5], 2, 14, 0, [[2, 107], [239], [2, 2, 2, 3, 11], [17, 17]]⟩,
  ⟨[5], 1, 4, 0, [[2, 2, 2, 3], [29], [2, 17], [3, 13]]⟩,
  ⟨[2, 2, 2, 5], 3, 12, 0, [[2, 2, 3, 41], [2, 2, 7, 19], [2, 2, 11, 13], [2, 2, 3, 3, 17]]⟩,
  ⟨[2, 3, 5], 1, 17, 20, [[47], [7, 11], [107], [137]]⟩,
  ⟨[3, 5, 5], 1, 74, 50, [[149], [2, 2, 2, 2, 2, 7], [13, 23], [2, 11, 17]]⟩,
  ⟨[2, 5, 5], 2, 11, 0, [[3, 137], [461], [7, 73], [3, 11, 17]]⟩,
  ⟨[5], 3, 3, 0, [[3, 3, 7], [2, 2, 17], [73], [2, 3, 13]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_390Cert : Cert := .force 57 41 2199023255552 (.split 3 8 (.force 10 17 131073 (.force 12 13 8193 (.force 46 37 137438953473 (.force 26 11 2176 (.force 53 7 128 (.force 15 31 2147483648 (.force 55 29 536870912 (.force 58 43 8796093022208 (.force 14 61 2305843009213693952 (.force 27 47 140737488355329 (.force 42 19 524288 (.close 63)))))))))))) (.split 13 8192 (.split 7 128 (.force 19 29 536870913 (.split 17 131073 (.force 16 19 524288 (.force 29 107 162259276829213363391578010288129 (.force 24 67 147573952589676412928 (.force 43 59 576460752303423489 (.force 8 23 8388608 (.force 21 31 2147483649 (.force 38 149 713623846352979940529142984724747568191373313 (.force 54 11 2048 (.close 65))))))))) (.force 51 97 158456325028528675187087900673 (.force 35 109 649037107316853453566312041152512 (.force 36 101 2535301200456458802993406410753 (.split 11 2048 (.split 19 524289 (.force 11 31 2147483648 (.force 9 37 137438953472 (.force 21 23 8388609 (.force 8 59 576460752303423488 (.force 13 73 9444732965739290427392 (.close 45)))))) (.force 33 83 9671406556917033397649408 (.force 39 23 8388609 (.force 8 59 576460752303423488 (.close 43))))) (.split 31 2147483649 (.force 11 19 524288 (.force 39 23 8388609 (.force 8 59 576460752303423488 (.close 43)))) (.force 9 37 137438953472 (.force 21 23 8388609 (.force 8 59 576460752303423488 (.force 13 73 9444732965739290427392 (.force 25 83 9671406556917033397649409 (.force 33 19 524288 (.close 43)))))))))))))) (.split 17 131073 (.force 16 19 524288 (.force 43 59 576460752303423489 (.force 8 23 8388608 (.force 51 97 158456325028528675187087900673 (.force 55 29 536870912 (.close 62)))))) (.force 41 59 576460752303423488 (.force 43 19 524289 (.force 45 73 9444732965739290427393 (.force 13 23 8388608 (.force 7 29 536870913 (.split 11 2048 (.force 20 31 2147483648 (.force 9 37 137438953472 (.close 23))) (.force 15 31 2147483648 (.force 9 37 137438953472 (.force 11 101 2535301200456458802993406410752 (.force 25 83 9671406556917033397649409 (.close 33))))))))))))) (.force 3 19 524288 (.split 7 129 (.force 5 11 2049 (.force 15 31 2147483648 (.force 25 83 9671406556917033397649409 (.force 26 37 137438953472 (.force 52 23 8388608 (.force 18 43 8796093022208 (.force 14 61 2305843009213693952 (.force 27 47 140737488355329 (.force 30 71 2361183241434822606849 (.force 34 53 9007199254740993 (.force 42 29 537001985 (.force 7 17 131073 (.close 55))))))))))))) (.force 37 89 618970019642690137449562112 (.split 23 8388608 (.force 18 43 8796093022208 (.force 21 31 2147483649 (.force 6 53 9007199254740992 (.force 27 47 140737488355329 (.force 39 17 131073 (.split 11 2049 (.force 14 61 2305843009213693952 (.force 30 71 2361183241434822606849 (.force 34 37 137438953473 (.force 22 151 2854495385411919762116571938898990272765493248 (.force 42 29 536870913 (.force 11 101 2535301200456458802993406410752 (.force 31 181 3064991081731777716716694054300618367237478244367204352 (.force 4 83 9671406556917033397649408 (.force 54 67 147573952589676412929 (.force 24 107 162259276829213363391578010288128 (.force 32 149 713623846352979940529142984724747568191373313 (.force 49 157 182687704666362864775460604089535377456991567873 (.force 40 59 576460752303423489 (.force 1 167 187072209578355573530071658587684226515959365500928 (.close 60))))))))))))))) (.force 26 37 137438953472 (.force 33 83 9671406556917033397649408 (.force 34 61 2305843009213693953 (.force 44 73 9444732965739290427393 (.force 48 239 883423532389192164791648750371459257913741948437809479060803100646309889 (.force 61 107 162259276829213363391578010288129 (.force 24 67 147573952589676412928 (.force 17 461 5954262829429611647380060634218533145425030026750509549825967711687797048224955787888157087447151129073766576998532529631515456541611261952 (.force 64 137 174224571863520493293247799005065324265472 (.close 66)))))))))))))))) (.force 8 59 576460752303423488 (.force 13 73 9444732965739290427392 (.force 52 11 2048 (.force 26 37 137438953472 (.force 33 83 9671406556917033397649408 (.force 67 17 131073 (.force 44 53 9007199254740993 (.force 6 31 2147483648 (.force 56 151 2854495385411919762116571938898990272765493248 (.force 65 149 713623846352979940529142984724747568191373312 (.force 32 67 147573952589676412928 (.force 0 43 8796093022209 (.force 42 29 536870913 (.force 28 109 649037107316853453566312041152512 (.force 47 211 3291009114642412084309938365114701009965471731267159726697218049 (.force 2 1297 2728376977238104232932210200376530839434759306547483064485573387984203431195013361962120496213478391111331771568431040506464453590600506384879427677238675574075983006109327778322365376013686158255183474340053597870278227302166948444101017962922183305915884866191008944236374677265647037229622842331213018391397852041220068744022834672758412549522207767196122978900959745947914251463318044673 (.force 50 47 140737488355329 (.close 59))))))))))))))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_390Ok : verify 2 390 392 w2_390 w2_390Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_392 : List Row := [
  ⟨[5, 5], 0, 14, 0, [[2, 7], [3, 13], [2, 2, 2, 2, 2, 2], [89]]⟩,
  ⟨[2, 5], 2, 1, 0, [[3, 3, 3, 3], [7, 13], [101], [3, 37]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[2, 2, 3, 5], 2, 5, 20, [[5, 5, 17], [5, 97], [5, 109], [5, 11, 11]]⟩,
  ⟨[5, 5, 5], 3, 36, 0, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [11, 151], [2, 19, 47], [3, 7, 7, 13]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3], [7, 11]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[5, 5, 5], 0, 17, 0, [[17], [2, 71], [3, 89], [2, 2, 2, 7, 7]]⟩,
  ⟨[3, 5], 1, 4, 10, [[2, 17], [7, 7], [2, 2, 2, 2, 2, 2]]⟩,
  ⟨[5, 5], 1, 19, 0, [[7, 17], [2, 2, 2, 2, 3, 3], [13, 13], [2, 97]]⟩,
  ⟨[5, 5], 1, 23, 0, [[3, 41], [2, 2, 37], [173]]⟩,
  ⟨[5], 1, 3, 0, [[23], [2, 2, 7], [3, 11], [2, 19]]⟩,
  ⟨[2, 2, 5], 0, 17, 0, [[17], [37], [3, 19], [7, 11]]⟩,
  ⟨[2, 2, 2, 5], 6, 26, 0, [[2, 11, 43], [2, 17, 29], [2, 3, 3, 3, 19], [2, 13, 41]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[2, 2, 3], 4, 5, 8, [[7, 23], [173], [5, 37], [197]]⟩,
  ⟨[2, 5], 1, 9, 0, [[7, 7], [59], [3, 23]]⟩,
  ⟨[2, 2, 5, 5], 0, 61, 0, [[61], [7, 23], [3, 3, 29], [19, 19]]⟩,
  ⟨[5, 5], 0, 1, 0, [[], [2, 13], [3, 17], [2, 2, 19]]⟩,
  ⟨[2, 2, 2], 1, 7, 0, [[3, 13], [47], [5, 11], [3, 3, 7]]⟩,
  ⟨[5, 5], 0, 21, 0, [[3, 7], [2, 23], [71], [2, 2, 2, 2, 2, 3]]⟩,
  ⟨[3], 1, 1, 1, [[2, 5], [13], [2, 2, 2, 2], [19]]⟩,
  ⟨[5], 6, 3, 0, [[2, 59], [3, 41], [2, 2, 2, 2, 2, 2, 2], [7, 19]]⟩,
  ⟨[2, 5], 2, 7, 0, [[3, 29], [97], [107], [3, 3, 13]]⟩,
  ⟨[2, 3], 2, 2, 2, [[2, 2, 11], [2, 5, 5], [2, 2, 2, 7], [2, 31]]⟩,
  ⟨[2, 2, 2], 3, 5, 0, [[101], [109], [3, 3, 13], [5, 5, 5]]⟩,
  ⟨[5, 5], 1, 22, 0, [[2, 61], [3, 7, 7], [2, 2, 43]]⟩,
  ⟨[2, 2, 2, 5], 0, 39, 0, [[3, 13], [79], [7, 17]]⟩,
  ⟨[5], 2, 1, 0, [[41], [2, 23], [3, 17], [2, 2, 2, 7]]⟩,
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[2, 3, 5], 0, 3, 0, [[3], [3, 11], [3, 3, 7], [3, 31]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5], [29]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩,
  ⟨[3], 4, 2, 2, [[41], [2, 2, 11], [47], [2, 5, 5]]⟩,
  ⟨[5, 5, 5], 1, 82, 0, [[2, 3, 97], [7, 101], [2, 2, 2, 2, 2, 2, 13], [3, 11, 29]]⟩,
  ⟨[2, 2, 5], 0, 11, 0, [[11], [31], [3, 17], [71]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[2, 3, 5], 1, 4, 10, [[2, 47], [2, 2, 31], [2, 7, 11], [2, 2, 2, 23]]⟩,
  ⟨[2, 5], 3, 3, 0, [[3, 41], [7, 19], [11, 13], [3, 3, 17]]⟩,
  ⟨[5, 5], 1, 24, 0, [[3, 3, 11], [2, 2, 31], [149], [2, 3, 29]]⟩,
  ⟨[5, 5, 5], 0, 119, 0, [[7, 17], [2, 2, 61], [3, 3, 41]]⟩,
  ⟨[2, 2, 2], 2, 7, 0, [[3, 3, 7], [71], [79], [3, 29]]⟩,
  ⟨[2, 2, 2], 3, 3, 0, [[3, 3, 11], [107], [5, 23], [3, 41]]⟩,
  ⟨[5, 5], 2, 22, 0, [[197], [2, 3, 37], [13, 19], [2, 2, 2, 2, 17]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[2, 3, 5], 1, 2, 20, [[2, 31], [2, 2, 23], [2, 61], [2, 2, 2, 19]]⟩,
  ⟨[2, 3], 4, 2, 2, [[2, 2, 23], [2, 7, 7], [2, 2, 2, 13], [2, 5, 11]]⟩,
  ⟨[3, 5], 2, 14, 5, [[2, 2, 2, 13], [7, 17], [2, 67], [149]]⟩,
  ⟨[2, 2, 5, 5], 1, 4, 0, [[2, 2, 101], [2, 2, 2, 3, 3, 7], [2, 2, 151], [2, 2, 2, 2, 2, 2, 11]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_392Cert : Cert := .force 14 41 2199023255552 (.split 3 8 (.force 6 37 137438953473 (.force 8 17 131073 (.force 10 173 11972621413014756705924586149611790497021399392059392 (.force 36 13 8193 (.split 7 129 (.force 9 97 158456325028528675187087900673 (.force 28 23 8388608 (.force 15 197 200867255532373784442745261542645325315275374222849104412673 (.force 16 59 576460752303423488 (.force 43 19 524288 (.close 44)))))) (.force 31 29 536870912 (.force 40 61 2305843009213693953 (.split 11 2048 (.force 33 47 140737488355329 (.split 19 524288 (.force 29 31 2147483648 (.force 35 71 2361183241434822606849 (.force 20 23 8388609 (.close 37)))) (.force 13 43 8796093022208 (.force 43 197 200867255532373784442745261542645325315275374222849104412672 (.force 15 23 8388608 (.force 16 59 576460752303423488 (.force 20 71 2361183241434822606848 (.force 35 31 2147483649 (.close 46))))))))) (.force 19 47 140737488355329 (.force 30 31 2147483648 (.force 38 19 524289 (.force 11 23 8388609 (.force 13 43 8796093022209 (.force 15 197 200867255532373784442745261542645325315275374222849104412673 (.close 43))))))))))))))) (.split 13 8192 (.split 7 129 (.split 17 131073 (.force 9 97 158456325028528675187087900673 (.force 18 19 524288 (.force 22 59 576460752303423488 (.close 44)))) (.force 28 23 8388608 (.force 40 61 2305843009213693953 (.split 11 2049 (.force 30 31 2147483648 (.force 29 19 524288 (.force 22 59 576460752303423488 (.close 44)))) (.force 24 31 2147483648 (.force 29 19 524288 (.force 12 37 137438953473 (.force 22 59 576460752303423488 (.close 44))))))))) (.force 45 29 536870913 (.split 17 131073 (.force 18 19 524288 (.force 40 61 2305843009213693953 (.force 17 23 8388609 (.force 16 59 576460752303423488 (.close 44))))) (.force 9 97 158456325028528675187087900673 (.force 3 109 649037107316853453566312041152512 (.force 25 101 2535301200456458802993406410753 (.force 1 37 137438953472 (.force 34 11 2049 (.force 12 19 524289 (.force 19 47 140737488355329 (.force 4 151 2854495385411919762116571938898990272765493249 (.close 49)))))))))))) (.force 21 19 524288 (.split 7 128 (.force 0 89 618970019642690137449562112 (.split 11 2048 (.force 47 23 8388609 (.force 16 59 576460752303423488 (.force 42 107 162259276829213363391578010288129 (.split 17 131073 (.force 32 31 2147483648 (.force 29 61 2305843009213693952 (.close 40))) (.force 7 71 2361183241434822606848 (.force 9 97 158456325028528675187087900673 (.force 3 109 649037107316853453566312041152512 (.force 23 29 536870912 (.force 27 79 604462909807314587353088 (.close 41)))))))))) (.force 2 23 8388608 (.split 17 131073 (.force 40 61 2305843009213693953 (.force 17 29 536870912 (.force 13 43 8796093022209 (.force 29 31 2147483649 (.force 5 67 147573952589676412929 (.force 37 47 140737488355329 (.force 39 149 713623846352979940529142984724747568191373312 (.close 48)))))))) (.force 7 71 2361183241434822606848 (.force 9 97 158456325028528675187087900673 (.force 3 109 649037107316853453566312041152512 (.force 12 37 137438953473 (.force 27 79 604462909807314587353088 (.force 41 29 536870913 (.force 13 43 8796093022209 (.force 17 61 2305843009213693952 (.close 26))))))))))))) (.force 22 59 576460752303423488 (.split 23 8388608 (.force 47 11 2049 (.force 30 31 2147483648 (.force 29 61 2305843009213693952 (.force 26 43 8796093022208 (.force 13 29 537001985 (.force 31 17 131072 (.close 40))))))) (.force 2 11 2048 (.force 24 31 2147483648 (.force 28 17 131073 (.force 9 97 158456325028528675187087900673 (.force 27 79 604462909807314587353088 (.force 29 61 2305843009213693952 (.close 46)))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_392Ok : verify 2 392 394 w2_392 w2_392Cert = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_394 : List Row := [
  ⟨[2, 2, 2], 3, 5, 0, [[101], [109], [3, 3, 13], [5, 5, 5]]⟩,
  ⟨[5, 5], 0, 24, 0, [[2, 2, 2, 3], [7, 7], [2, 37]]⟩,
  ⟨[2, 2], 1, 1, 0, [[17], [3, 7], [5, 5], [29]]⟩,
  ⟨[2, 2, 5, 5], 1, 93, 0, [[17, 29], [593], [3, 3, 7, 11]]⟩,
  ⟨[5, 5, 5], 2, 25, 0, [[5, 5, 41], [2, 5, 5, 23], [3, 5, 5, 17], [2, 2, 2, 5, 5, 7]]⟩,
  ⟨[5], 3, 2, 0, [[2, 31], [67], [2, 2, 2, 3, 3], [7, 11]]⟩,
  ⟨[2, 2, 5, 5], 0, 43, 0, [[43], [11, 13], [3, 3, 3, 3, 3], [7, 7, 7]]⟩,
  ⟨[2, 2, 2, 5], 0, 27, 0, [[3, 3, 3], [67], [107], [3, 7, 7]]⟩,
  ⟨[5, 5, 5], 0, 84, 0, [[2, 2, 3, 7], [11, 19], [2, 167], [3, 3, 3, 17]]⟩,
  ⟨[5, 5], 0, 13, 0, [[13], [2, 19], [3, 3, 7], [2, 2, 2, 11]]⟩,
  ⟨[5, 5], 1, 23, 0, [[3, 41], [2, 2, 37], [173]]⟩,
  ⟨[3, 5], 2, 7, 10, [[2, 41], [97], [2, 2, 2, 2, 7], [127]]⟩,
  ⟨[5, 5], 0, 9, 0, [[3, 3], [2, 17], [59], [2, 2, 3, 7]]⟩,
  ⟨[2, 2, 3], 4, 5, 8, [[7, 23], [173], [5, 37], [197]]⟩,
  ⟨[5, 5, 5], 0, 46, 0, [[2, 23], [3, 3, 19], [2, 2, 2, 37], [421]]⟩,
  ⟨[2, 2, 2], 0, 5, 0, [[5], [13], [3, 7], [29]]⟩,
  ⟨[5, 5], 0, 1, 0, [[], [2, 13], [3, 17], [2, 2, 19]]⟩,
  ⟨[3], 1, 1, 1, [[2, 5], [13], [2, 2, 2, 2], [19]]⟩,
  ⟨[5, 5], 1, 19, 0, [[7, 17], [2, 2, 2, 2, 3, 3], [13, 13], [2, 97]]⟩,
  ⟨[2, 5], 3, 3, 0, [[3, 41], [7, 19], [11, 13], [3, 3, 17]]⟩,
  ⟨[5, 5], 0, 3, 0, [[3], [2, 2, 7], [53], [2, 3, 13]]⟩,
  ⟨[2, 2, 5, 5], 0, 23, 0, [[23], [3, 41], [223], [17, 19]]⟩,
  ⟨[5], 0, 3, 0, [[3], [2, 2, 2], [13], [2, 3, 3]]⟩,
  ⟨[5, 5, 5], 3, 36, 0, [[2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [11, 151], [2, 19, 47], [3, 7, 7, 13]]⟩,
  ⟨[3, 5, 5], 2, 68, 50, [[443], [2, 7, 37], [593], [2, 2, 167]]⟩,
  ⟨[2, 2, 2, 5], 0, 16, 0, [[2, 2, 2, 2], [2, 2, 2, 7], [2, 2, 2, 2, 2, 3], [2, 2, 2, 17]]⟩,
  ⟨[5, 5, 5], 0, 122, 0, [[2, 61], [13, 19], [2, 2, 3, 31]]⟩,
  ⟨[3, 5], 2, 1, 10, [[7, 13], [2, 53], [11, 11], [2, 2, 2, 17]]⟩,
  ⟨[2, 2, 5], 0, 17, 0, [[17], [37], [3, 19], [7, 11]]⟩,
  ⟨[2, 2, 5, 5], 1, 29, 0, [[3, 11, 13], [23, 23], [17, 37], [3, 3, 3, 3, 3, 3]]⟩,
  ⟨[2, 2, 2, 5], 0, 39, 0, [[3, 13], [79], [7, 17]]⟩,
  ⟨[5], 4, 4, 0, [[79], [2, 2, 3, 7], [89], [2, 47]]⟩,
  ⟨[2, 2, 2], 0, 7, 0, [[7], [3, 5], [23], [31]]⟩,
  ⟨[2, 3], 1, 5, 2, [[17], [23], [29], [5, 7]]⟩,
  ⟨[2, 2, 5], 0, 2, 0, [[2], [2, 11], [2, 3, 7], [2, 31]]⟩,
  ⟨[3, 5, 5], 1, 23, 50, [[173], [2, 2, 2, 31], [17, 19]]⟩,
  ⟨[2, 2, 2], 1, 3, 0, [[5, 7], [43], [3, 17], [59]]⟩,
  ⟨[5, 5], 0, 12, 0, [[2, 2, 3], [37], [2, 31], [3, 29]]⟩,
  ⟨[2, 2, 2, 5], 0, 1, 0, [[], [41], [3, 3, 3, 3], [11, 11]]⟩,
  ⟨[2, 5], 0, 7, 0, [[7], [17], [3, 3, 3], [37]]⟩,
  ⟨[2, 2], 4, 3, 0, [[67], [71], [3, 5, 5], [79]]⟩,
  ⟨[5, 5], 0, 11, 0, [[11], [2, 2, 3, 3], [61], [2, 43]]⟩,
  ⟨[3, 5], 1, 1, 10, [[31], [2, 23], [61], [2, 2, 19]]⟩,
  ⟨[2, 2, 2, 5], 0, 9, 0, [[3, 3], [7, 7], [89], [3, 43]]⟩,
  ⟨[2, 2, 2], 1, 5, 0, [[37], [3, 3, 5], [53], [61]]⟩,
  ⟨[2, 2, 2, 5], 2, 30, 0, [[2, 5, 5, 7], [2, 3, 5, 13], [2, 5, 43], [2, 5, 47]]⟩,
  ⟨[5, 5], 4, 21, 0, [[2, 2, 3, 3, 11], [421], [2, 223], [3, 157]]⟩,
  ⟨[5, 5, 5], 1, 5, 0, [[5, 101], [2, 3, 3, 5, 7], [5, 151], [2, 2, 2, 2, 5, 11]]⟩,
  ⟨[2, 2, 2, 5], 0, 37, 0, [[37], [7, 11], [3, 3, 13], [157]]⟩,
  ⟨[3, 5, 5], 3, 49, 25, [[17, 47], [2, 19, 23], [13, 73], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]⟩,
  ⟨[3, 5], 6, 11, 5, [[11, 31], [2, 2, 89], [7, 53], [2, 193]]⟩,
  ⟨[2, 2, 5], 6, 13, 0, [[11, 43], [17, 29], [3, 3, 3, 19], [13, 41], [7, 79]]⟩,
  ⟨[5, 5, 5], 3, 75, 0, [[3, 3, 5, 5, 7], [2, 2, 5, 5, 17], [5, 5, 73], [2, 3, 5, 5, 13]]⟩,
  ⟨[2, 5], 0, 3, 0, [[3], [13], [23], [3, 11]]⟩,
  ⟨[2, 5, 5], 4, 36, 0, [[2, 2, 11, 19], [2, 443], [2, 2, 2, 3, 3, 13], [2, 17, 29]]⟩,
  ⟨[3, 5], 1, 11, 5, [[41], [2, 2, 2, 7], [71], [2, 43]]⟩,
  ⟨[2, 2], 2, 2, 0, [[2, 17], [2, 19], [2, 3, 7], [2, 23]]⟩,
  ⟨[3, 5, 5], 5, 1, 25, [[2, 23, 31], [19, 79], [2, 2, 2, 197], [13, 127]]⟩,
  ⟨[5], 5, 2, 0, [[2, 3, 17], [107], [2, 2, 2, 2, 7], [3, 3, 13]]⟩,
  ⟨[2, 2, 3], 2, 1, 4, [[5, 17], [97], [109], [11, 11]]⟩,
  ⟨[5, 5, 5], 0, 118, 0, [[2, 59], [3, 3, 3, 3, 3], [2, 2, 2, 2, 23], [17, 29]]⟩,
  ⟨[2, 3, 5], 1, 4, 10, [[2, 47], [2, 2, 31], [2, 7, 11], [2, 2, 2, 23]]⟩,
  ⟨[5, 5], 2, 22, 0, [[2, 3, 37], [13, 19], [2, 2, 2, 2, 17]]⟩,
  ⟨[2, 2, 5], 0, 19, 0, [[19], [3, 13], [59], [79]]⟩,
  ⟨[2, 5], 2, 1, 0, [[3, 3, 3, 3], [7, 13], [101], [3, 37]]⟩,
  ⟨[2, 2, 2], 1, 7, 0, [[3, 13], [47], [5, 11], [3, 3, 7]]⟩,
  ⟨[2, 2, 2], 6, 1, 0, [[193], [3, 67], [11, 19], [7, 31]]⟩,
  ⟨[3], 4, 1, 1, [[2, 23], [7, 7], [2, 2, 13], [5, 11]]⟩,
  ⟨[5, 5], 0, 14, 0, [[2, 7], [3, 13], [2, 2, 2, 2, 2, 2], [89]]⟩,
  ⟨[2, 2, 2, 5], 0, 13, 0, [[13], [53], [3, 31], [7, 19]]⟩,
  ⟨[5, 5, 5], 0, 62, 0, [[2, 31], [11, 17], [2, 2, 2, 3, 13], [19, 23]]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def w2_394Cert : Cert := .force 38 41 2199023255552 (.split 3 8 (.force 1 37 137438953473 (.force 10 173 11972621413014756705924586149611790497021399392059392 (.force 22 13 8193 (.split 7 128 (.force 25 17 131073 (.force 2 29 536870912 (.force 29 11 2049 (.force 19 19 524289 (.close 62))))) (.split 17 131072 (.force 27 53 9007199254740993 (.split 19 524289 (.force 35 31 2147483648 (.close 69)) (.force 9 11 2049 (.force 48 157 182687704666362864775460604089535377456991567872 (.force 56 23 8388609 (.force 14 421 5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465153 (.force 21 223 13479973333575319897333507543509815336818572211270286240551805124608 (.close 46)))))))) (.force 4 23 8388608 (.force 13 197 200867255532373784442745261542645325315275374222849104412673 (.force 18 97 158456325028528675187087900673 (.force 11 127 170141183460469231731687303715884105728 (.force 29 11 2049 (.force 19 19 524288 (.force 8 167 187072209578355573530071658587684226515959365500928 (.force 35 31 2147483648 (.force 48 157 182687704666362864775460604089535377456991567872 (.force 57 79 604462909807314587353088 (.force 63 59 576460752303423489 (.force 60 29 536870913 (.force 3 593 32418090381882757488378186435087196492284736189394038281216072888208225089163344893747711319899248392876545989150787415487462117776654494592866209641515341305165482839074293153792 (.force 24 443 22713710134237715329666368996500141698551292521478689383796568724394977753543685103943470334805111423773828800195818060422956300894209 (.close 54)))))))))))))))))))) (.split 13 8192 (.split 7 128 (.force 15 29 536870913 (.split 11 2048 (.force 29 37 137439084544 (.split 17 131073 (.force 3 593 32418090381882757488378186435087196492284736189394038281216072888208225089163344893747711319899248392876545989150787415487462117776654494592866209641515341305165482839074293153792 (.force 16 19 524288 (.close 62))) (.force 18 97 158456325028528675187087900673 (.force 37 31 2147483649 (.force 59 109 649037107316853453566312041152512 (.force 0 101 2535301200456458802993406410753 (.close 64))))))) (.force 65 47 140737488355329 (.split 19 524289 (.force 16 17 131072 (.force 18 97 158456325028528675187087900673 (.force 23 151 2854495385411919762116571938898990272765493249 (.force 47 101 2535301200456458802993406410752 (.force 0 109 649037107316853453566312041152513 (.close 59)))))) (.split 17 131073 (.force 58 107 162259276829213363391578010288129 (.force 7 67 147573952589676412928 (.force 5 31 2147483648 (.force 32 23 8388609 (.force 37 37 137438953472 (.close 62)))))) (.force 8 167 187072209578355573530071658587684226515959365500928 (.force 18 97 158456325028528675187087900673 (.force 28 37 137438953473 (.force 37 31 2147483649 (.force 5 67 147573952589676412929 (.force 7 107 162259276829213363391578010288128 (.force 56 23 8388609 (.force 14 421 5415370496329716522614090203404460358274291162843391748379842930887932241807862544999950011922147613471467208908991351228465153 (.force 59 109 649037107316853453566312041152512 (.force 0 101 2535301200456458802993406410753 (.close 64)))))))))))))))) (.force 20 53 9007199254740992 (.split 17 131073 (.force 2 29 536870912 (.force 16 19 524288 (.force 18 97 158456325028528675187087900673 (.force 39 37 137438953472 (.close 62))))) (.force 4 23 8388608 (.force 12 59 576460752303423488 (.force 33 29 536870913 (.force 36 43 8796093022209 (.force 6 11 2049 (.force 34 31 2147483648 (.force 37 37 137438953472 (.force 43 89 618970019642690137449562112 (.force 44 61 2305843009213693953 (.force 26 19 524288 (.force 35 173 11972621413014756705924586149611790497021399392059392 (.force 50 193 12554203470773361527671578846415332832204710888928069025792 (.force 55 71 2361183241434822606849 (.force 63 79 604462909807314587353089 (.force 40 67 147573952589676412928 (.close 66))))))))))))))))))) (.force 17 19 524288 (.split 7 128 (.force 68 89 618970019642690137449562112 (.split 11 2048 (.force 67 23 8388609 (.split 17 131073 (.force 70 31 2147483648 (.force 26 61 2305843009213693952 (.close 42))) (.force 18 97 158456325028528675187087900673 (.force 30 79 604462909807314587353088 (.force 31 47 140737488355328 (.force 49 73 9444732965739290427392 (.close 52))))))) (.force 29 37 137439084544 (.force 53 23 8388608 (.force 32 31 2147483649 (.force 5 67 147573952589676412929 (.force 7 107 162259276829213363391578010288128 (.force 56 17 131073 (.force 61 47 140737488355329 (.force 31 79 604462909807314587353089 (.force 40 71 2361183241434822606848 (.force 45 43 8796093022208 (.force 41 61 2305843009213693952 (.force 44 53 9007199254740993 (.close 69))))))))))))))) (.force 9 11 2049 (.force 6 43 8796093022208 (.force 29 37 137439084544 (.force 34 31 2147483648 (.force 26 61 2305843009213693952 (.force 42 23 8388608 (.split 17 131073 (.force 2 29 536870912 (.force 18 97 158456325028528675187087900673 (.force 30 79 604462909807314587353088 (.close 51)))) (.force 12 59 576460752303423488 (.close 36)))))))))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem w2_394Ok : verify 2 394 396 w2_394 w2_394Cert = true := by decide +kernel

end ShortCover.Parity

namespace ShortCover
open Parity

/-- Eliminate a factor two by testing both possible residues of q modulo 3. -/
theorem remove_two_792 {n q : ℕ} (hn : 3 ≤ n) (hq : 0 < q)
    (co : Nat.Coprime 10 q) (small : 100*q < 396*10^n)
    (idx : 2 * orderOf (10 : ZMod q) = q.totient)
    (cover : Covers n (2*q)) : Covers n q := by
  by_cases narrow : q < 3*10^n
  · exact remove_two_six (by omega) hq co narrow idx cover
  have big : 1000 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have hN : 10^n ≡ 1000 [MOD 3000] := by
    clear small cover narrow big
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [pow_succ]
      exact (ih.mul_right 10).trans (by decide)
  have odd : ¬ 2 ∣ q :=
    Nat.prime_two.coprime_iff_not_dvd.mp (co.of_dvd_left (by decide))
  obtain ⟨w, hw⟩ : 1000 ∣ 10^n := pow_dvd_pow 10 hn
  by_contra fail
  obtain ⟨i,hi⟩ := index_two_sign (by omega) co (by omega) cover idx fail
  have c3 : Nat.Coprime 3 q := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    intro h
    have d : q ∣ 10^i+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hi, neg_add_cancel]
    have bad : (10^i+1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (h.trans d)
    have one : 10^i ≡ 1 [MOD 3] := by
      simpa using (show 10 ≡ 1 [MOD 3] by decide).pow i
    change 10^i % 3 = 1 at one
    omega
  have tail := tail (by omega) (by omega : 2*10^n ≤ 2*q) cover
  have dp : 0 < orderOf (10 : ZMod q) :=
    Nat.pos_of_dvd_of_pos (dvd_of_mul_left_eq _ idx) (Nat.totient_pos.mpr hq)
  have miss : ¬ ∃ i : ℕ, 10^i ≡ 2 [MOD q] :=
    fun h => fail (cover_of_two (by omega) (by omega) dp tail h)
  obtain ⟨C,bound,one,two,five,mul,hit25⟩ :=
    color_exists (d:=2) (by decide) (by decide) hq co idx miss
  have hit (t s i : ℕ) (ct : t.Coprime q) (e : s ≡ t*(5*10^i) [MOD q]) :
      s.Coprime q ∧ C s = (C t+1)%2 := by
    have eq : s*5 ≡ t*(25*10^i) [MOD q] := by
      convert e.mul_right 5 using 1
      ring
    obtain ⟨cs,he⟩ := hit25 _ _ _ ct eq
    rw [mul _ _ cs,five] at he
    have := bound s
    exact ⟨(Nat.coprime_mul_iff_left.mp cs).1,by omega⟩
  have cop : Nat.Coprime 3000 q := Nat.coprime_mul_iff_left.mpr
    (show Nat.Coprime 3 q ∧ Nat.Coprime (10^3) q from ⟨c3,co.pow_left 3⟩)
  have nd := Nat.prime_three.coprime_iff_not_dvd.mp c3
  have cases : q*1 ≡ 1 [MOD 3] ∨ q*2 ≡ 1 [MOD 3] := by
    simp only [Nat.ModEq]; omega
  rcases cases with qr|qr
  · have useRow := @exclude q C bound one two five mul (10^n) 1
    by_cases h320 : 100*q < 320*10^n
    · exact @useRow 300 320 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_300Ok
    by_cases h340 : 100*q < 340*10^n
    · exact @useRow 320 340 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_320Ok
    by_cases h360 : 100*q < 360*10^n
    · exact @useRow 340 360 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_340Ok
    by_cases h380 : 100*q < 380*10^n
    · exact @useRow 360 380 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_360Ok
    by_cases h385 : 100*q < 385*10^n
    · exact @useRow 380 385 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_380Ok
    by_cases h390 : 100*q < 390*10^n
    · exact @useRow 385 390 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_385Ok
    by_cases h392 : 100*q < 392*10^n
    · exact @useRow 390 392 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_390Ok
    by_cases h394 : 100*q < 394*10^n
    · exact @useRow 392 394 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_392Ok
    exact @useRow 394 396 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w1_394Ok
  · have useRow := @exclude q C bound one two five mul (10^n) 2
    by_cases h320 : 100*q < 320*10^n
    · exact @useRow 300 320 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_300Ok
    by_cases h340 : 100*q < 340*10^n
    · exact @useRow 320 340 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_320Ok
    by_cases h360 : 100*q < 360*10^n
    · exact @useRow 340 360 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_340Ok
    by_cases h380 : 100*q < 380*10^n
    · exact @useRow 360 380 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_360Ok
    by_cases h385 : 100*q < 385*10^n
    · exact @useRow 380 385 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_380Ok
    by_cases h390 : 100*q < 390*10^n
    · exact @useRow 385 390 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_385Ok
    by_cases h392 : 100*q < 392*10^n
    · exact @useRow 390 392 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_390Ok
    by_cases h394 : 100*q < 394*10^n
    · exact @useRow 392 394 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_392Ok
    exact @useRow 394 396 big hN (by omega) (by omega) (by decide) cop qr tail hit _ _ w2_394Ok

theorem least_coprime_792 {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k)
    (small : 100*k < 792*10^n) (cover : Covers n k)
    (least : ∀ q : ℕ, 0 < q → Covers n q → k ≤ q) :
    Nat.Coprime 10 k := by
  rcases least_no_four (by omega) hk (by omega) cover least with co|⟨q,m,rfl,co,hm,_,idx⟩
  · exact co
  have hq : 0 < q := by omega
  have big : 1000 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have count := two_period (by omega) hq co cover
  have phi := Nat.totient_le q
  have two : m = 2 ∨ m = 3 := by
    by_contra ne
    have := Nat.mul_le_mul_right (orderOf (10 : ZMod q)) (show 4 ≤ m by omega)
    omega
  have h : Covers n q := by
    rcases two with rfl|rfl
    · exact remove_two_792 hn hq co (by omega) idx cover
    · exact remove_two_three (by omega) hq co (by omega) idx cover
  have := least q hq h
  omega

end ShortCover

open ShortCover in
theorem OMA.solution : OMA.R_oeis_a205989_R1_H2_R1_H2_R1.H2 := by
  intro n k hn hk small least
  have cover : Covers n k := least.1.2
  have minimal : ∀ j : ℕ, 0 < j → Covers n j → k ≤ j := fun j hj h => least.2 ⟨hj,h⟩
  refine ⟨?_,?_,?_⟩
  · rcases support_cases (by omega) hk small cover with h|⟨h,_⟩ <;> omega
  · intro short
    obtain ⟨co,ord,h⟩ := (covers_iff (by omega) hk short).mp cover
    exact ⟨by simpa using (orderOf_units (y:=ZMod.unitOfCoprime 10 co)).trans ord,h⟩
  · have shape : ∃ d q c : ℕ, k = d*q ∧ (d = 1 ∨ (d = 2 ∧ 792*10^n ≤ 100*k)) ∧
        Nat.Coprime 10 q ∧ 10^4 = d*c := by
      by_cases co : Nat.Coprime 10 k
      · exact ⟨1,k,10000,by simp,Or.inl rfl,co,by decide⟩
      obtain ⟨q,m,e,hq,_⟩ := (least_no_four (by omega) hk small cover minimal).resolve_left co
      have wide : 792*10^n ≤ 100*k := by
        by_contra! h
        exact co (least_coprime_792 (by omega) hk h cover minimal)
      exact ⟨2,q,5000,e,Or.inr ⟨rfl,wide⟩,hq,by decide⟩
    obtain ⟨d,q,c,rfl,hd,co,eq⟩ := shape
    obtain ⟨m,h1,h2,h3,h4⟩ := (shifted_criterion (by omega) (Nat.pos_of_mul_pos_right hk)
      (Nat.pos_of_mul_pos_left hk) eq small co).mp cover
    exact ⟨d,q,c,m,rfl,hd,co,eq,h1,h2,h3,h4⟩
