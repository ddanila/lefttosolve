import Mathlib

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
private theorem tail {n q : ℕ} (big : 10 ≤ 10^n) (hk : 2*10^n ≤ 2*q)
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

#print axioms covers_iff
#print axioms short_list
#print axioms halve
#print axioms least_coprime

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

#print axioms odd_classification
#print axioms three_factors
#print axioms split_order
#print axioms least_classification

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

#print axioms local_criterion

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

#print axioms decimal_split
#print axioms shifted_criterion
#print axioms remove_full
#print axioms least_split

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

private theorem two_period {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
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

#print axioms remove_four
#print axioms remove_five
#print axioms least_decimal_part
end ShortCover
