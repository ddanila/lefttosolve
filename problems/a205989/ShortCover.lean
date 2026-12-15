import Mathlib

/-!
A205989. An exact coverage criterion below twice the block count.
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
end ShortCover
