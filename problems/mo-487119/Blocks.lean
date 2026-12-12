import Mathlib

/-!
Prime-block obstruction for MO 487119.
Statement and finalB by @Hyvok, upstream blob a2cdcbb6d6.
walk_coprime by @Ha-Yo-Han following @Stackcalw, upstream blob 72b470f386.
Source: https://github.com/lefttosolve2/open-math-agents/blob/74282e4e35212598577523329b1f247d87875e07/reductions/mo-487119.R1.H2.R1.H2.R3.lean
-/
namespace OMA.S_mo_487119

/-- The final second coordinate after simultaneous updates from 1 through n - 1. -/
def finalB (n : ℕ) : ℕ :=
  ((List.range (n - 1)).foldl
    (fun s j =>
      let i := j + 1
      (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + i),
       s.2 + Nat.gcd (s.1 + n - i) (s.2 + i - 1)))
    (n, 1)).2

end OMA.S_mo_487119

namespace PrimeBlocks
open OMA.S_mo_487119
lemma walk_coprime {n j : ℕ} (W : ℕ → ℕ) (hW0 : W 0 = 1)
    (hWs : ∀ j, W (j+1) = W j + 1 + Nat.gcd (W j) n)
    (hn : 1 ≤ n) (hend : OMA.S_mo_487119.finalB n = n)
    (hj : j < n - 1) : Nat.Coprime (2*n-1+W j) (2*j+1) := by

  let f (n : ℕ) (s : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
     s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1))

  let fold (n j : ℕ) : ℕ × ℕ := (List.range j).foldl (f n) (n, 1)

  have fold_succ (n j : ℕ) : fold n (j + 1) = f n (fold n j) j := by
    simp [fold, List.range_succ, List.foldl_append]

  have snd_ge (n : ℕ) (_hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ (fold n j).2 := by
    intro j hj
    induction j with
    | zero =>
      simp [fold]
    | succ j ih =>
      rw [fold_succ]
      have ihv := ih (by omega)
      have hpos : 0 < Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ (fold n j).2 := by omega
          omega)
      have he : (f n (fold n j) j).2 =
          (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := rfl
      omega

  have snd_eq (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
      ∀ j ≤ n - 1, (fold n j).2 = j + 1 := by
    have hge := snd_ge n hn
    have key : ∀ t ≤ n - 1, (fold n ((n - 1) - t)).2 = (n - 1) - t + 1 := by
      intro t ht
      induction t with
      | zero =>
        simp only [Nat.sub_zero]
        omega
      | succ t ih =>
        set m := (n - 1) - (t + 1)
        have hm : m + 1 = (n - 1) - t := by omega
        have ihv := ih (by omega)
        rw [← hm] at ihv
        rw [fold_succ] at ihv
        have hpos : 0 < Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) :=
          Nat.gcd_pos_of_pos_right _ (by
            have : 1 ≤ (fold n m).2 := by
              have := hge m (by omega)
              omega
            omega)
        have he : (f n (fold n m) m).2 =
            (fold n m).2 +
              Nat.gcd ((fold n m).1 + n - (m + 1)) ((fold n m).2 + (m + 1) - 1) := rfl
        have hgm := hge m (by omega)
        have hgoal : (fold n m).2 = m + 1 := by omega
        exact hgoal
    intro j hj
    have ht : (n - 1) - ((n - 1) - j) = j := by omega
    have hv := key ((n - 1) - j) (by omega)
    rw [ht] at hv
    exact hv

  have inc_one (n : ℕ) (hn : 1 ≤ n) (hend : (fold n (n - 1)).2 = n) :
      ∀ j < n - 1,
        Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) = 1 := by
    intro j hj
    have h0 := snd_eq n hn hend j (by omega)
    have h1 := snd_eq n hn hend (j + 1) (by omega)
    rw [fold_succ] at h1
    have he : (f n (fold n j) j).2 =
        (fold n j).2 + Nat.gcd ((fold n j).1 + n - (j + 1)) ((fold n j).2 + (j + 1) - 1) := rfl
    omega

  have walk_link :
      ∀ j ≤ n - 1, n ≤ (fold n j).1 ∧ (fold n j).1 - n + (j+1) = W j := by
    intro j hj
    induction j with
    | zero => simp [fold, hW0]
    | succ j ih =>
      obtain ⟨ha, hw⟩ := ih (by omega)
      have hb := snd_eq n hn hend j (by omega)
      have he : (fold n j).1 + (fold n j).2 = n + W j := by omega
      have hnext : (fold n (j+1)).1 = (fold n j).1 + Nat.gcd (W j) n := by
        rw [fold_succ]
        change _ + Nat.gcd ((fold n j).1 + (fold n j).2) ((fold n j).1 - n + (j+1)) = _
        rw [he, hw, Nat.gcd_comm (n + W j), Nat.gcd_add_self_right]
      rw [hnext, hWs]
      omega

  obtain ⟨ha, hw⟩ := walk_link j (by omega)
  have hb := snd_eq n hn hend j (by omega)
  have hg := inc_one n hn hend j hj
  rw [show (fold n j).2 + (j + 1) - 1 = 2*j+1 by omega] at hg
  have he : 2*n-1+W j = ((fold n j).1 + n - (j+1)) + (2*j+1) := by omega
  rw [he]
  change Nat.gcd _ _ = 1
  rw [Nat.gcd_comm _ (2*j+1), Nat.gcd_add_self_right, Nat.gcd_comm]
  exact hg

/-- At the final odd position the control walk already expects a factor p. -/
def test (p a b i : ℕ) := if i = a then 2*b+1 else 2*p*b+2*i+1

lemma test_dvd {p a : ℕ} (ha : p = 2*a+1) (c r : ℕ) :
    test p a c r ∣ 2*p*c+2*r+1 := by
  unfold test
  split
  · subst r
    exact ⟨p, by rw [ha]; ring⟩
  · exact dvd_refl _

/-- If the cofactor misses all visited odd values, the walk moves in blocks.
There is no restriction on the odd values skipped between consecutive blocks. -/
lemma trajectory {p a m t : ℕ} (hp : p.Prime) (ha : p = 2*a+1)
    (clear : ∀ b ≤ t, ∀ i ≤ a, m.Coprime (test p a b i))
    (W : ℕ → ℕ) (start : W 0 = 1)
    (step : ∀ j, W (j+1) = W j + 1 + Nat.gcd (W j) (p*m)) :
    ∀ b ≤ t, ∀ i ≤ a, W (b*(a+1)+i) = 2*p*b+2*i+1 := by
  intro b
  induction b with
  | zero =>
    intro hb i hi
    simp only [Nat.zero_mul, zero_add, Nat.mul_zero]
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have hc := clear 0 hb i (by omega)
      simp only [test, if_neg (by omega : i ≠ a), Nat.mul_zero, zero_add] at hc
      have h : p.Coprime (2*i+1) := hp.coprime_iff_not_dvd.mpr
        (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
      rw [step, ih (by omega), hc.gcd_mul_right_cancel_right, h.symm.gcd_eq_one]
      omega
  | succ b ih =>
    intro hb i hi
    have last := ih (by omega) a le_rfl
    have hc := clear b (by omega) a le_rfl
    simp only [test, if_true] at hc
    have hg : Nat.gcd (2*p*b+2*a+1) (p*m) = p := by
      rw [show 2*p*b+2*a+1 = p*(2*b+1) by rw [ha]; ring,
        Nat.gcd_mul_left, hc.symm.gcd_eq_one, Nat.mul_one]
    induction i with
    | zero =>
      rw [Nat.add_zero, Nat.succ_mul, ← Nat.add_assoc, step, last,
        hg]
      rw [ha]; ring
    | succ i inner =>
      have small : ¬ p ∣ 2*i+1 := fun h => by
        have := Nat.le_of_dvd (by omega) h
        omega
      have cp : p.Coprime (2*p*(b+1)+2*i+1) := by
        rw [Nat.add_assoc]
        apply hp.coprime_iff_not_dvd.mpr
        exact fun h => small ((Nat.dvd_add_right
          (dvd_mul_of_dvd_left (dvd_mul_left p 2) (b+1))).mp h)
      have hc' := clear (b+1) hb i (by omega)
      rw [test, if_neg (by omega : i ≠ a)] at hc'
      rw [← Nat.add_assoc, step, inner (by omega),
        hc'.gcd_mul_right_cancel_right, cp.symm.gcd_eq_one]
      omega

/-- An odd prime test picks both the block and the offset in that block. -/
lemma choose_indices {p n l : ℕ} (hl : l.Prime) (ho : 2 < l)
    (hne : ¬ l ∣ p-1) (a : ℕ) :
    ∃ b < l, ∃ i < l, l ∣ 2*(b*(a+1)+i)+1 ∧ l ∣ 2*n-1+b*(p-1) := by
  let _ : Fact l.Prime := ⟨hl⟩
  have hd : ((p-1 : ℕ) : ZMod l) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hne
  have h2 : (2 : ZMod l) ≠ 0 := by
    have h : ¬ l ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 l).mp h)
  let b := (-((2*n-1 : ℕ) : ZMod l)) / ((p-1 : ℕ) : ZMod l)
  let i := (-1 : ZMod l)/2 - b * ((a : ZMod l)+1)
  refine ⟨b.val, b.val_lt, i.val, i.val_lt, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    dsimp [i]
    field_simp
    ring
  · rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact (by dsimp [b]; rw [div_mul_cancel₀ _ hd, add_neg_cancel])

/-- For a selected block, the two divisibilities already force a collision
with a factor of the cofactor. -/
theorem collision {p a m b i l : ℕ} (hp : p.Prime) (ha : p = 2*a+1)
    (hi : i ≤ a) (limit : b*(a+1)+i < p*m-1) (hl : 1 < l)
    (index : l ∣ 2*(b*(a+1)+i)+1) (shift : l ∣ 2*(p*m)-1+b*(p-1))
    (final : finalB (p*m) = p*m) :
    ∃ c ≤ b, ∃ r ≤ a, ¬ m.Coprime (test p a c r) := by
  by_contra! clear
  let W : ℕ → ℕ := Nat.rec 1 (fun _ x => x+1+Nat.gcd x (p*m))
  have step (j : ℕ) : W (j+1) = W j + 1 + Nat.gcd (W j) (p*m) := rfl
  have cp := walk_coprime W rfl step (by omega) final limit
  have eq := trajectory hp ha clear W rfl step b le_rfl i hi
  rw [eq] at cp
  have add : 2*(p*m)-1+(2*p*b+2*i+1) =
      (2*(p*m)-1+b*(p-1)) + (2*(b*(a+1)+i)+1) := by
    rw [ha, Nat.add_sub_cancel]
    ring
  rw [add] at cp
  have hd := Nat.dvd_gcd (dvd_add shift index) index
  rw [cp.gcd_eq_one] at hd
  exact (by omega : l ≠ 1) (Nat.eq_one_of_dvd_one hd)

/-- Every small odd prime not dividing p−1 forces a cofactor hit in the
first l blocks, provided the fold lasts that long. -/
theorem early_hit {p a m l : ℕ} (hp : p.Prime) (ha : p = 2*a+1)
    (hl : l.Prime) (ho : 2 < l) (hne : ¬ l ∣ p-1) (fit : l ≤ a+1)
    (long : l*(a+1) ≤ p*m-1) (final : finalB (p*m) = p*m) :
    ∃ c < l, ∃ r ≤ a, ¬ m.Coprime (test p a c r) := by
  obtain ⟨b,hb,i,hi,index,shift⟩ := choose_indices (n := p*m) hl ho hne a
  have le := Nat.mul_le_mul_right (a+1) hb
  rw [Nat.succ_mul] at le
  obtain ⟨c,hc,r,hr,bad⟩ := collision hp ha (by omega : i ≤ a)
    (by omega : b*(a+1)+i < p*m-1) hl.one_lt index shift final
  exact ⟨c,by omega,r,hr,bad⟩

theorem small_factor {p a m l : ℕ} (hp : p.Prime) (ha : p = 2*a+1)
    (hl : l.Prime) (ho : 2 < l) (hne : ¬ l ∣ p-1) (fit : l ≤ a+1)
    (long : l*(a+1) ≤ p*m-1) (final : finalB (p*m) = p*m) :
    m.minFac ≤ (2*l-1)*p := by
  obtain ⟨c,hc,r,hr,bad⟩ := early_hit hp ha hl ho hne fit long final
  have le := Nat.mul_le_mul_left (2*p) hc
  rw [Nat.mul_succ] at le
  rw [Nat.sub_mul, Nat.one_mul, show 2*l*p = 2*p*l by ring]
  by_contra! h
  exact bad ((Nat.coprime_of_lt_minFac (n := m) (m := 2*p*c+2*r+1)
    (by omega) (by omega)).of_dvd_right (test_dvd ha c r))

/-- The factor 19 lies in the skipped interval (13,27). The first two
blocks suffice for the modulus 5 test, despite the close factors. -/
example : finalB (13*19) ≠ 13*19 := by
  intro h
  obtain ⟨c,hc,r,hr,bad⟩ := collision (p := 13) (a := 6) (m := 19)
    (b := 1) (i := 0) (l := 5) (by decide) rfl (by decide) (by decide)
    (by decide) (by decide) (by decide) h
  interval_cases c <;> interval_cases r <;> exact bad (by decide)

/-- If q is just below any positive multiple of 2p, no multiple of q is
visited. The distance may be as large as floor ((p-1)/l). -/
lemma skip {p a l q d c r : ℕ} (ha : p = 2*a+1) (hq : 0 < q)
    (near : 2*p ∣ q+d) (narrow : d*l < p) (hc : c < l) (hr : r ≤ a) :
    ¬ q ∣ 2*p*c+2*r+1 := by
  rintro ⟨h,hh⟩
  have large := Nat.le_of_dvd (by omega : 0 < q+d) near
  have low := Nat.mul_le_mul_right l large
  rw [Nat.add_mul] at low
  have up := Nat.mul_le_mul_left (2*p) hc
  rw [Nat.mul_succ] at up
  have hl : h < l := by
    by_contra! hle
    have := Nat.mul_le_mul_left q hle
    omega
  have small := Nat.mul_le_mul_left d hl.le
  obtain ⟨k,hk⟩ := dvd_mul_of_dvd_left near h
  rw [Nat.add_mul] at hk
  by_cases e : k ≤ c
  · have := Nat.mul_le_mul_left (2*p) e
    omega
  · have he := Nat.mul_le_mul_left (2*p) (show c+1 ≤ k by omega)
    rw [Nat.mul_succ] at he
    omega

/-- A surviving cofactor has a small prime outside every skipped interval. -/
theorem localized_factor {p a m l : ℕ} (hp : p.Prime) (ha : p = 2*a+1)
    (hl : l.Prime) (ho : 2 < l) (hne : ¬ l ∣ p-1) (fit : l ≤ a+1)
    (long : l*(a+1) ≤ p*m-1) (final : finalB (p*m) = p*m) :
    ∃ q, q.Prime ∧ q ∣ m ∧ (q = p → p ≤ 2*l-1) ∧ q ≤ (2*l-1)*p ∧
      ∀ d : ℕ, 2*p ∣ q+d → p ≤ d*l := by
  obtain ⟨c,hc,r,hr,bad⟩ := early_hit hp ha hl ho hne fit long final
  by_contra h
  apply bad
  apply Nat.coprime_of_dvd
  intro q hq hqm hd
  have hw := dvd_trans hd (test_dvd ha c r)
  refine h ⟨q,hq,hqm,?_,?_,?_⟩
  · rintro rfl
    unfold test at hd
    split at hd
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · rw [Nat.add_assoc] at hd
      have hh := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left q 2) c)).mp hd
      have := Nat.le_of_dvd (by omega) hh
      omega
  · have le := Nat.mul_le_mul_left (2*p) hc
    rw [Nat.mul_succ] at le
    have := Nat.le_of_dvd (by omega) hw
    rw [Nat.sub_mul, Nat.one_mul, show 2*l*p = 2*p*l by ring]
    omega
  · intro d near
    exact le_of_not_gt (fun small => skip ha hq.pos near small hc hr hw)

/-- In particular, q may be arbitrarily close to 2p from below.
The cofactor can be any positive power of q. -/
theorem close_power {p a q l e : ℕ} (hp : p.Prime) (ha : p = 2*a+1)
    (hl : l.Prime) (ho : 2 < l) (hne : ¬ l ∣ p-1) (fit : l ≤ a+1)
    (hq : q.Prime) (he : 0 < e) (upper : q ≤ 2*p) (close : (2*p-q)*l < p) :
    finalB (p*q^e) ≠ p*q^e := by
  intro final
  have high : p < q := by
    have := Nat.le_mul_of_pos_right (2*p-q) (by omega : 0 < l)
    omega
  have qe : q ≤ q^e := Nat.le_self_pow (by omega) _
  have long : l*(a+1) ≤ p*q^e-1 := by
    have h := Nat.mul_lt_mul_of_pos_left (show a+1 < q^e by omega) hp.pos
    have := Nat.mul_le_mul_right (a+1) (show l ≤ p by omega)
    omega
  obtain ⟨s,hs,hd,_,_,away⟩ := localized_factor hp ha hl ho hne fit long final
  have eq := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hd)
  subst s
  exact (not_le_of_gt close) (away (2*p-q) (by rw [Nat.add_sub_of_le upper]))

/-- For any odd composite passing the fold, each admissible test prime forces
a distinct (from the least prime) factor outside all the skipped intervals. -/
theorem necessary {n l : ℕ} (odd : Odd n) (large : 1 < n) (composite : ¬ n.Prime)
    (hl : l.Prime) (ho : 2 < l) (hne : ¬ l ∣ n.minFac-1) (fit : 2*l ≤ n.minFac)
    (final : finalB n = n) :
    ∃ q, q.Prime ∧ q ∣ n ∧ n.minFac < q ∧ q ≤ (2*l-1)*n.minFac ∧
      ∀ d : ℕ, 2*n.minFac ∣ q+d → n.minFac ≤ d*l := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m,hm⟩ : p ∣ n := Nat.minFac_dvd n
  obtain ⟨a,ha⟩ := (Nat.odd_mul.mp (hm ▸ odd : Odd (p*m))).1
  have hpa : p = 2*a+1 := by omega
  change 2*l ≤ p at fit
  have hm1 : 1 < m := by
    by_contra! h
    interval_cases m
    · simp at hm; omega
    · rw [Nat.mul_one] at hm
      exact composite (hm.symm ▸ hp)
  have bound : p ≤ m := Nat.minFac_le_of_dvd hm1 (by rw [hm]; exact dvd_mul_left _ _)
  have long : l*(a+1) ≤ p*m-1 := by
    have := Nat.mul_le_mul_right (a+1) (show l ≤ p by omega)
    have lt := Nat.mul_lt_mul_of_pos_left (show a+1 < m by omega) hp.pos
    omega
  rw [hm] at final
  obtain ⟨q,hq,hqm,other,small,away⟩ :=
    localized_factor hp hpa hl ho hne (by omega) long final
  have hqn : q ∣ n := hm.symm ▸ dvd_trans hqm (dvd_mul_left _ p)
  have lo : p ≤ q := Nat.minFac_le_of_dvd hq.one_lt hqn
  exact ⟨q,hq,hqn,lt_of_le_of_ne lo (by intro eq; have := other eq.symm; omega),small,away⟩

open Nat Finset in
lemma choose_prime {p t : ℕ} (odd : Odd p) (big : 11 ≤ p)
    (threshold : p-1 < primorial t) :
    ∃ l ≤ t, l.Prime ∧ 2 < l ∧ ¬ l ∣ p-1 ∧ 2*l ≤ p := by
  have two : 2 ∣ p-1 := by obtain ⟨a,ha⟩ := odd; exact ⟨a,by omega⟩
  have lift (l : ℕ) (hl : l.Prime) (nd : ¬ l ∣ p-1) : 2 < l :=
    lt_of_le_of_ne hl.two_le (by rintro rfl; contradiction)
  by_cases small : 2*t ≤ p
  · by_contra fail
    have H : primorial t ∣ p-1 := by
      unfold primorial
      apply prod_primes_dvd _ (fun _ hk => (mem_filter.mp hk).2.prime)
      intro l h
      rw [mem_filter, mem_range] at h
      by_contra nd
      exact fail ⟨l,by omega,h.2,lift l h.2 nd,nd,by omega⟩
    exact (not_le_of_gt threshold) (Nat.le_of_dvd (by omega) H)
  · obtain ⟨a,ha⟩ := odd
    let x := if a%2 = 0 then a-1 else a-2
    have hx : 3 ≤ x ∧ x%2 = 1 ∧ (a = x+1 ∨ a = x+2) := by
      unfold x
      split <;> omega
    let l := x.minFac
    have pr : l.Prime := Nat.minFac_prime (by omega)
    have dvd : l ∣ x := Nat.minFac_dvd x
    have le := Nat.le_of_dvd (by omega) dvd
    have nl : ¬ l ∣ 2 := by
      intro h
      have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h
      rw [e] at dvd
      omega
    have nd : ¬ l ∣ p-1 := by
      intro h
      have hh := Nat.dvd_sub h (dvd_mul_of_dvd_right dvd 2)
      rcases hx.2.2 with he | he
      · rw [show p-1-2*x = 2 by omega] at hh
        contradiction
      · rw [show p-1-2*x = 2*2 by omega] at hh
        exact (pr.dvd_mul.mp hh).elim nl nl
    exact ⟨l,by omega,pr,lift l pr nd,nd,by omega⟩

/-- A primorial cutoff supplies an automatic test. For instance t=11
works for every least prime factor from 11 through 2310. -/
theorem cutoff {n t : ℕ} (odd : Odd n) (large : 1 < n) (composite : ¬ n.Prime)
    (big : 11 ≤ n.minFac) (threshold : n.minFac-1 < primorial t)
    (final : finalB n = n) :
    ∃ q, q.Prime ∧ q ∣ n ∧ n.minFac < q ∧ q ≤ (2*t-1)*n.minFac ∧
      ∀ d : ℕ, 2*n.minFac ∣ q+d → n.minFac ≤ d*t := by
  have o : Odd n.minFac := by
    obtain ⟨k,hk⟩ := Nat.minFac_dvd n
    exact (Nat.odd_mul.mp (hk ▸ odd : Odd (n.minFac*k))).1
  obtain ⟨l,hlt,hl,ho,hne,fit⟩ := choose_prime o big threshold
  obtain ⟨q,hq,hd,hp,le,away⟩ := necessary odd large composite hl ho hne fit final
  exact ⟨q,hq,hd,hp,le.trans (Nat.mul_le_mul_right _ (by omega)),
    fun d h => (away d h).trans (Nat.mul_le_mul_left d hlt)⟩

open Real in
lemma theta_bound {x : ℝ} (hx : 40000 ≤ x) :
    x / 2 < Chebyshev.theta x := by
  have hs : 200 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  have sq := Real.sq_sqrt (show 0 ≤ x by linarith)
  have l100 : log 100 ≤ 5 := by
    have le := log_le_log (by norm_num : (0:ℝ) < 100) (show (100:ℝ) ≤ 2^7 by norm_num)
    rw [log_pow] at le
    norm_num at le
    linarith [Real.log_two_lt_d9]
  have lx : log x ≤ 10 + √x/50 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < √x / 100 by linarith)
    rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt (by linarith)] at h
    linarith
  have lx2 := log_le_log (show 0 < x+2 by linarith) (show x+2 ≤ 2*x by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at lx2
  have H := Chebyshev.theta_ge' (show 1 ≤ x by linarith)
  have L := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show 0 ≤ x-1 by linarith)
  have S := mul_le_mul_of_nonneg_left lx (show 0 ≤ √x by positivity)
  have U : 200 * √x ≤ x := by nlinarith
  linarith [Real.log_two_lt_d9]

open Real in
theorem logarithmic {n : ℕ} (odd : Odd n) (large : 1 < n) (composite : ¬ n.Prime)
    (big : 11 ≤ n.minFac) (final : finalB n = n) :
    ∃ q, q.Prime ∧ q ∣ n ∧ n.minFac < q ∧
      (q : ℝ) ≤ max 80000 (4 * log n.minFac) * n.minFac := by
  let x := max 40000 (2 * log n.minFac)
  have th := theta_bound (show 40000 ≤ x from le_max_left _ _)
  rw [Chebyshev.theta_eq_log_primorial] at th
  have pos : 0 < (n.minFac : ℝ) := by exact_mod_cast (by omega : 0 < n.minFac)
  have h : (n.minFac : ℝ) < primorial ⌊x⌋₊ := by
    by_contra! h
    have hh := Real.log_le_log (by exact_mod_cast primorial_pos _) h
    linarith [show 2 * log n.minFac ≤ x from le_max_right _ _]
  have hn : n.minFac < primorial ⌊x⌋₊ := by exact_mod_cast h
  obtain ⟨q,hq,hd,lt,le,_⟩ := cutoff (t := ⌊x⌋₊) odd large composite big (by omega) final
  refine ⟨q,hq,hd,lt,?_⟩
  have le' : q ≤ 2 * ⌊x⌋₊ * n.minFac :=
    le.trans (Nat.mul_le_mul_right _ (by omega))
  apply le_trans (b := (2:ℝ) * (⌊x⌋₊ : ℝ) * n.minFac) (by exact_mod_cast le')
  apply mul_le_mul_of_nonneg_right _ pos.le
  have floor := Nat.floor_le (show 0 ≤ x by unfold x; positivity)
  rcases max_choice (40000 : ℝ) (2 * log n.minFac) with e | e <;> have he : x = _ := e
  · exact le_trans (by linarith : 2 * (⌊x⌋₊ : ℝ) ≤ 80000) (le_max_left _ _)
  · exact le_trans (by linarith : 2 * (⌊x⌋₊ : ℝ) ≤ 4 * log n.minFac) (le_max_right _ _)

end PrimeBlocks
