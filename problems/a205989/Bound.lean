import ShortCover
import Certificates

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

#print axioms remove_two_792
#print axioms least_coprime_792
end ShortCover
