import OMAReductions.R_oeis_a205989_R1
import Mathlib

/-! Uniform decimal coverage by products of powers of seven and twenty-three.
The exponent lifting and block transfer follow the local seven-power argument. -/
namespace MixedCover

private lemma lift_order (p a m : ℕ) (hp : p.Prime) (odd : Odd p)
    (div : p ∣ 10^66-1) (once : ¬ p^2 ∣ 10^66-1) (unit : ¬ p ∣ 10^66)
    (h : 1 ≡ 10^(66*m) [MOD p^(a+1)]) : p^a ∣ m := by
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 10 (by decide))).mp h
  rw [pow_mul] at hd
  have lift := Nat.emultiplicity_pow_sub_pow hp odd div unit m
  rw [one_pow, emultiplicity_eq_of_dvd_of_not_dvd
    (show p^1 ∣ 10^66-1 by simpa) once] at lift
  rw [pow_dvd_iff_le_emultiplicity, lift, Nat.add_comm a, Nat.cast_add] at hd
  exact pow_dvd_iff_le_emultiplicity.mpr
    ((ENat.add_le_add_iff_left (by simp : (↑(1:ℕ) : ℕ∞) ≠ ⊤)).mp hd)

private lemma orbit (a b j r : ℕ) (hr : r < 161*(7^a*23^b))
    (base : r ≡ 10^j [MOD 161]) :
    ∃ i : ℕ, 10^i % (161*(7^a*23^b)) = r := by
  let m := 7^a*23^b
  let k := 161*m
  have split : k = 7^(a+1)*23^(b+1) := by unfold k m; rw [pow_succ,pow_succ]; ring
  have kp : 0 < k := by unfold k m; positivity
  have unit : k.Coprime 10 := by
    rw [split]
    exact ((by decide : Nat.Coprime 7 10).pow_left _).mul_left
      ((by decide : Nat.Coprime 23 10).pow_left _)
  let R (i : ℕ) := 10^(j+66*i) % k
  have same (i : ℕ) : R i ≡ r [MOD 161] := by
    have d : 161 ∣ k := dvd_mul_right _ _
    have red : R i ≡ 10^(j+66*i) [MOD k] := by simp [Nat.ModEq,R]
    apply (red.of_dvd d).trans
    apply Nat.ModEq.trans _ base.symm
    rw [pow_add,pow_mul]
    simpa using ((show 10^66 ≡ 1 [MOD 161] by decide).pow i).mul_left (10^j)
  have size (i : ℕ) : R i / 161 < m := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 161),mul_comm]
    exact Nat.mod_lt _ kp
  let f : Fin m → Fin m := fun i => ⟨_,size i.val⟩
  have lt (i l : Fin m) (il : i ≤ l) (eq : f i = f l) : i = l := by
    have qs : R i.val / 161 = R l.val / 161 := congrArg Fin.val eq
    have rs : R i.val % 161 = R l.val % 161 := (same i.val).trans (same l.val).symm
    have e : 10^(j+66*i.val) ≡ 10^(j+66*l.val) [MOD k] := by
      change R i.val = R l.val
      omega
    let h := l.val-i.val
    have step : 1 ≡ 10^(66*h) [MOD k] := by
      apply Nat.ModEq.cancel_left_of_coprime (unit.pow_right (j+66*i.val))
      rw [mul_one,← pow_add,show j+66*i.val+66*h = j+66*l.val by
        unfold h; have : i.val ≤ l.val := il; omega]
      exact e
    rw [split] at step
    have d7 := lift_order 7 a h (by decide) (by decide) (by decide) (by decide)
      (by decide) (step.of_dvd (dvd_mul_right _ _))
    have d23 := lift_order 23 b h (by decide) (by decide) (by decide) (by decide)
      (by decide) (step.of_dvd (dvd_mul_left _ _))
    have dm : m ∣ h := (((by decide : Nat.Coprime 7 23).pow_left a).pow_right b).mul_dvd_of_dvd_of_dvd d7 d23
    have : h = 0 := by
      by_contra! hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) dm
      unfold h at this
      omega
    apply Fin.ext
    have : i.val ≤ l.val := il
    unfold h at *
    omega
  have inj : Function.Injective f := by
    intro i l eq
    rcases le_total i l with h|h
    · exact lt i l h eq
    · exact (lt l i h eq.symm).symm
  have bound : r/161 < m := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 161),mul_comm]
    exact hr
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) (⟨_,bound⟩ : Fin m)
  have qs : R i.val / 161 = r/161 := congrArg Fin.val hi
  have rs : R i.val % 161 = r % 161 := same i.val
  refine ⟨j+66*i.val,?_⟩
  change R i.val = r
  omega

-- For each residue, an exponent of a power in the next eight integers.
private def exponents : List ℕ := [
  0, 8, 16, 16, 59, 24, 24, 24, 62, 1, 32, 32, 32, 32, 32, 32, 61, 4,
  5, 9, 52, 52, 52, 52, 52, 6, 6, 6, 6, 40, 40, 40, 23, 3, 12, 12,
  13, 13, 10, 17, 55, 55, 55, 55, 55, 60, 60, 60, 60, 60, 14, 14, 14, 14,
  14, 14, 14, 14, 35, 35, 35, 48, 48, 48, 31, 31, 11, 11, 30, 30, 30, 20,
  21, 21, 21, 21, 18, 18, 25, 25, 58, 51, 51, 54, 54, 53, 53, 53, 53, 63,
  44, 44, 44, 64, 64, 15, 15, 2, 2, 2, 47, 47, 47, 27, 27, 27, 27, 27,
  27, 27, 27, 22, 22, 22, 22, 22, 50, 50, 50, 50, 50, 43, 46, 45, 45, 36,
  36, 56, 7, 39, 39, 39, 19, 19, 19, 19, 42, 42, 42, 42, 42, 38, 37, 28,
  65, 34, 34, 34, 34, 34, 34, 29, 57, 26, 26, 26, 49, 41, 41, 33, 0]

private theorem next_power (t : ℕ) : ∃ d : ℕ, 0 < d ∧ d ≤ 8 ∧
    ∃ j : ℕ, t+d ≡ 10^j [MOD 161] := by
  have cert : ∀ i : Fin 161, ∃ d : Fin 8,
      i.val+d.val+1 ≡ 10^(exponents[i.val]?.getD 0) [MOD 161] := by
    decide +kernel
  obtain ⟨d,h⟩ := cert ⟨t%161,Nat.mod_lt _ (by decide)⟩
  refine ⟨d.val+1,by omega,by omega,exponents[t%161]?.getD 0,?_⟩
  rw [← add_assoc]
  exact ((show t ≡ t%161 [MOD 161] by simp [Nat.ModEq]).add_right d.val |>.add_right 1).trans h

theorem covers {N a b : ℕ} (hn : 0 < N) (wide : 8*N < 161*(7^a*23^b)) :
    let k := 161*(7^a*23^b)
    ∀ x < N, ∃ i : ℕ, N * (10^i % k) / k = x := by
  intro k x hx
  let t := x*k/N
  obtain ⟨d,hd,le,j,good⟩ := next_power t
  have lower : x*k < N*(t+d) := by
    rw [mul_comm N]
    exact (Nat.div_lt_iff_lt_mul hn).mp (show t < t+d by omega)
  have upper : N*(t+d) < (x+1)*k := by
    have h : N*t ≤ x*k := Nat.mul_div_le _ _
    change 8*N < k at wide
    nlinarith
  have rk : t+d < k := by
    by_contra! h
    exact (upper.trans_le (Nat.mul_le_mul_right k hx)).not_ge (Nat.mul_le_mul_left N h)
  obtain ⟨i,hi⟩ := orbit a b j (t+d) rk good
  refine ⟨i,?_⟩
  change 10^i % k = t+d at hi
  rw [hi]
  have kp : 0 < k := by unfold k; positivity
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul kp).mpr upper))
    ((Nat.le_div_iff_mul_le kp).mpr lower.le)

-- Ordered exponent pairs for one factor-seven interval and its right endpoint.
private def scales : List (ℕ × ℕ) := [
  (82, 0), (53, 18), (24, 36), (74, 5), (45, 23), (16, 41), (66, 10), (37, 28),
  (8, 46), (58, 15), (29, 33), (79, 2), (50, 20), (21, 38), (71, 7), (42, 25),
  (13, 43), (63, 12), (34, 30), (5, 48), (55, 17), (26, 35), (76, 4), (47, 22),
  (18, 40), (68, 9), (39, 27), (10, 45), (60, 14), (31, 32), (81, 1), (52, 19),
  (23, 37), (73, 6), (44, 24), (15, 42), (65, 11), (36, 29), (7, 47), (57, 16),
  (28, 34), (78, 3), (49, 21), (20, 39), (70, 8), (41, 26), (12, 44), (62, 13),
  (33, 31), (4, 49), (83, 0)]

private def value (i : ℕ) :=
  let ab := scales[i]?.getD (0,0)
  161*(7^ab.1 * 23^ab.2)

theorem bound (N : ℕ) (big : 10^101 ≤ N) :
    ∃ k : ℕ, 0 < k ∧ 5*k < 44*N ∧ ∀ x < N, ∃ i : ℕ, N * (10^i % k) / k = x := by
  have start : value 0 ≤ 8*N := by
    exact (by decide +kernel : value 0 ≤ 8*10^101).trans (Nat.mul_le_mul_left 8 big)
  have endpt : value 50 = 7*value 0 := by decide +kernel
  have chain : ∀ i : Fin 50, 10*value (i.val+1) < 11*value i.val := by decide +kernel
  have pos : 0 < value 0 := by decide +kernel
  let j := Nat.log 7 (8*N/value 0)
  have low : 7^j * value 0 ≤ 8*N := (Nat.le_div_iff_mul_le pos).mp
    (Nat.pow_log_le_self _ (by
      have := (Nat.le_div_iff_mul_le pos).mpr (show 1*value 0 ≤ 8*N by simpa)
      omega))
  have high : 8*N < 7^j * value 50 := by
    rw [endpt,← mul_assoc,← pow_succ]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have cross : ∀ i ≤ 50, 8*N < 7^j*value i →
      ∃ l, 8*N < 7^j*value l ∧ 5*(7^j*value l) < 44*N := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi h
      by_cases h0 : 8*N < 7^j*value i
      · exact ih (by omega) h0
      · have step := Nat.mul_lt_mul_of_pos_left (chain ⟨i,by omega⟩) (by positivity : 0 < 7^j)
        change 7^j*(10*value (i+1)) < 7^j*(11*value i) at step
        exact ⟨i+1,h,by nlinarith only [step,le_of_not_gt h0]⟩
  obtain ⟨l,wide,short⟩ := cross 50 le_rfl high
  let ab := scales[l]?.getD (0,0)
  have eq : 7^j*value l = 161*(7^(j+ab.1)*23^ab.2) := by
    change 7^j*(161*(7^ab.1*23^ab.2)) = _
    rw [pow_add]; ring
  rw [eq] at wide short
  exact ⟨_,by positivity,short,covers (by omega) wide⟩

#print axioms bound

open OMA.S_oeis_a205989 OMA.R_oeis_a205989_R1

/-- At each long length either no candidate exists anywhere above the
threshold, or the least one must already occur in the bounded interval. -/
theorem necessary (h : H2) {n : ℕ} (hn : 101 ≤ n) (available : (Cands n).Nonempty) :
    ∃ p, IsLeast (Cands n) p ∧ 5*p < 44*10^n := by
  classical
  have witness : ∃ p, p ∈ Cands n := available
  let p := Nat.find witness
  have least : IsLeast (Cands n) p :=
    ⟨Nat.find_spec witness,fun _ hj => Nat.find_min' witness hj⟩
  obtain ⟨k,pos,short,cover⟩ := bound (10^n) (Nat.pow_le_pow_right (by decide) hn)
  have pk : p ≤ k := by
    by_cases small : 2*k < 3*10^n
    · exact least.2 (candidate_of_small (by omega) pos small cover)
    · exact le_of_not_gt fun lt => h n p (by omega) least k (by omega) lt cover
  exact ⟨p,least,by omega⟩

/-- One high candidate forces distinct earlier candidates in each
intervening decade, with no global assumption about Artin primes. -/
theorem decades (h : H2) (m : ℕ) (available : (Cands m).Nonempty) :
    ∃ f : ℕ → ℕ, (∀ n, 101 ≤ n → n ≤ m →
      f n ∈ Cands n ∧ 5*f n < 44*10^n) ∧ StrictMonoOn f (Set.Icc 101 m) := by
  classical
  have ex (n : ℕ) : ∃ p : ℕ, 101 ≤ n → n ≤ m → p ∈ Cands n ∧ 5*p < 44*10^n := by
    by_cases range : 101 ≤ n ∧ n ≤ m
    · obtain ⟨j,hj,hsize,horder⟩ := available
      have cand : j ∈ Cands n := ⟨hj,(Nat.pow_le_pow_right (by decide) range.2).trans hsize,horder⟩
      obtain ⟨p,hp,short⟩ := necessary h range.1 ⟨j,cand⟩
      exact ⟨p,fun _ _ => ⟨hp.1,short⟩⟩
    · exact ⟨0,fun a b => False.elim (range ⟨a,b⟩)⟩
  choose f hf using ex
  refine ⟨f,hf,?_⟩
  intro i hi j hj lt
  have low := (hf j hj.1 hj.2).1.2.1
  have high := (hf i hi.1 hi.2).2
  have step := Nat.pow_le_pow_right (by decide : 0 < 10) (show i+1 ≤ j from lt)
  rw [pow_succ] at step
  omega

#print axioms decades
end MixedCover
