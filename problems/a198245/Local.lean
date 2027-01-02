import Lehmer

/-! Local-to-global test for coprime quarter sums.
The inclusion/exclusion step and projection are adapted from the pinned OMA H2
proof. We retain the full product, including zero factors. -/
namespace Vandiver
open Prior Finset

noncomputable def quarter (n : ℕ) : ZMod n :=
  ∑ j ∈ (Icc 1 (n/4)).filter (fun j => j.Coprime n), ((j : ZMod n)⁻¹)^2

/-- An edge from p to q means q removes the obstruction at p. -/
def Edge (p q : ℕ) : Prop := (q : ZMod p)^2 = if q%4 = 1 then 1 else -1

/-- Product over all prime divisors except p. -/
noncomputable def gain (p : ℕ) (s : Finset ℕ) : ZMod p :=
  ∏ q ∈ s, (1 - termQ2 p q * sign4Q2 p q)

theorem reduce (p : ℕ) [Fact p.Prime] (lp : 3 < p)
    (s : Finset ℕ) (pr : ∀ q ∈ s, Nat.Prime q ∧ Odd q ∧ q ≠ p) :
    ∀ m : ℕ, Odd m → (∀ q ∈ s, q ∣ m) →
      screenedQ2 p (m*p) s = sign4Q2 p m * gain p s * Intervals.total p (p/4) := by
  induction s using Finset.induction_on with
  | empty =>
    intro m hm _
    simp only [gain, prod_empty, mul_one]
    simpa [partialSumQ1, screenedQ2, Intervals.total, termQ1, termQ2, sign4Q1, sign4Q2]
      using (periods p Fact.out lp).2 m hm
  | @insert q s hq ih =>
    have pq := pr q (Finset.mem_insert_self q s)
    have rest := fun r (hr : r ∈ s) => pr r (Finset.mem_insert_of_mem hr)
    have eq := ih rest
    intro m hm dm
    obtain ⟨k,rfl⟩ := dm q (Finset.mem_insert_self _ _)
    have hk : Odd k := (Nat.odd_mul.mp hm).2
    have sub : ∀ r ∈ s, r ∣ k := by
      intro r hr
      apply ((rest r hr).1.dvd_mul.mp (dm r (Finset.mem_insert_of_mem hr))).resolve_left
      exact fun d => hq (((Nat.prime_dvd_prime_iff_eq (rest r hr).1 pq.1).mp d) ▸ hr)
    have e := screenStep p q (k*p) s hq pq.1 (fun r hr => (rest r hr).1)
    rw [eq k hk sub, ← mul_assoc q k p,eq _ hm (fun r hr => dm r (Finset.mem_insert_of_mem hr)),
      signSplit p q k pq.2.1 hk] at e
    rw [gain, prod_insert hq, ← gain]
    linear_combination e

theorem project {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (dp : p ∣ n) :
    ZMod.castHom dp (ZMod p) (quarter n) = screenedQ2 p n (n.primeFactors.erase p) := by
  let f := ZMod.castHom dp (ZMod p)
  let A := (Finset.Icc 1 (n/4)).filter (fun j => j.Coprime n)
  have eq : ∑ j ∈ A, termQ2 p j = f (quarter n) := by
    unfold quarter
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have c := (Finset.mem_filter.mp hj).2
    have e := ZMod.coe_mul_inv_eq_one j c
    have e' := congrArg f e
    rw [map_mul,map_natCast,map_one] at e'
    rw [map_pow,eq_inv_of_mul_eq_one_right e']
    rfl
  let B := (Finset.range (n/4+1)).filter (fun j => ∀ q ∈ n.primeFactors.erase p, ¬q ∣ j)
  have inc : A ⊆ B := by
    intro j hj
    obtain ⟨lj,c⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp lj).2),?_⟩
    intro q hq dq
    have qu := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2
    exact qu.1.not_dvd_one (c.gcd_eq_one ▸ Nat.dvd_gcd dq qu.2.1)
  refine eq.symm.trans (Finset.sum_subset inc ?_)
  intro j hj nj
  obtain ⟨lt,h⟩ := Finset.mem_filter.mp hj
  have pd : p ∣ j := by
    by_contra no
    have pos : 0 < j := Nat.pos_of_ne_zero fun z => no (z ▸ dvd_zero _)
    apply nj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos, Nat.le_of_lt_succ (Finset.mem_range.mp lt)⟩,?_⟩
    by_contra nc
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show j.gcd n ≠ 1 from nc)
    obtain ⟨d1,d2⟩ := Nat.dvd_gcd_iff.mp dq
    exact h q (Finset.mem_erase.mpr ⟨fun e => no (e ▸ d1),Nat.mem_primeFactors.mpr ⟨hq,d2,hn.ne'⟩⟩) d1
  simp [termQ2,(ZMod.natCast_eq_zero_iff j p).mpr pd]

private theorem factor {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (ne : q ≠ p) :
    1 - termQ2 p q * sign4Q2 p q = 0 ↔ Edge p q := by
  have nz : (q : ZMod p) ≠ 0 := fun h =>
    ne ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  have nz' := pow_ne_zero 2 nz
  simp only [sub_eq_zero, termQ2, inv_pow, Edge]
  change 1 = ((q : ZMod p)^2)⁻¹ * sign4Q2 p q ↔ _
  rw [← mul_right_inj' nz', mul_one, ← mul_assoc, mul_inv_cancel₀ nz', one_mul]
  rfl

/-- Exact test at a single prime divisor. No squarefreeness or acyclicity needed. -/
theorem local_test {p n : ℕ} (hp : p.Prime) (lp : 3 < p) (hn : Odd n) (dp : p ∣ n) :
    ZMod.castHom dp (ZMod p) (quarter n) = 0 ↔
      Good p ∨ ∃ q ∈ n.primeFactors.erase p, Edge p q := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : 0 < n := by have := Nat.odd_iff.mp hn; omega
  rw [project nz dp]
  have pr (q : ℕ) (hq : q ∈ n.primeFactors.erase p) : q.Prime ∧ Odd q ∧ q ≠ p := by
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hq
    obtain ⟨prime,d,_⟩ := Nat.mem_primeFactors.mp m
    exact ⟨prime,hn.of_dvd_nat d,ne⟩
  obtain ⟨m,em⟩ := dp
  rw [mul_comm] at em
  have hm := hn.of_dvd_nat (show m ∣ n by rw [em]; exact dvd_mul_right _ _)
  have div (q : ℕ) (hq : q ∈ n.primeFactors.erase p) : q ∣ m := by
    have d := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1
    rw [em] at d
    exact ((pr q hq).1.dvd_mul.mp d).resolve_right fun e =>
      (pr q hq).2.2 ((Nat.prime_dvd_prime_iff_eq (pr q hq).1 hp).mp e)
  have z := reduce p lp _ pr m hm div
  rw [← em] at z
  have u : sign4Q2 p m ≠ 0 := by unfold sign4Q2; split <;> simp
  rw [z, mul_eq_zero, mul_eq_zero, or_iff_right u, or_comm, vanishes hp lp, gain,
    Finset.prod_eq_zero_iff]
  apply or_congr Iff.rfl
  exact exists_congr fun q => and_congr_right fun hq => factor (pr q hq).1 (pr q hq).2.2

#print axioms Vandiver.local_test
end Vandiver
