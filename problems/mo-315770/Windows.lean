import OMAReductions.R_mo_315770_R3_H2_R1

/-! Combine consecutive divisibility tests without assuming pairwise coprimality. -/
namespace PrimeWindows

private def window (p q a n : ℕ) :=
  ∏ i ∈ Finset.range (n+1), (p*q^(a+i)+1)

private def loss (q n : ℕ) := ∏ i ∈ Finset.range n, (q^(i+1)-1)

private theorem combine (p q L : ℕ) (n a : ℕ)
    (h : ∀ i ≤ n, p*q^(a+i)+1 ∣ L) : window p q a n ∣ L * loss q n := by
  induction n generalizing a with
  | zero => simpa [window,loss] using h 0 le_rfl
  | succ n ih =>
    have hl := ih a (fun i hi => h i (by omega))
    have hr := ih (a+1) (fun i hi => by
      rw [show a+1+i = a+(i+1) by omega]
      exact h (i+1) (by omega))
    let D := window p q a (n+1)
    have dl : D ∣ L * loss q n * (p*q^(a+(n+1))+1) := by
      unfold D window
      rw [Finset.prod_range_succ]
      exact Nat.mul_dvd_mul hl (dvd_refl _)
    have dr : D ∣ L * loss q n * (p*q^a+1) := by
      unfold D window
      rw [Finset.prod_range_succ', Nat.add_zero]
      rw [show (∏ i ∈ Finset.range (n+1), (p*q^(a+(i+1))+1)) = window p q (a+1) n from
        Finset.prod_congr rfl (fun i _ => by rw [show a+(i+1) = a+1+i by omega])]
      exact Nat.mul_dvd_mul hr (dvd_refl _)
    have hz := Nat.dvd_sub (dvd_mul_of_dvd_right dr (q^(n+1))) dl
    change D ∣ _
    unfold loss
    rw [Finset.prod_range_succ, ← mul_assoc]
    change D ∣ L * loss q n * (q^(n+1)-1)
    rw [Nat.mul_sub, mul_one]
    rw [show q^(n+1)*(L*loss q n*(p*q^a+1)) =
      L*loss q n * q^(n+1) + L*loss q n*(p*q^(a+(n+1))) by rw [pow_add q a]; ring,
      mul_add (L*loss q n) _ 1, mul_one, add_comm _ (L*loss q n),
      Nat.add_sub_add_right] at hz
    exact hz

private def cover (q b e : ℕ) :=
  ∏ i ∈ Finset.range e, if b ≤ i then q^(2*(i+1))-1 else 1

private def tight (q e : ℕ) := cover q (e/2) e / (q^2-1)

private theorem spare (q e j : ℕ) (hj : 0 < j) (he : j ≤ e) (h : 3 ≤ e) :
    (q^(2*j)-1)*(q^2-1) ∣ cover q (e/2) e := by
  by_cases small : j ≤ e/2
  · exact (Nat.mul_dvd_mul (Nat.pow_sub_one_dvd_pow_sub_one q
      (show 2*j ∣ 2*(2*j) from dvd_mul_left _ _)) (dvd_refl _)).trans
      (spare q e (2*j) (by omega) (by omega) h)
  let f := fun i : ℕ => if e/2 ≤ i then q^(2*(i+1))-1 else 1
  let k := if j = e then e-2 else e-1
  have hk : k ∈ (Finset.range e).erase (j-1) := by
    simp only [Finset.mem_erase, Finset.mem_range]
    unfold k
    split <;> omega
  have hk' : e/2 ≤ k := by unfold k; split <;> omega
  change _ ∣ ∏ i ∈ Finset.range e, f i
  rw [← Finset.mul_prod_erase _ f (show j-1 ∈ Finset.range e from Finset.mem_range.mpr (by omega))]
  apply Nat.mul_dvd_mul
  · simp [f, show e/2 ≤ j-1 by omega, Nat.sub_add_cancel hj]
  · apply dvd_trans _ (Finset.dvd_prod_of_mem f hk)
    simp only [f, if_pos hk']
    exact Nat.pow_sub_one_dvd_pow_sub_one q (dvd_mul_right _ _)
termination_by e-j

private theorem cover_bound (q b e : ℕ) (hb : b ≤ e) :
    cover q b e * q^(b*(b+1)) ≤ q^(e*(e+1)) := by
  induction e, hb using Nat.le_induction with
  | base =>
    have h : cover q b b = 1 := Finset.prod_eq_one (fun i hi =>
      if_neg (Nat.not_le.mpr (Finset.mem_range.mp hi)))
    rw [h, one_mul]
  | succ e he ih =>
    unfold cover at *
    rw [Finset.prod_range_succ, if_pos he, mul_right_comm,
      show (e+1)*(e+1+1) = e*(e+1)+2*(e+1) by ring, pow_add]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

private theorem lower (p q n : ℕ) (hp : 0 < p) (hq : 1 < q) :
    (p*q)^(n+1)*loss q n < window p q 1 n := by
  induction n with
  | zero => simp [loss,window]
  | succ n ih =>
    have h : 0 < q := by omega
    unfold window loss at *
    rw [Finset.prod_range_succ _ (n+1), Finset.prod_range_succ _ n, pow_succ (p*q) (n+1),
      mul_mul_mul_comm]
    apply Nat.mul_lt_mul_of_lt_of_le ih
    · rw [pow_add q 1, pow_one, ← mul_assoc]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.le_succ _)
    · positivity

private theorem size (q p e : ℕ) (hq : 1 < q) (hp : 0 < p) (he : 3 ≤ e)
    (tests : ∀ i, 1 ≤ i → i ≤ e → p*q^i+1 ∣ tight q e) :
    p^e * q^((e/2)*(e/2+1)+1) < q^(e*e) := by
  have hc0 : 0 < cover q (e/2) e := by
    apply Finset.prod_pos
    intro i _
    split
    · exact Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega : 2*(i+1) ≠ 0))
    · decide
  have h2 : q ≤ q^2-1 := by
    have : q+1 ≤ q^2 := by nlinarith
    omega
  have hdiv := (dvd_mul_left _ _).trans (spare q e 1 (by decide) (by omega) he)
  have heq : tight q e * (q^2-1) = cover q (e/2) e := Nat.div_mul_cancel hdiv
  have hc : 0 < tight q e := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at heq; omega)
  have h : (p*q)^e < tight q e := by
    obtain _|n := e
    · omega
    have hl : 0 < loss q n := Finset.prod_pos (fun i _ =>
      Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega : i+1 ≠ 0)))
    apply (Nat.mul_lt_mul_right hl).mp
    apply (lower p q n hp hq).trans_le
    exact Nat.le_of_dvd (Nat.mul_pos hc hl)
      (combine p q _ n 1 (fun i hi => tests (1+i) (by omega) (by omega)))
  rw [mul_pow] at h
  have hpos : 0 < q := by omega
  have h' := (Nat.mul_lt_mul_of_pos_right h hpos).trans_le
    ((Nat.mul_le_mul_left _ h2).trans_eq heq)
  have t := (Nat.mul_lt_mul_of_pos_right h'  (pow_pos hpos ((e/2)*(e/2+1)))).trans_le
    (cover_bound q (e/2) e (by omega))
  rw [mul_right_comm (p^e) (q^e), mul_right_comm (p^e*q), mul_assoc (p^e) q, mul_comm q (q^(_*_)), ← pow_succ, Nat.mul_add e e 1, mul_one, pow_add q (e*e)] at t
  exact (Nat.mul_lt_mul_right (pow_pos hpos e)).mp t

theorem large_prime (q p e : ℕ) (hq : q.Prime) (hp : 0 < p) (he : 3 ≤ e)
    (large : q^(e*e) ≤ p^e * q^((e/2)*(e/2+1)+1))
    (first : p*q^e+1 ∣ Nat.lcm ((q^e).divisors.lcm fun d => d+1)
      (((q^e).divisors.erase 1).lcm fun d => d-1)) :
    ∃ i < e, ¬ p*q^i+1 ∣ Nat.lcm ((q^e).divisors.lcm fun s => s+1)
      (((q^e).divisors.erase (q^i)).lcm fun s => Nat.dist (q^i) s / Nat.gcd (q^i) (Nat.dist (q^i) s)) := by
  by_contra! passes
  have pair (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ e) :
      (q^i-1)*(q^i+1) ∣ tight q e := by
    rw [show (q^i-1)*(q^i+1) = q^(2*i)-1 by
      rw [mul_comm 2 i, pow_mul, sq, Nat.sub_mul, Nat.mul_add, mul_one, one_mul,
        ← Nat.sub_sub, Nat.add_sub_cancel]]
    exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact spare q e i hi hj he)
  have minus (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ e) : q^i-1 ∣ tight q e :=
    (dvd_mul_right _ _).trans (pair i hi hj)
  have plus : ((q^e).divisors.lcm fun s => s+1) ∣ q^e * tight q e := by
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hq e).mp hs
    by_cases h : i = 0
    · simp only [h, pow_zero]
      rcases Nat.even_or_odd q with hev|ho
      · exact dvd_mul_of_dvd_left ((even_iff_two_dvd.mp hev).trans (dvd_pow_self q (by omega))) _
      · have hq2 := hq.two_le
        have hd := minus 1 le_rfl (by omega)
        rw [pow_one] at hd
        exact dvd_mul_of_dvd_right ((even_iff_two_dvd.mp
          (by simpa [Nat.even_sub (by omega : 1 ≤ q)] using ho : Even (q-1))).trans hd) _
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans (pair i (by omega) hi)) _
  have gap (i j : ℕ) (h : i < j) (hj : j ≤ e) :
      Nat.dist (q^i) (q^j) ∣ q^e * tight q e := by
    rw [Nat.dist_eq_sub_of_le (Nat.pow_le_pow_right hq.pos h.le),
        show q^j-q^i = q^i*(q^(j-i)-1) by rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le h.le]]
    exact Nat.mul_dvd_mul (pow_dvd_pow q (by omega)) (minus _ (by omega) (by omega))
  have strip (i : ℕ) (hi : i ≠ 0) (hd : p*q^i+1 ∣ q^e * tight q e) :
      p*q^i+1 ∣ tight q e := by
    have hc : Nat.Coprime (p*q^i+1) (p*q^i) := by
      rw [add_comm, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
    exact ((hc.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q hi) p)).pow_right e).dvd_of_dvd_mul_left hd
  have test (i : ℕ) (hi : i ≠ 0) (hj : i < e) :
      p*q^i+1 ∣ tight q e := by
    apply strip i hi
    apply (passes i hj).trans
    apply Nat.lcm_dvd plus
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨j, h, rfl⟩ := (Nat.mem_divisors_prime_pow hq e).mp hs
    apply (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)).trans
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact gap i j hl h
    · contradiction
    rw [Nat.dist_comm]
    exact gap j i hl hj.le
  apply large.not_gt
  apply size q p e hq.one_lt hp he
  intro i hi hj
  rcases hj.eq_or_lt with rfl|hlt
  · apply strip i (by omega)
    apply first.trans
    apply Nat.lcm_dvd plus
    apply Finset.lcm_dvd
    intro s hs
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨j, h, rfl⟩ := (Nat.mem_divisors_prime_pow hq i).mp hs
    exact dvd_mul_of_dvd_right (minus j (by by_contra! hz; simp [show j = 0 by omega] at hne) h) _
  · exact test i (by omega) hlt

theorem cutoff (q p e : ℕ) (hq : q.Prime) (hp : 0 < p) (he : 3 ≤ e)
    (large : q^(3*e) ≤ p^4)
    (first : p*q^e+1 ∣ Nat.lcm ((q^e).divisors.lcm fun d => d+1)
      (((q^e).divisors.erase 1).lcm fun d => d-1)) :
    ∃ i < e, ¬ p*q^i+1 ∣ Nat.lcm ((q^e).divisors.lcm fun s => s+1)
      (((q^e).divisors.erase (q^i)).lcm fun s => Nat.dist (q^i) s / Nat.gcd (q^i) (Nat.dist (q^i) s)) := by
  apply large_prime q p e hq hp he _ first
  apply le_of_pow_le_pow_left₀ (by omega : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm e 4, pow_mul p 4 e]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left large e))
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right hq.pos
  rcases Nat.mod_two_eq_zero_or_one e with h|h
  · nlinarith [show e = 2*(e/2) by omega]
  · nlinarith [show e = 2*(e/2)+1 by omega]

#print axioms cutoff
end PrimeWindows
