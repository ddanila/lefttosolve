import OMAReductions.R_oeis_a327969_R1

open OMA.S_oeis_a327969 Finset

namespace A327969

private theorem scale {y p : ℕ} (hp : p.Prime) (e : ℕ)
    (hd : p^(e+1) ∣ y) : p^e ∣ ad y := by
  apply Finset.dvd_sum
  intro q hq
  apply dvd_mul_of_dvd_left
  rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hq)]
  by_cases eq : q = p
  · rwa [eq, ← pow_succ']
  have co := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hp).mpr eq
  exact (co.pow_right e).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    ((pow_dvd_pow p (Nat.le_succ e)).trans hd)

/-- A prime dividing the input survives differentiation exactly when repeated. -/
theorem repeated {y p : ℕ} (hy : y ≠ 0) (hp : p.Prime) (hd : p ∣ y) :
    p ∣ ad y ↔ p^2 ∣ y := by
  refine ⟨?_, fun d => by simpa using scale hp 1 d⟩
  intro h
  by_contra hn
  have lo : 1 ≤ y.factorization p :=
    (hp.pow_dvd_iff_le_factorization hy).mp (by simpa using hd)
  have hi := mt (hp.pow_dvd_iff_le_factorization hy).mpr hn
  have pm := Nat.mem_primeFactors.mpr ⟨hp, hd, hy⟩
  unfold ad at h
  rw [← add_sum_erase _ _ pm, show y.factorization p = 1 by omega, mul_one] at h
  have rest : p ∣ ∑ q ∈ y.primeFactors.erase p, y/q*y.factorization q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hq
    have co := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors mem) hp).mpr ne
    exact dvd_mul_of_dvd_left (Nat.dvd_div_of_mul_dvd
      (co.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors mem) hd)) _
  apply hn
  rw [pow_two]
  exact (Nat.dvd_div_iff_mul_dvd hd).mp ((Nat.dvd_add_iff_left rest).mpr h)

/-- Local multiplicities at every prime for a squarefree output. -/
theorem multiplicity {y p : ℕ} (hy : y ≠ 0) (hp : p.Prime) (sf : Squarefree (ad y)) :
    y.factorization p ≤ 2 ∧
    (p ∣ ad y → y.factorization p ≠ 1) ∧ (¬p ∣ ad y → y.factorization p ≤ 1) := by
  have pow := fun k => @Nat.Prime.pow_dvd_iff_le_factorization p k y hp hy
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    apply Nat.squarefree_iff_prime_squarefree.mp sf p hp
    rw [← pow_two]
    exact scale hp 2 ((pow 3).mpr h)
  · intro d eq
    have py : p ∣ y := by simpa using (pow 1).mpr eq.ge
    have := (pow 2).mp ((repeated hy hp py).mp d)
    omega
  · intro h
    by_contra! e
    apply h
    simpa using scale hp 1 ((pow 2).mpr e)

noncomputable def initial (k : ℕ) := ∏ i ∈ range k, Nat.nth Nat.Prime i

private theorem initial_sq (k : ℕ) : Squarefree (initial k) := by
  have pos (i : ℕ) (_ : i ∈ range k) : Nat.nth Nat.Prime i ≠ 0 :=
    (Nat.prime_nth_prime i).ne_zero
  unfold initial
  apply (Nat.squarefree_iff_factorization_le_one (Finset.prod_ne_zero_iff.mpr pos)).mpr
  intro p
  rw [Nat.factorization_prod_apply pos]
  by_cases hp : p.Prime
  · let j := Nat.count Nat.Prime p
    have eq : Nat.nth Nat.Prime j = p := Nat.nth_count hp
    have off (i : ℕ) (ne : i ≠ j) : (Nat.nth Nat.Prime i).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime i), ← eq]
      exact fun he => ne ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he.symm)
    by_cases hj : j ∈ range k
    · rw [Finset.sum_eq_single_of_mem j hj (fun i _ ne => off i ne), eq, hp.factorization]
      simp
    rw [Finset.sum_eq_zero (fun i hi => off i (by rintro rfl; contradiction))]
    omega
  · rw [Finset.sum_eq_zero (fun i _ => Nat.factorization_eq_zero_of_not_prime _ hp)]
    omega

/-- Strip off exactly the square of the common part. -/
theorem split {y : ℕ} (hy : y ≠ 0) (sf : Squarefree (ad y)) :
    let m := y.gcd (ad y)
    m^2 ∣ y ∧ Squarefree (y / m^2) ∧ Nat.Coprime (y / m^2) (ad y) := by
  let m := y.gcd (ad y)
  have mp : m ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hy)).ne'
  have local_bound (p : ℕ) : (m^2).factorization p ≤ y.factorization p ∧
      y.factorization p ≤ (m^2).factorization p + 1 ∧
      (p ∣ ad y → y.factorization p = (m^2).factorization p) := by
    by_cases hp : p.Prime
    · obtain ⟨le,two,one⟩ := multiplicity hy hp sf
      have low := (Nat.squarefree_iff_factorization_le_one sf.ne_zero).mp sf p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      unfold m
      rw [Nat.factorization_gcd hy sf.ne_zero, Finsupp.inf_apply, show y.factorization p ⊓ (ad y).factorization p = min (y.factorization p) ((ad y).factorization p) from rfl]
      by_cases d : p ∣ ad y
      · have : 1 ≤ (ad y).factorization p :=
          (hp.pow_dvd_iff_le_factorization sf.ne_zero).mp (by simpa using d)
        specialize two d
        omega
      have := Nat.factorization_eq_zero_of_not_dvd d
      specialize one d
      omega
    rw [Nat.factorization_eq_zero_of_not_prime y hp, Nat.factorization_eq_zero_of_not_prime (m^2) hp]
    omega
  have div : m^2 ∣ y :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ mp) hy).mp (fun p => (local_bound p).1)
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hy) div)
    (pow_pos (Nat.pos_of_ne_zero mp) 2)
  refine ⟨div, (Nat.squarefree_iff_factorization_le_one pos.ne').mpr ?_, ?_⟩
  · intro p
    rw [Nat.factorization_div div, Finsupp.tsub_apply]
    have := (local_bound p).2.1
    omega
  apply Nat.coprime_of_dvd
  intro p hp dp pd
  have hi : 1 ≤ (y / m^2).factorization p :=
    (hp.pow_dvd_iff_le_factorization pos.ne').mp (by simpa using dp)
  rw [Nat.factorization_div div, Finsupp.tsub_apply, (local_bound p).2.2 pd] at hi
  omega

/-- Necessary shape for a predecessor of a nonempty primorial. -/
theorem inverse {k y : ℕ} (hk : 0 < k) (h : ad y = initial k) :
    let m := y.gcd (initial k)
    let z := y / m^2
    Odd y ∧ y = m^2*z ∧ Squarefree z ∧
      ∀ p : ℕ, p.Prime → p ∣ z → Nat.nth Nat.Prime k ≤ p := by
  have sf : Squarefree (ad y) := h.symm ▸ initial_sq k
  have hy : y ≠ 0 := by
    intro e
    apply sf.ne_zero
    simp [e, ad]
  have early (i : ℕ) (hi : i < k) : Nat.nth Nat.Prime i ∣ ad y := by
    rw [h]
    exact Finset.dvd_prod_of_mem _ (mem_range.mpr hi)
  have odd : Odd y := by
    rw [Nat.odd_iff]
    by_contra hn
    have d := early 0 hk
    rw [Nat.nth_prime_zero_eq_two] at d
    have sq := (repeated hy Nat.prime_two (by omega)).mp d
    exact Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two
      (OMA.R_oeis_a327969_R1.ad_four (Nat.pos_of_ne_zero hy) sq)
  rw [← h]
  obtain ⟨div,sz,co⟩ := split hy sf
  refine ⟨odd, (Nat.mul_div_cancel' div).symm, sz, ?_⟩
  intro p hp dp
  by_contra! less
  have ix : Nat.count Nat.Prime p < k := by
    by_contra! le
    have ge := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone le
    rw [Nat.nth_count hp] at ge
    exact less.not_ge ge
  have d := early _ ix
  rw [Nat.nth_count hp] at d
  exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd dp d)

#print axioms inverse

-- Parity calculation from our merged R1, private in the upstream module.
private theorem ad_odd_input {x : ℕ} (hx : x ≡ 1 [MOD 2]) :
    ad x ≡ x.primeFactorsList.length [MOD 2] := by
  have he : ∑ p ∈ x.primeFactors, x.factorization p = x.primeFactorsList.length := by
    simpa using List.sum_toFinset_count_eq_length x.primeFactorsList
  rw [← he]
  apply Nat.ModEq.sum
  intro p hp
  have h : x/p ≡ 1 [MOD 2] := by
    have hn : ¬ 2 ∣ x/p := fun h =>
      (show ¬ 2 ∣ x by unfold Nat.ModEq at hx; omega)
        (dvd_trans h (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)))
    unfold Nat.ModEq
    omega
  simpa using h.mul (Nat.ModEq.refl (x.factorization p))

/-- The remaining squarefree factor has an even number of primes. -/
theorem even_tail {k y : ℕ} (hk : 0 < k) (h : ad y = initial k) :
    Even (y / (y.gcd (initial k))^2).primeFactorsList.length := by
  obtain ⟨oy, eq, _, _⟩ := inverse hk h
  let m := y.gcd (initial k)
  let z := y / m^2
  change y = m^2*z at eq
  have pos := oy.pos
  rw [eq] at pos
  have mz := (Nat.mul_pos_iff_of_pos_left (show 0 < m^2 from
    Nat.pos_of_mul_pos_right pos)).mp pos
  have mp : m ≠ 0 := by intro e; simp [e] at pos
  have par := ad_odd_input (x := y) (Nat.odd_iff.mp oy)
  have d : 2 ∣ ad y := by
    rw [h, ← Nat.nth_prime_zero_eq_two]
    exact Finset.dvd_prod_of_mem _ (mem_range.mpr hk)
  unfold Nat.ModEq at par
  have len := (Nat.perm_primeFactorsList_mul (pow_ne_zero 2 mp) mz.ne').length_eq
  rw [← eq, List.length_append, pow_two,
    (Nat.perm_primeFactorsList_mul mp mp).length_eq, List.length_append] at len
  change Even z.primeFactorsList.length
  rw [Nat.even_iff]
  omega

private theorem contribution {p y : ℕ} (hy : y ≠ 0) (hp : p.Prime) (d : p ∣ y) :
    y/p ≤ y/p * y.factorization p :=
  Nat.le_mul_of_pos_right _ ((hp.pow_dvd_iff_le_factorization hy).mp (by simpa using d))

/-- If the predecessor is not the common square, two distinct primes above
the cutoff contribute to the derivative. This bounds the common square. -/
theorem gap {k y : ℕ} (hk : 0 < k) (h : ad y = initial k) :
    let m := y.gcd (initial k)
    y = m^2 ∨ m^2 * (2 * Nat.nth Nat.Prime k + 1) ≤ initial k := by
  let m := y.gcd (initial k)
  let z := y / m^2
  obtain ⟨oy, eq, sf, high⟩ := inverse hk h
  change y = m^2*z at eq
  change Squarefree z at sf
  change ∀ p : ℕ, p.Prime → p ∣ z → Nat.nth Nat.Prime k ≤ p at high
  by_cases one : z = 1
  · left; rwa [one, mul_one] at eq
  right
  have nz : ¬z.Prime := by
    intro pr
    have e : Even z.primeFactorsList.length := even_tail hk h
    rw [Nat.primeFactorsList_prime pr] at e
    simp at e
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨u,hu⟩ := pd
  have pd : p ∣ z := ⟨u,hu⟩
  have un : u ≠ 1 := by intro e; rw [e,mul_one] at hu; exact nz (hu.symm ▸ hp)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd un
  have both : p*q ∣ z := by rw [hu]; exact Nat.mul_dvd_mul_left _ qd
  have ne : p ≠ q := by
    intro e
    exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (e.symm ▸ both)
  have dz : q ∣ z := (dvd_mul_left _ _).trans both
  have lim : 2 * Nat.nth Nat.Prime k + 1 ≤ q+p := by
    have := high p hp pd
    have := high q hq dz
    omega
  have py : p ∣ y := eq.symm ▸ dvd_mul_of_dvd_right pd _
  have qy : q ∣ y := eq.symm ▸ dvd_mul_of_dvd_right dz _
  have lp : m^2*q ≤ y/p := by
    apply (Nat.le_div_iff_mul_le hp.pos).mpr
    rw [eq, show m^2*q*p = m^2*(p*q) by ring]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd sf.ne_zero.bot_lt both)
  have lq : m^2*p ≤ y/q := by
    apply (Nat.le_div_iff_mul_le hq.pos).mpr
    rw [eq, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd sf.ne_zero.bot_lt both)
  have sub : ({p,q} : Finset ℕ) ⊆ y.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with e | e
    · subst r; exact Nat.mem_primeFactors.mpr ⟨hp,py,oy.pos.ne'⟩
    · have := Finset.mem_singleton.mp e
      subst r; exact Nat.mem_primeFactors.mpr ⟨hq,qy,oy.pos.ne'⟩
  change m^2 * _ ≤ _
  calc
    _ ≤ m^2*(q+p) := Nat.mul_le_mul_left _ lim
    _ ≤ ∑ r ∈ ({p,q} : Finset ℕ), y/r*y.factorization r := by
      rw [mul_add, Finset.sum_pair ne]
      exact Nat.add_le_add (lp.trans (contribution oy.pos.ne' hp py))
        (lq.trans (contribution oy.pos.ne' hq qy))
    _ ≤ ad y := Finset.sum_le_sum_of_subset sub
    _ = _ := h

#print axioms gap

/-- Only 9 can differentiate to one of the first two nonempty primorials,
and its derivative is 6. -/
theorem first_two {y : ℕ} (h : ad y = 2 ∨ ad y = 6) : y = 9 ∧ ad y = 6 := by
  obtain ⟨k,hk,hv⟩ : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ ad y = initial k := by
    rcases h with d | d
    · exact ⟨1, Or.inl rfl, by simp [d, initial, Nat.nth_prime_zero_eq_two]⟩
    · exact ⟨2, Or.inr rfl, by
        norm_num [d, initial, Finset.prod_range_succ, Nat.nth_prime_one_eq_three,
          Nat.nth_prime_zero_eq_two]⟩
  let m := y.gcd (ad y)
  have oy := (inverse (by omega) hv).1
  have om : Odd m := oy.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have dm : m ∣ ad y := Nat.gcd_dvd_right _ _
  have small := Nat.le_of_dvd (show 0 < ad y by omega) dm
  have high : 3 ≤ Nat.nth Nat.Prime k := by
    rcases hk with rfl | rfl
    · rw [Nat.nth_prime_one_eq_three]
    rw [Nat.nth_prime_two_eq_five]; decide
  have res := gap (by omega) hv
  rw [← hv] at res
  change y = m^2 ∨ m^2 * (2 * Nat.nth Nat.Prime k + 1) ≤ ad y at res
  have eq : y = m^2 := by
    have := Nat.le_mul_of_pos_left (2 * Nat.nth Nat.Prime k + 1) (pow_pos om.pos 2)
    omega
  have ne : m ≠ 1 := by
    intro e
    rw [e, one_pow] at eq
    simp [eq,ad] at h
  have odd := Nat.odd_iff.mp om
  have bound : m ≤ 6 := by omega
  have result : m = 3 ∧ ad y = 6 := by
    rcases h with d | d
    · omega
    rw [d] at dm
    interval_cases m <;> norm_num at dm <;> omega
  rw [result.1] at eq
  exact ⟨eq,result.2⟩

#print axioms first_two
end A327969
