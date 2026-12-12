import OMAStatements.S_oeis_a369228

/-!
Arbitrary strict rankings of shifted prime-factor counts, unconditionally.
Use a fixed sieve cutoff larger than the exponential growth rate of
the CRT modulus. Its cost is independent of the scaling parameter.
-/

namespace OmegaProfiles
open Nat Finset OMA.S_oeis_a369228

private theorem omega_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq

private theorem rough {n P : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ≤ P → ¬p ∣ n) :
    P^n.primeFactorsList.length ≤ n := by
  suffices hh : ∀ l : List ℕ, (∀ p ∈ l, P ≤ p) → P^l.length ≤ l.prod by
    conv => rhs; rw [← Nat.prod_primeFactorsList hn.ne']
    apply hh
    intro p hp
    exact le_of_not_ge (fun he => h p (Nat.prime_of_mem_primeFactorsList hp) he
      (Nat.dvd_of_mem_primeFactorsList hp))
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro he
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (he p List.mem_cons_self)
      (ih fun a ha => he a (List.mem_cons_of_mem _ ha))

/-- Each positive weight is realized within one unit after scaling.
The error bound includes the offset, so distinct ranks stay distinct. -/
theorem profile (K B : ℕ) (g : ℕ → ℕ) (hg : ∀ i, 0 < g i) :
    ∃ T ≥ B, ∃ C : ℕ, ∀ i ∈ Icc 1 K,
      T*g i ≤ (C+i).primeFactorsList.length ∧
      (C+i).primeFactorsList.length + i < T*(g i+1) := by
  classical
  let D := Icc 1 K
  let q := fun i => Nat.nth Nat.Prime (K+i+1)
  have inf := Nat.infinite_setOfPred_prime
  have hp (i) : (q i).Prime := Nat.nth_mem_of_infinite inf _
  have big (i) : K < q i := by
    have : K+i+1 ≤ Nat.nth Nat.Prime (K+i+1) := (Nat.nth_strictMono inf).id_le (K+i+1)
    dsimp [q]; omega
  let R := ∏ i ∈ D, q i ^ g i
  have hR : 0 < R := prod_pos fun i _ => pow_pos (hp i).pos _
  let P := 2 * R^2
  let S := (Icc 1 P).filter fun p => p.Prime ∧ p ∉ D.image q
  let U := K.factorial * ∏ p ∈ S, p
  have hu : 0 < U := Nat.mul_pos K.factorial_pos
    (prod_pos fun p h => (mem_Icc.mp (mem_filter.mp h).1).1)
  let A := U^2 * ∏ i ∈ D, q i
  let b := A + K + B + D.sup (fun i => i.primeFactorsList.length) + 1
  let T := 2*b
  let d (i : ℕ) := T * g i
  have ht : 0 < T := by unfold T b; omega
  have hd (i) : 0 < d i := Nat.mul_pos ht (hg i)
  let F := fun i => if i = 0 then U^2 else q i ^ (d i+1)
  have F0 : F 0 = U^2 := by simp [F]
  have Fi (i) (hi : i ∈ D) : F i = q i ^ (d i+1) :=
    if_neg (Nat.ne_of_gt (mem_Icc.mp hi).1)
  have hF (i) : 0 < F i := by
    have := (hp i).pos
    dsimp [F]; split <;> positivity
  have cop (i) (hi : i ∈ D) : (U^2).Coprime (q i ^ (d i+1)) := by
    apply Nat.Coprime.pow
    apply Nat.Coprime.symm
    apply Nat.Coprime.mul_right
    · exact (hp i).coprime_iff_not_dvd.mpr (mt (hp i).dvd_factorial.mp (big i).not_ge)
    · apply Nat.coprime_prod_right_iff.mpr
      intro p h
      obtain ⟨hpr,hnot⟩ := (mem_filter.mp h).2
      exact (Nat.coprime_primes (hp i) hpr).mpr
        (fun he => hnot (mem_image.mpr ⟨i,hi,he⟩))
  have pair : Set.Pairwise (↑(insert 0 D) : Set ℕ) (Function.onFun Nat.Coprime F) := by
    intro i hi j hj hij
    change (F i).Coprime (F j)
    rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
    · exact (hij rfl).elim
    · rw [F0,Fi j hj]; exact cop j hj
    · rw [Fi i hi,F0]; exact (cop i hi).symm
    · rw [Fi i hi,Fi j hj]
      apply Nat.Coprime.pow
      apply (Nat.coprime_primes (hp i) (hp j)).mpr
      intro he
      have := (Nat.nth_strictMono inf).injective he
      omega
  let r := fun i => if i = 0 then 0 else q i ^ d i - i
  let c := Nat.chineseRemainderOfFinset r F (insert 0 D) (fun i _ => (hF i).ne') pair
  let C := c.val
  let M := ∏ i ∈ insert 0 D, F i
  have hC : U^2 ∣ C := by
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [C,r,F] using c.property 0 (mem_insert_self ..)
  have hbound : C < A * R^T := by
    have hh : C < M := Nat.chineseRemainderOfFinset_lt_prod r F (fun i _ => (hF i).ne') pair
    have hprod : M = A * R^T := by
      unfold M A R
      rw [prod_insert (by simp [D]), F0, mul_assoc, ← Finset.prod_pow, ← prod_mul_distrib]
      congr 1
      apply prod_congr rfl
      intro i hi
      rw [Fi i hi,pow_succ',← pow_mul,Nat.mul_comm (g i) T]
    rwa [hprod] at hh
  have hc (i) (hi : i ∈ D) : C+i ≡ q i ^ d i [MOD q i ^ (d i+1)] := by
    have hi0 : 0 < i := (mem_Icc.mp hi).1
    have hle : i ≤ q i ^ d i := (mem_Icc.mp hi).2.trans ((big i).le.trans
      (by simpa using Nat.pow_le_pow_right (hp i).pos (hd i)))
    have hh := (c.property i (mem_insert_of_mem hi)).add_right i
    rwa [Fi i hi,show r i = q i ^ d i-i from if_neg hi0.ne', Nat.sub_add_cancel hle] at hh
  refine ⟨T,by unfold T b; omega,C,fun i hi => ?_⟩
  have hsize : C+i < P^b := by
    have hlt : A + i < 2^b := by
      have := b.lt_two_pow_self
      have hi' := (mem_Icc.mp hi).2
      unfold b at *
      omega
    unfold P
    rw [mul_pow,← pow_mul]
    have hscale : 1 ≤ R^T := Nat.one_le_iff_ne_zero.mpr (pow_pos hR T).ne'
    have hstep := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hR T)
    change C+i < 2^b * R^T
    nlinarith
  obtain ⟨hi0,hiK⟩ := mem_Icc.mp hi
  have hiU : i ∣ U := dvd_mul_of_dvd_left (Nat.dvd_factorial hi0 hiK) _
  have hiC : i ∣ C := (hiU.trans (dvd_pow_self U (by decide : 2 ≠ 0))).trans hC
  have hco := ((hp i).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hi0 (hiK.trans_lt (big i)))).symm.pow_right (d i)
  have hpow : q i ^ d i ∣ q i ^ (d i+1) := pow_dvd_pow _ (by omega)
  obtain ⟨m,hm⟩ := hco.mul_dvd_of_dvd_of_dvd (dvd_add hiC dvd_rfl)
    (((hc i hi).dvd_iff hpow).mpr dvd_rfl)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hm; omega)
  have avoid (p : ℕ) (hpr : p.Prime) (hle : p ≤ P) (hpm : p ∣ m) : False := by
    have hpi : p ∣ C+i := by rw [hm]; exact dvd_mul_of_dvd_right hpm _
    by_cases hmem : p ∈ D.image q
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hmem
      have hpj : q j ∣ C+j := (dvd_pow_self _ (hd j).ne').trans
        (((hc j hj).dvd_iff (pow_dvd_pow _ (by omega : d j ≤ d j+1))).mpr dvd_rfl)
      have hh := (Nat.modEq_zero_iff_dvd.mpr hpi).trans (Nat.modEq_zero_iff_dvd.mpr hpj).symm
      have hij : i = j := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl C) hh).eq_of_lt_of_lt
        (hiK.trans_lt (big j)) ((mem_Icc.mp hj).2.trans_lt (big j))
      subst j
      have he : q i^(d i+1) ∣ C+i := by
        rw [hm,pow_succ]
        exact Nat.mul_dvd_mul (dvd_mul_left ..) hpm
      exact Nat.not_dvd_of_pos_of_lt (pow_pos (hp i).pos _)
        (Nat.pow_lt_pow_right (hp i).one_lt (by omega)) (((hc i hi).dvd_iff dvd_rfl).mp he)
    · have hpU : p ∣ U := dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem (fun z => z) (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨hpr.pos,hle⟩,hpr,hmem⟩ : p ∈ S)) _
      have hdiv : i*p ∣ C := (Nat.mul_dvd_mul hiU hpU).trans (by rwa [← sq])
      have hbad : i*p ∣ C+i := by
        rw [hm,mul_assoc]
        exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right hpm _)
      have hh := (Nat.dvd_add_iff_right hdiv).mpr hbad
      exact (Nat.not_dvd_of_pos_of_lt hi0
        (by simpa using Nat.mul_lt_mul_of_pos_left hpr.one_lt hi0)) hh
  have hmb : m.primeFactorsList.length < b := by
    have hle : m ≤ C+i := by rw [hm]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hi0 (pow_pos (hp i).pos _))
    have hpos : 0 < P := by unfold P; positivity
    by_contra! hge
    exact hsize.not_ge ((Nat.pow_le_pow_right hpos hge).trans ((rough hm0 avoid).trans hle))
  have hsup : i.primeFactorsList.length ≤ D.sup (fun i => i.primeFactorsList.length) := Finset.le_sup (f := fun j : ℕ => j.primeFactorsList.length) hi
  rw [hm,omega_mul (Nat.mul_pos hi0 (pow_pos (hp i).pos _)) hm0,omega_mul hi0 (pow_pos (hp i).pos _),
    (hp i).primeFactorsList_pow,List.length_replicate,mul_add,mul_one]
  have hh : i.primeFactorsList.length + i < b := by unfold b; omega
  have hT : T = 2*b := rfl
  unfold d
  omega

/-- Any prescribed strict inequalities, even with arbitrarily large margins,
hold simultaneously for both Omega and shiftedOmega. -/
theorem rankings (K B : ℕ) (g : ℕ → ℕ) :
    ∃ C : ℕ, ∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, g i < g j →
      (C+i).primeFactorsList.length + B < (C+j).primeFactorsList.length ∧
      shiftedOmega (C+i) + B < shiftedOmega (C+j) := by
  obtain ⟨T,ht,C,h⟩ := profile K B (fun i => 2*g i+1) (fun _ => by omega)
  refine ⟨C,fun i hi j hj hij => ?_⟩
  have ha := (h i hi).2
  have hb := (h j hj).1
  have hc := Nat.mul_le_mul_left T (show 2*g i+1+1+1 ≤ 2*g j+1 by omega)
  simp only [mul_add, mul_one] at hc ha hb
  unfold shiftedOmega
  omega

end OmegaProfiles

#print axioms OmegaProfiles.profile
#print axioms OmegaProfiles.rankings
