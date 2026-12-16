import Mathlib
import DigitPrefix

/-! Recursive Lucas certificates and digit checks for the two required prefixes. -/
namespace DigitCertificates
open OMA.R_oeis_a371511_R1_H2_R1

def Below (n : ℕ) : Prop := ∃ p, good n p ∧
  p < if n%4 = 3 then ((n^2+2)*n+3)*n^(n-4) else (n^2+2)*n^(n-3)

private theorem certify (n p : ℕ) (hp : p.Prime)
    (test : 1 < n ∧ p < n^n ∧ (∀ d : Fin (n-1), d.val ∈ ds n n p) ∧ n-1 ∉ ds n n p ∧
      p < if n%4 = 3 then ((n^2+2)*n+3)*n^(n-4) else (n^2+2)*n^(n-3)) : Below n := by
  obtain ⟨hn,lt,all,no,b⟩ := test
  refine ⟨p,?_,b⟩
  unfold good
  rw [read_digits n n p hn lt]
  exact ⟨hp,fun d hd => all ⟨d,hd⟩,no⟩


private def modPow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | _ + 1, 0 => 1 % p
  | fuel + 1, e + 1 =>
    let half := modPow p a fuel ((e + 1) / 2)
    let square := (half * half) % p
    if (e + 1) % 2 = 0 then square else (square * a) % p

private theorem modPow_correct (p a fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPow p a fuel e = a ^ e % p := by
  induction fuel generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [modPow, he]
  | succ fuel ih =>
    cases e with
    | zero => simp [modPow]
    | succ e =>
      have hdiv : (e + 1) / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
      rw [modPow, ih _ hdiv]
      by_cases he : (e + 1) % 2 = 0
      · rw [if_pos he, ← Nat.mul_mod, ← pow_add,
          show (e + 1) / 2 + (e + 1) / 2 = e + 1 by omega]
      · rw [if_neg he, ← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ,
          show (e + 1) / 2 + (e + 1) / 2 + 1 = e + 1 by omega]

private theorem primesNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem primesCons {p : ℕ} {ps : List ℕ} (hp : p.Prime)
    (hs : ∀ q ∈ ps, Nat.Prime q) : ∀ q ∈ p :: ps, Nat.Prime q :=
  List.forall_mem_cons.mpr ⟨hp, hs⟩

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (ps : List ℕ)
    (hs : ∀ p ∈ ps, Nat.Prime p) (hd : q ∣ ps.prod) : q ∈ ps := by
  induction ps with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons p ps ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hp := hs p List.mem_cons_self
      have he := (Nat.dvd_prime hp).mp hd
      exact List.mem_cons.mpr (.inl (he.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hs r (List.mem_cons_of_mem _ hr)) hd))

private theorem lucasCertificate (fuel p a : ℕ) (ps : List ℕ)
    (hs : ∀ q ∈ ps, Nat.Prime q)
    (check : 1 < p ∧ p < 2 ^ fuel ∧ ps.prod = p - 1 ∧ modPow p a fuel (p - 1) = 1 ∧
      ps.all (fun q => modPow p a fuel ((p - 1) / q) != 1) = true) : p.Prime := by
  obtain ⟨hp, hbound, hprod, hpow, hall⟩ := check
  apply lucas_primality p (a : ZMod p)
  · rw [modPow_correct _ _ _ _ (by omega)] at hpow
    rw [← Nat.cast_pow, ← ZMod.natCast_mod (a ^ (p - 1)) p, hpow]
    simp
  · intro q hq hdiv he
    rw [← hprod] at hdiv
    have hm := prime_mem_factors hq ps hs hdiv
    have hbad : modPow p a fuel ((p - 1) / q) ≠ 1 := by
      simpa using List.all_eq_true.mp hall q hm
    have he' := congrArg ZMod.val he
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at he'
    rw [modPow_correct _ _ _ _ ((Nat.div_le_self _ _).trans_lt (by omega))] at hbad
    exact hbad he'

private theorem prime2 : Nat.Prime 2 := by decide
private theorem prime5 : Nat.Prime 5 := by decide
private theorem prime7 : Nat.Prime 7 := by decide
private theorem prime11 : Nat.Prime 11 := by decide
private theorem prime617 : Nat.Prime 617 :=
  lucasCertificate 10 617 3 [2, 2, 2, 7, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime11 primesNil))))) (by decide +kernel)
private theorem prime30851 : Nat.Prime 30851 :=
  lucasCertificate 15 30851 2 [2, 5, 5, 617]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime617 primesNil)))) (by decide +kernel)
private theorem prime61703 : Nat.Prime 61703 :=
  lucasCertificate 16 61703 5 [2, 30851]
    (primesCons prime2 (primesCons prime30851 primesNil)) (by decide +kernel)
private theorem prime123407 : Nat.Prime 123407 :=
  lucasCertificate 17 123407 5 [2, 61703]
    (primesCons prime2 (primesCons prime61703 primesNil)) (by decide +kernel)
private theorem prime3 : Nat.Prime 3 := by decide
private theorem prime13 : Nat.Prime 13 := by decide
private theorem prime37 : Nat.Prime 37 := by decide
private theorem prime53 : Nat.Prime 53 := by decide
private theorem prime2141413 : Nat.Prime 2141413 :=
  lucasCertificate 22 2141413 2 [2, 2, 3, 7, 13, 37, 53]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime13 (primesCons prime37 (primesCons prime53 primesNil))))))) (by decide +kernel)
private theorem prime41 : Nat.Prime 41 := by decide
private theorem prime223 : Nat.Prime 223 :=
  lucasCertificate 8 223 3 [2, 3, 37]
    (primesCons prime2 (primesCons prime3 (primesCons prime37 primesNil))) (by decide +kernel)
private theorem prime18287 : Nat.Prime 18287 :=
  lucasCertificate 15 18287 5 [2, 41, 223]
    (primesCons prime2 (primesCons prime41 (primesCons prime223 primesNil))) (by decide +kernel)
private theorem prime146297 : Nat.Prime 146297 :=
  lucasCertificate 18 146297 3 [2, 2, 2, 18287]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime18287 primesNil)))) (by decide +kernel)
private theorem prime43889101 : Nat.Prime 43889101 :=
  lucasCertificate 26 43889101 6 [2, 2, 3, 5, 5, 146297]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime146297 primesNil)))))) (by decide +kernel)
private theorem prime641 : Nat.Prime 641 :=
  lucasCertificate 10 641 3 [2, 2, 2, 2, 2, 2, 2, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 primesNil)))))))) (by decide +kernel)
private theorem prime42307 : Nat.Prime 42307 :=
  lucasCertificate 16 42307 3 [2, 3, 11, 641]
    (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime641 primesNil)))) (by decide +kernel)
private theorem prime18784309 : Nat.Prime 18784309 :=
  lucasCertificate 25 18784309 2 [2, 2, 3, 37, 42307]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime37 (primesCons prime42307 primesNil))))) (by decide +kernel)
private theorem prime1014352687 : Nat.Prime 1014352687 :=
  lucasCertificate 30 1014352687 6 [2, 3, 3, 3, 18784309]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime18784309 primesNil))))) (by decide +kernel)
private theorem prime97 : Nat.Prime 97 := by decide
private theorem prime883 : Nat.Prime 883 :=
  lucasCertificate 10 883 2 [2, 3, 3, 7, 7]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime7 primesNil))))) (by decide +kernel)
private theorem prime61 : Nat.Prime 61 := by decide
private theorem prime367 : Nat.Prime 367 :=
  lucasCertificate 9 367 6 [2, 3, 61]
    (primesCons prime2 (primesCons prime3 (primesCons prime61 primesNil))) (by decide +kernel)
private theorem prime3671 : Nat.Prime 3671 :=
  lucasCertificate 12 3671 13 [2, 5, 367]
    (primesCons prime2 (primesCons prime5 (primesCons prime367 primesNil))) (by decide +kernel)
private theorem prime628849643 : Nat.Prime 628849643 :=
  lucasCertificate 30 628849643 2 [2, 97, 883, 3671]
    (primesCons prime2 (primesCons prime97 (primesCons prime883 (primesCons prime3671 primesNil)))) (by decide +kernel)
private theorem prime26411685007 : Nat.Prime 26411685007 :=
  lucasCertificate 35 26411685007 3 [2, 3, 7, 628849643]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime628849643 primesNil)))) (by decide +kernel)
private theorem prime199 : Nat.Prime 199 :=
  lucasCertificate 8 199 3 [2, 3, 3, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime11 primesNil)))) (by decide +kernel)
private theorem prime59 : Nat.Prime 59 := by decide
private theorem prime709 : Nat.Prime 709 :=
  lucasCertificate 10 709 2 [2, 2, 3, 59]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime59 primesNil)))) (by decide +kernel)
private theorem prime5925823 : Nat.Prime 5925823 :=
  lucasCertificate 23 5925823 5 [2, 3, 7, 199, 709]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime199 (primesCons prime709 primesNil))))) (by decide +kernel)
private theorem prime426659257 : Nat.Prime 426659257 :=
  lucasCertificate 29 426659257 5 [2, 2, 2, 3, 3, 5925823]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5925823 primesNil)))))) (by decide +kernel)
private theorem prime1706637029 : Nat.Prime 1706637029 :=
  lucasCertificate 31 1706637029 2 [2, 2, 426659257]
    (primesCons prime2 (primesCons prime2 (primesCons prime426659257 primesNil))) (by decide +kernel)
private theorem prime750920292761 : Nat.Prime 750920292761 :=
  lucasCertificate 40 750920292761 13 [2, 2, 2, 5, 11, 1706637029]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime11 (primesCons prime1706637029 primesNil)))))) (by decide +kernel)
private theorem prime43 : Nat.Prime 43 := by decide
private theorem prime173 : Nat.Prime 173 :=
  lucasCertificate 8 173 2 [2, 2, 43]
    (primesCons prime2 (primesCons prime2 (primesCons prime43 primesNil))) (by decide +kernel)
private theorem prime17 : Nat.Prime 17 := by decide
private theorem prime1667 : Nat.Prime 1667 :=
  lucasCertificate 11 1667 2 [2, 7, 7, 17]
    (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime17 primesNil)))) (by decide +kernel)
private theorem prime100673 : Nat.Prime 100673 :=
  lucasCertificate 17 100673 3 [2, 2, 2, 2, 2, 2, 11, 11, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime11 (primesCons prime13 primesNil))))))))) (by decide +kernel)
private theorem prime23516881585831 : Nat.Prime 23516881585831 :=
  lucasCertificate 45 23516881585831 3 [2, 3, 3, 3, 3, 5, 173, 1667, 100673]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime173 (primesCons prime1667 (primesCons prime100673 primesNil))))))))) (by decide +kernel)
private theorem prime19 : Nat.Prime 19 := by decide
private theorem prime239 : Nat.Prime 239 :=
  lucasCertificate 8 239 7 [2, 7, 17]
    (primesCons prime2 (primesCons prime7 (primesCons prime17 primesNil))) (by decide +kernel)
private theorem prime318349 : Nat.Prime 318349 :=
  lucasCertificate 19 318349 2 [2, 2, 3, 3, 37, 239]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime37 (primesCons prime239 primesNil)))))) (by decide +kernel)
private theorem prime72583573 : Nat.Prime 72583573 :=
  lucasCertificate 27 72583573 5 [2, 2, 3, 19, 318349]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime19 (primesCons prime318349 primesNil))))) (by decide +kernel)
private theorem prime4355014381 : Nat.Prime 4355014381 :=
  lucasCertificate 33 4355014381 2 [2, 2, 3, 5, 72583573]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime72583573 primesNil))))) (by decide +kernel)
private theorem prime798500596785113 : Nat.Prime 798500596785113 :=
  lucasCertificate 50 798500596785113 3 [2, 2, 2, 13, 41, 43, 4355014381]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime13 (primesCons prime41 (primesCons prime43 (primesCons prime4355014381 primesNil))))))) (by decide +kernel)
private theorem prime23 : Nat.Prime 23 := by decide
private theorem prime727 : Nat.Prime 727 :=
  lucasCertificate 10 727 5 [2, 3, 11, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime11 primesNil)))) (by decide +kernel)
private theorem prime31 : Nat.Prime 31 := by decide
private theorem prime163 : Nat.Prime 163 :=
  lucasCertificate 8 163 2 [2, 3, 3, 3, 3]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil))))) (by decide +kernel)
private theorem prime778163 : Nat.Prime 778163 :=
  lucasCertificate 20 778163 5 [2, 7, 11, 31, 163]
    (primesCons prime2 (primesCons prime7 (primesCons prime11 (primesCons prime31 (primesCons prime163 primesNil))))) (by decide +kernel)
private theorem prime224026902397 : Nat.Prime 224026902397 :=
  lucasCertificate 38 224026902397 5 [2, 2, 3, 3, 11, 727, 778163]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime11 (primesCons prime727 (primesCons prime778163 primesNil))))))) (by decide +kernel)
private theorem prime29472979279349321 : Nat.Prime 29472979279349321 :=
  lucasCertificate 55 29472979279349321 3 [2, 2, 2, 5, 11, 13, 23, 224026902397]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime11 (primesCons prime13 (primesCons prime23 (primesCons prime224026902397 primesNil)))))))) (by decide +kernel)
private theorem prime47 : Nat.Prime 47 := by decide
private theorem prime1693 : Nat.Prime 1693 :=
  lucasCertificate 11 1693 2 [2, 2, 3, 3, 47]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime47 primesNil))))) (by decide +kernel)
private theorem prime71 : Nat.Prime 71 := by decide
private theorem prime83 : Nat.Prime 83 := by decide
private theorem prime167 : Nat.Prime 167 :=
  lucasCertificate 8 167 5 [2, 83]
    (primesCons prime2 (primesCons prime83 primesNil)) (by decide +kernel)
private theorem prime118571 : Nat.Prime 118571 :=
  lucasCertificate 17 118571 2 [2, 5, 71, 167]
    (primesCons prime2 (primesCons prime5 (primesCons prime71 (primesCons prime167 primesNil)))) (by decide +kernel)
private theorem prime29 : Nat.Prime 29 := by decide
private theorem prime1133263 : Nat.Prime 1133263 :=
  lucasCertificate 21 1133263 5 [2, 3, 3, 13, 29, 167]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime13 (primesCons prime29 (primesCons prime167 primesNil)))))) (by decide +kernel)
private theorem prime1160209257649833901 : Nat.Prime 1160209257649833901 :=
  lucasCertificate 61 1160209257649833901 2 [2, 2, 3, 5, 5, 17, 1693, 118571, 1133263]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime17 (primesCons prime1693 (primesCons prime118571 (primesCons prime1133263 primesNil))))))))) (by decide +kernel)
private theorem prime107 : Nat.Prime 107 :=
  lucasCertificate 7 107 2 [2, 53]
    (primesCons prime2 (primesCons prime53 primesNil)) (by decide +kernel)
private theorem prime857 : Nat.Prime 857 :=
  lucasCertificate 10 857 3 [2, 2, 2, 107]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime107 primesNil)))) (by decide +kernel)
private theorem prime119981 : Nat.Prime 119981 :=
  lucasCertificate 17 119981 2 [2, 2, 5, 7, 857]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime7 (primesCons prime857 primesNil))))) (by decide +kernel)
private theorem prime577 : Nat.Prime 577 :=
  lucasCertificate 10 577 5 [2, 2, 2, 2, 2, 2, 3, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 primesNil)))))))) (by decide +kernel)
private theorem prime122761367 : Nat.Prime 122761367 :=
  lucasCertificate 27 122761367 5 [2, 7, 7, 13, 167, 577]
    (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime13 (primesCons prime167 (primesCons prime577 primesNil)))))) (by decide +kernel)
private theorem prime48910164902734793929 : Nat.Prime 48910164902734793929 :=
  lucasCertificate 66 48910164902734793929 14 [2, 2, 2, 3, 83, 1667, 119981, 122761367]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime83 (primesCons prime1667 (primesCons prime119981 (primesCons prime122761367 primesNil)))))))) (by decide +kernel)
private theorem prime277 : Nat.Prime 277 :=
  lucasCertificate 9 277 5 [2, 2, 3, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime23 primesNil)))) (by decide +kernel)
private theorem prime1663 : Nat.Prime 1663 :=
  lucasCertificate 11 1663 3 [2, 3, 277]
    (primesCons prime2 (primesCons prime3 (primesCons prime277 primesNil))) (by decide +kernel)
private theorem prime691 : Nat.Prime 691 :=
  lucasCertificate 10 691 3 [2, 3, 5, 23]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime23 primesNil)))) (by decide +kernel)
private theorem prime29023 : Nat.Prime 29023 :=
  lucasCertificate 15 29023 3 [2, 3, 7, 691]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime691 primesNil)))) (by decide +kernel)
private theorem prime631 : Nat.Prime 631 :=
  lucasCertificate 10 631 3 [2, 3, 3, 5, 7]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime7 primesNil))))) (by decide +kernel)
private theorem prime181 : Nat.Prime 181 :=
  lucasCertificate 8 181 2 [2, 2, 3, 3, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 primesNil))))) (by decide +kernel)
private theorem prime23893 : Nat.Prime 23893 :=
  lucasCertificate 15 23893 5 [2, 2, 3, 11, 181]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime181 primesNil))))) (by decide +kernel)
private theorem prime1236271607 : Nat.Prime 1236271607 :=
  lucasCertificate 31 1236271607 5 [2, 41, 631, 23893]
    (primesCons prime2 (primesCons prime41 (primesCons prime631 (primesCons prime23893 primesNil)))) (by decide +kernel)
private theorem prime2197130332573009935547 : Nat.Prime 2197130332573009935547 :=
  lucasCertificate 71 2197130332573009935547 2 [2, 3, 17, 19, 19, 1663, 29023, 1236271607]
    (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime19 (primesCons prime19 (primesCons prime1663 (primesCons prime29023 (primesCons prime1236271607 primesNil)))))))) (by decide +kernel)
private theorem prime139 : Nat.Prime 139 :=
  lucasCertificate 8 139 2 [2, 3, 23]
    (primesCons prime2 (primesCons prime3 (primesCons prime23 primesNil))) (by decide +kernel)
private theorem prime1669 : Nat.Prime 1669 :=
  lucasCertificate 11 1669 2 [2, 2, 3, 139]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime139 primesNil)))) (by decide +kernel)
private theorem prime70099 : Nat.Prime 70099 :=
  lucasCertificate 17 70099 3 [2, 3, 7, 1669]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime1669 primesNil)))) (by decide +kernel)
private theorem prime2141 : Nat.Prime 2141 :=
  lucasCertificate 12 2141 2 [2, 2, 5, 107]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime107 primesNil)))) (by decide +kernel)
private theorem prime4283 : Nat.Prime 4283 :=
  lucasCertificate 13 4283 2 [2, 2141]
    (primesCons prime2 (primesCons prime2141 primesNil)) (by decide +kernel)
private theorem prime745243 : Nat.Prime 745243 :=
  lucasCertificate 20 745243 5 [2, 3, 29, 4283]
    (primesCons prime2 (primesCons prime3 (primesCons prime29 (primesCons prime4283 primesNil)))) (by decide +kernel)
private theorem prime541 : Nat.Prime 541 :=
  lucasCertificate 10 541 2 [2, 2, 3, 3, 3, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 primesNil)))))) (by decide +kernel)
private theorem prime19477 : Nat.Prime 19477 :=
  lucasCertificate 15 19477 6 [2, 2, 3, 3, 541]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime541 primesNil))))) (by decide +kernel)
private theorem prime593 : Nat.Prime 593 :=
  lucasCertificate 10 593 3 [2, 2, 2, 2, 37]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime37 primesNil))))) (by decide +kernel)
private theorem prime36767 : Nat.Prime 36767 :=
  lucasCertificate 16 36767 5 [2, 31, 593]
    (primesCons prime2 (primesCons prime31 (primesCons prime593 primesNil))) (by decide +kernel)
private theorem prime1432221719 : Nat.Prime 1432221719 :=
  lucasCertificate 31 1432221719 11 [2, 19477, 36767]
    (primesCons prime2 (primesCons prime19477 (primesCons prime36767 primesNil))) (by decide +kernel)
private theorem prime104748549787186100576201 : Nat.Prime 104748549787186100576201 :=
  lucasCertificate 77 104748549787186100576201 3 [2, 2, 2, 5, 5, 7, 70099, 745243, 1432221719]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime7 (primesCons prime70099 (primesCons prime745243 (primesCons prime1432221719 primesNil))))))))) (by decide +kernel)
private theorem prime79 : Nat.Prime 79 := by decide
private theorem prime103 : Nat.Prime 103 :=
  lucasCertificate 7 103 5 [2, 3, 17]
    (primesCons prime2 (primesCons prime3 (primesCons prime17 primesNil))) (by decide +kernel)
private theorem prime2473 : Nat.Prime 2473 :=
  lucasCertificate 12 2473 5 [2, 2, 2, 3, 103]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime103 primesNil))))) (by decide +kernel)
private theorem prime937 : Nat.Prime 937 :=
  lucasCertificate 10 937 5 [2, 2, 2, 3, 3, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime13 primesNil)))))) (by decide +kernel)
private theorem prime2164471 : Nat.Prime 2164471 :=
  lucasCertificate 22 2164471 3 [2, 3, 5, 7, 11, 937]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime11 (primesCons prime937 primesNil)))))) (by decide +kernel)
private theorem prime73 : Nat.Prime 73 := by decide
private theorem prime363541 : Nat.Prime 363541 :=
  lucasCertificate 19 363541 2 [2, 2, 3, 5, 73, 83]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime73 (primesCons prime83 primesNil)))))) (by decide +kernel)
private theorem prime67618627 : Nat.Prime 67618627 :=
  lucasCertificate 27 67618627 3 [2, 3, 31, 363541]
    (primesCons prime2 (primesCons prime3 (primesCons prime31 (primesCons prime363541 primesNil)))) (by decide +kernel)
private theorem prime5264373632580866961193291 : Nat.Prime 5264373632580866961193291 :=
  lucasCertificate 83 5264373632580866961193291 15 [2, 3, 5, 17, 19, 19, 79, 2473, 2164471, 67618627]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime17 (primesCons prime19 (primesCons prime19 (primesCons prime79 (primesCons prime2473 (primesCons prime2164471 (primesCons prime67618627 primesNil)))))))))) (by decide +kernel)
private theorem prime647 : Nat.Prime 647 :=
  lucasCertificate 10 647 5 [2, 17, 19]
    (primesCons prime2 (primesCons prime17 (primesCons prime19 primesNil))) (by decide +kernel)
private theorem prime331 : Nat.Prime 331 :=
  lucasCertificate 9 331 3 [2, 3, 5, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime11 primesNil)))) (by decide +kernel)
private theorem prime1986001 : Nat.Prime 1986001 :=
  lucasCertificate 21 1986001 7 [2, 2, 2, 2, 3, 5, 5, 5, 331]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime331 primesNil))))))))) (by decide +kernel)
private theorem prime23832013 : Nat.Prime 23832013 :=
  lucasCertificate 25 23832013 2 [2, 2, 3, 1986001]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime1986001 primesNil)))) (by decide +kernel)
private theorem prime36571 : Nat.Prime 36571 :=
  lucasCertificate 16 36571 2 [2, 3, 5, 23, 53]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime23 (primesCons prime53 primesNil))))) (by decide +kernel)
private theorem prime101197 : Nat.Prime 101197 :=
  lucasCertificate 17 101197 2 [2, 2, 3, 3, 3, 937]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime937 primesNil)))))) (by decide +kernel)
private theorem prime7893367 : Nat.Prime 7893367 :=
  lucasCertificate 23 7893367 3 [2, 3, 13, 101197]
    (primesCons prime2 (primesCons prime3 (primesCons prime13 (primesCons prime101197 primesNil)))) (by decide +kernel)
private theorem prime226315966452689 : Nat.Prime 226315966452689 :=
  lucasCertificate 48 226315966452689 3 [2, 2, 2, 2, 7, 7, 36571, 7893367]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime36571 (primesCons prime7893367 primesNil)))))))) (by decide +kernel)
private theorem prime1810527731621513 : Nat.Prime 1810527731621513 :=
  lucasCertificate 51 1810527731621513 3 [2, 2, 2, 226315966452689]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime226315966452689 primesNil)))) (by decide +kernel)
private theorem prime279170927226512725554978431 : Nat.Prime 279170927226512725554978431 :=
  lucasCertificate 88 279170927226512725554978431 7 [2, 5, 647, 23832013, 1810527731621513]
    (primesCons prime2 (primesCons prime5 (primesCons prime647 (primesCons prime23832013 (primesCons prime1810527731621513 primesNil))))) (by decide +kernel)
private theorem prime1303 : Nat.Prime 1303 :=
  lucasCertificate 11 1303 6 [2, 3, 7, 31]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime31 primesNil)))) (by decide +kernel)
private theorem prime1901 : Nat.Prime 1901 :=
  lucasCertificate 11 1901 2 [2, 2, 5, 5, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime19 primesNil))))) (by decide +kernel)
private theorem prime4003 : Nat.Prime 4003 :=
  lucasCertificate 12 4003 2 [2, 3, 23, 29]
    (primesCons prime2 (primesCons prime3 (primesCons prime23 (primesCons prime29 primesNil)))) (by decide +kernel)
private theorem prime4861 : Nat.Prime 4861 :=
  lucasCertificate 13 4861 11 [2, 2, 3, 3, 3, 3, 3, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 primesNil)))))))) (by decide +kernel)
private theorem prime1321 : Nat.Prime 1321 :=
  lucasCertificate 11 1321 13 [2, 2, 2, 3, 5, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime11 primesNil)))))) (by decide +kernel)
private theorem prime7927 : Nat.Prime 7927 :=
  lucasCertificate 13 7927 3 [2, 3, 1321]
    (primesCons prime2 (primesCons prime3 (primesCons prime1321 primesNil))) (by decide +kernel)
private theorem prime56659 : Nat.Prime 56659 :=
  lucasCertificate 16 56659 2 [2, 3, 7, 19, 71]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime19 (primesCons prime71 primesNil))))) (by decide +kernel)
private theorem prime244707345462149333 : Nat.Prime 244707345462149333 :=
  lucasCertificate 58 244707345462149333 3 [2, 2, 7, 4003, 4861, 7927, 56659]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime4003 (primesCons prime4861 (primesCons prime7927 (primesCons prime56659 primesNil))))))) (by decide +kernel)
private theorem prime15554785949481145655424292339 : Nat.Prime 15554785949481145655424292339 :=
  lucasCertificate 94 15554785949481145655424292339 7 [2, 3, 7, 13, 47, 1303, 1901, 244707345462149333]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime13 (primesCons prime47 (primesCons prime1303 (primesCons prime1901 (primesCons prime244707345462149333 primesNil)))))))) (by decide +kernel)
private theorem prime101 : Nat.Prime 101 :=
  lucasCertificate 7 101 2 [2, 2, 5, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 primesNil)))) (by decide +kernel)
private theorem prime809 : Nat.Prime 809 :=
  lucasCertificate 10 809 3 [2, 2, 2, 101]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime101 primesNil)))) (by decide +kernel)
private theorem prime1619 : Nat.Prime 1619 :=
  lucasCertificate 11 1619 2 [2, 809]
    (primesCons prime2 (primesCons prime809 primesNil)) (by decide +kernel)
private theorem prime89 : Nat.Prime 89 := by decide
private theorem prime137 : Nat.Prime 137 :=
  lucasCertificate 8 137 3 [2, 2, 2, 17]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime17 primesNil)))) (by decide +kernel)
private theorem prime461 : Nat.Prime 461 :=
  lucasCertificate 9 461 2 [2, 2, 5, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime23 primesNil)))) (by decide +kernel)
private theorem prime311 : Nat.Prime 311 :=
  lucasCertificate 9 311 17 [2, 5, 31]
    (primesCons prime2 (primesCons prime5 (primesCons prime31 primesNil))) (by decide +kernel)
private theorem prime15551 : Nat.Prime 15551 :=
  lucasCertificate 14 15551 7 [2, 5, 5, 311]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime311 primesNil)))) (by decide +kernel)
private theorem prime157718243 : Nat.Prime 157718243 :=
  lucasCertificate 28 157718243 2 [2, 11, 461, 15551]
    (primesCons prime2 (primesCons prime11 (primesCons prime461 (primesCons prime15551 primesNil)))) (by decide +kernel)
private theorem prime2357 : Nat.Prime 2357 :=
  lucasCertificate 12 2357 2 [2, 2, 19, 31]
    (primesCons prime2 (primesCons prime2 (primesCons prime19 (primesCons prime31 primesNil)))) (by decide +kernel)
private theorem prime905950663 : Nat.Prime 905950663 :=
  lucasCertificate 30 905950663 3 [2, 3, 29, 47, 47, 2357]
    (primesCons prime2 (primesCons prime3 (primesCons prime29 (primesCons prime47 (primesCons prime47 (primesCons prime2357 primesNil)))))) (by decide +kernel)
private theorem prime23960090961185908237993 : Nat.Prime 23960090961185908237993 :=
  lucasCertificate 75 23960090961185908237993 10 [2, 2, 2, 3, 3, 17, 137, 157718243, 905950663]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime17 (primesCons prime137 (primesCons prime157718243 (primesCons prime905950663 primesNil))))))))) (by decide +kernel)
private theorem prime93827716204004016659980589 : Nat.Prime 93827716204004016659980589 :=
  lucasCertificate 87 93827716204004016659980589 2 [2, 2, 11, 89, 23960090961185908237993]
    (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime89 (primesCons prime23960090961185908237993 primesNil))))) (by decide +kernel)
private theorem prime911442435205695017835051441547 : Nat.Prime 911442435205695017835051441547 :=
  lucasCertificate 100 911442435205695017835051441547 2 [2, 3, 1619, 93827716204004016659980589]
    (primesCons prime2 (primesCons prime3 (primesCons prime1619 (primesCons prime93827716204004016659980589 primesNil)))) (by decide +kernel)
private theorem prime859 : Nat.Prime 859 :=
  lucasCertificate 10 859 2 [2, 3, 11, 13]
    (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime13 primesNil)))) (by decide +kernel)
private theorem prime151 : Nat.Prime 151 :=
  lucasCertificate 8 151 6 [2, 3, 5, 5]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 primesNil)))) (by decide +kernel)
private theorem prime907 : Nat.Prime 907 :=
  lucasCertificate 10 907 2 [2, 3, 151]
    (primesCons prime2 (primesCons prime3 (primesCons prime151 primesNil))) (by decide +kernel)
private theorem prime67 : Nat.Prime 67 := by decide
private theorem prime24121 : Nat.Prime 24121 :=
  lucasCertificate 15 24121 13 [2, 2, 2, 3, 3, 5, 67]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime67 primesNil))))))) (by decide +kernel)
private theorem prime6775492417 : Nat.Prime 6775492417 :=
  lucasCertificate 33 6775492417 5 [2, 2, 2, 2, 2, 2, 3, 7, 11, 19, 24121]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime11 (primesCons prime19 (primesCons prime24121 primesNil))))))))))) (by decide +kernel)
private theorem prime307 : Nat.Prime 307 :=
  lucasCertificate 9 307 5 [2, 3, 3, 17]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime17 primesNil)))) (by decide +kernel)
private theorem prime17807 : Nat.Prime 17807 :=
  lucasCertificate 15 17807 5 [2, 29, 307]
    (primesCons prime2 (primesCons prime29 (primesCons prime307 primesNil))) (by decide +kernel)
private theorem prime419 : Nat.Prime 419 :=
  lucasCertificate 9 419 2 [2, 11, 19]
    (primesCons prime2 (primesCons prime11 (primesCons prime19 primesNil))) (by decide +kernel)
private theorem prime53633 : Nat.Prime 53633 :=
  lucasCertificate 16 53633 3 [2, 2, 2, 2, 2, 2, 2, 419]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime419 primesNil)))))))) (by decide +kernel)
private theorem prime324714562541 : Nat.Prime 324714562541 :=
  lucasCertificate 39 324714562541 2 [2, 2, 5, 17, 17807, 53633]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime17 (primesCons prime17807 (primesCons prime53633 primesNil)))))) (by decide +kernel)
private theorem prime55746849162470489226916787338643 : Nat.Prime 55746849162470489226916787338643 :=
  lucasCertificate 106 55746849162470489226916787338643 2 [2, 7, 23, 101, 859, 907, 6775492417, 324714562541]
    (primesCons prime2 (primesCons prime7 (primesCons prime23 (primesCons prime101 (primesCons prime859 (primesCons prime907 (primesCons prime6775492417 (primesCons prime324714562541 primesNil)))))))) (by decide +kernel)
private theorem prime1297 : Nat.Prime 1297 :=
  lucasCertificate 11 1297 10 [2, 2, 2, 2, 3, 3, 3, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil)))))))) (by decide +kernel)
private theorem prime251 : Nat.Prime 251 :=
  lucasCertificate 8 251 6 [2, 5, 5, 5]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime5 primesNil)))) (by decide +kernel)
private theorem prime913139 : Nat.Prime 913139 :=
  lucasCertificate 20 913139 2 [2, 17, 107, 251]
    (primesCons prime2 (primesCons prime17 (primesCons prime107 (primesCons prime251 primesNil)))) (by decide +kernel)
private theorem prime281 : Nat.Prime 281 :=
  lucasCertificate 9 281 3 [2, 2, 2, 5, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime7 primesNil))))) (by decide +kernel)
private theorem prime7211 : Nat.Prime 7211 :=
  lucasCertificate 13 7211 2 [2, 5, 7, 103]
    (primesCons prime2 (primesCons prime5 (primesCons prime7 (primesCons prime103 primesNil)))) (by decide +kernel)
private theorem prime360551 : Nat.Prime 360551 :=
  lucasCertificate 19 360551 11 [2, 5, 5, 7211]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime7211 primesNil)))) (by decide +kernel)
private theorem prime2163307 : Nat.Prime 2163307 :=
  lucasCertificate 22 2163307 2 [2, 3, 360551]
    (primesCons prime2 (primesCons prime3 (primesCons prime360551 primesNil))) (by decide +kernel)
private theorem prime2699 : Nat.Prime 2699 :=
  lucasCertificate 12 2699 2 [2, 19, 71]
    (primesCons prime2 (primesCons prime19 (primesCons prime71 primesNil))) (by decide +kernel)
private theorem prime5399 : Nat.Prime 5399 :=
  lucasCertificate 13 5399 7 [2, 2699]
    (primesCons prime2 (primesCons prime2699 primesNil)) (by decide +kernel)
private theorem prime113 : Nat.Prime 113 :=
  lucasCertificate 7 113 3 [2, 2, 2, 2, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 primesNil))))) (by decide +kernel)
private theorem prime5651 : Nat.Prime 5651 :=
  lucasCertificate 13 5651 2 [2, 5, 5, 113]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime113 primesNil)))) (by decide +kernel)
private theorem prime342441422777 : Nat.Prime 342441422777 :=
  lucasCertificate 39 342441422777 3 [2, 2, 2, 23, 61, 5399, 5651]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime23 (primesCons prime61 (primesCons prime5399 (primesCons prime5651 primesNil))))))) (by decide +kernel)
private theorem prime250632424440746551888637 : Nat.Prime 250632424440746551888637 :=
  lucasCertificate 78 250632424440746551888637 2 [2, 2, 7, 43, 281, 2163307, 342441422777]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime43 (primesCons prime281 (primesCons prime2163307 (primesCons prime342441422777 primesNil))))))) (by decide +kernel)
private theorem prime3562011925482651944899373012415253 : Nat.Prime 3562011925482651944899373012415253 :=
  lucasCertificate 112 3562011925482651944899373012415253 5 [2, 2, 3, 1297, 913139, 250632424440746551888637]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime1297 (primesCons prime913139 (primesCons prime250632424440746551888637 primesNil)))))) (by decide +kernel)
private theorem prime227 : Nat.Prime 227 :=
  lucasCertificate 8 227 2 [2, 113]
    (primesCons prime2 (primesCons prime113 primesNil)) (by decide +kernel)
private theorem prime131713 : Nat.Prime 131713 :=
  lucasCertificate 18 131713 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime7 (primesCons prime7 primesNil))))))))))) (by decide +kernel)
private theorem prime109 : Nat.Prime 109 :=
  lucasCertificate 7 109 6 [2, 2, 3, 3, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil))))) (by decide +kernel)
private theorem prime1783 : Nat.Prime 1783 :=
  lucasCertificate 11 1783 10 [2, 3, 3, 3, 3, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime11 primesNil)))))) (by decide +kernel)
private theorem prime557 : Nat.Prime 557 :=
  lucasCertificate 10 557 2 [2, 2, 139]
    (primesCons prime2 (primesCons prime2 (primesCons prime139 primesNil))) (by decide +kernel)
private theorem prime3343 : Nat.Prime 3343 :=
  lucasCertificate 12 3343 5 [2, 3, 557]
    (primesCons prime2 (primesCons prime3 (primesCons prime557 primesNil))) (by decide +kernel)
private theorem prime599 : Nat.Prime 599 :=
  lucasCertificate 10 599 7 [2, 13, 23]
    (primesCons prime2 (primesCons prime13 (primesCons prime23 primesNil))) (by decide +kernel)
private theorem prime349 : Nat.Prime 349 :=
  lucasCertificate 9 349 2 [2, 2, 3, 29]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime29 primesNil)))) (by decide +kernel)
private theorem prime9747571 : Nat.Prime 9747571 :=
  lucasCertificate 24 9747571 2 [2, 3, 5, 7, 7, 19, 349]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime7 (primesCons prime19 (primesCons prime349 primesNil))))))) (by decide +kernel)
private theorem prime712332993539 : Nat.Prime 712332993539 :=
  lucasCertificate 40 712332993539 2 [2, 61, 599, 9747571]
    (primesCons prime2 (primesCons prime61 (primesCons prime599 (primesCons prime9747571 primesNil)))) (by decide +kernel)
private theorem prime34247509729017849931607 : Nat.Prime 34247509729017849931607 :=
  lucasCertificate 75 34247509729017849931607 5 [2, 37, 109, 1783, 3343, 712332993539]
    (primesCons prime2 (primesCons prime37 (primesCons prime109 (primesCons prime1783 (primesCons prime3343 (primesCons prime712332993539 primesNil)))))) (by decide +kernel)
private theorem prime77821050478680585429856319150333 : Nat.Prime 77821050478680585429856319150333 :=
  lucasCertificate 106 77821050478680585429856319150333 2 [2, 2, 19, 227, 131713, 34247509729017849931607]
    (primesCons prime2 (primesCons prime2 (primesCons prime19 (primesCons prime227 (primesCons prime131713 (primesCons prime34247509729017849931607 primesNil)))))) (by decide +kernel)
private theorem prime237354203959975785561061773408515651 : Nat.Prime 237354203959975785561061773408515651 :=
  lucasCertificate 118 237354203959975785561061773408515651 10 [2, 5, 5, 61, 77821050478680585429856319150333]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime61 (primesCons prime77821050478680585429856319150333 primesNil))))) (by decide +kernel)
private theorem prime179 : Nat.Prime 179 :=
  lucasCertificate 8 179 2 [2, 89]
    (primesCons prime2 (primesCons prime89 primesNil)) (by decide +kernel)
private theorem prime107075653 : Nat.Prime 107075653 :=
  lucasCertificate 27 107075653 2 [2, 2, 3, 79, 179, 631]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime79 (primesCons prime179 (primesCons prime631 primesNil)))))) (by decide +kernel)
private theorem prime293 : Nat.Prime 293 :=
  lucasCertificate 9 293 2 [2, 2, 73]
    (primesCons prime2 (primesCons prime2 (primesCons prime73 primesNil))) (by decide +kernel)
private theorem prime1759 : Nat.Prime 1759 :=
  lucasCertificate 11 1759 6 [2, 3, 293]
    (primesCons prime2 (primesCons prime3 (primesCons prime293 primesNil))) (by decide +kernel)
private theorem prime291655361 : Nat.Prime 291655361 :=
  lucasCertificate 29 291655361 3 [2, 2, 2, 2, 2, 2, 5, 79, 83, 139]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime79 (primesCons prime83 (primesCons prime139 primesNil)))))))))) (by decide +kernel)
private theorem prime583310723 : Nat.Prime 583310723 :=
  lucasCertificate 30 583310723 2 [2, 291655361]
    (primesCons prime2 (primesCons prime291655361 primesNil)) (by decide +kernel)
private theorem prime204160440581921096353 : Nat.Prime 204160440581921096353 :=
  lucasCertificate 68 204160440581921096353 5 [2, 2, 2, 2, 2, 3, 3, 3, 17, 19, 23, 31, 1759, 583310723]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime17 (primesCons prime19 (primesCons prime23 (primesCons prime31 (primesCons prime1759 (primesCons prime583310723 primesNil)))))))))))))) (by decide +kernel)
private theorem prime12854040145341218015246355383293 : Nat.Prime 12854040145341218015246355383293 :=
  lucasCertificate 104 12854040145341218015246355383293 2 [2, 2, 3, 7, 7, 107075653, 204160440581921096353]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime7 (primesCons prime107075653 (primesCons prime204160440581921096353 primesNil))))))) (by decide +kernel)
private theorem prime16470575756393551068707978455804018723 : Nat.Prime 16470575756393551068707978455804018723 :=
  lucasCertificate 124 16470575756393551068707978455804018723 2 [2, 3, 31, 83, 83, 12854040145341218015246355383293]
    (primesCons prime2 (primesCons prime3 (primesCons prime31 (primesCons prime83 (primesCons prime83 (primesCons prime12854040145341218015246355383293 primesNil)))))) (by decide +kernel)
private theorem prime157 : Nat.Prime 157 :=
  lucasCertificate 8 157 5 [2, 2, 3, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime13 primesNil)))) (by decide +kernel)
private theorem prime31513 : Nat.Prime 31513 :=
  lucasCertificate 15 31513 7 [2, 2, 2, 3, 13, 101]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime13 (primesCons prime101 primesNil)))))) (by decide +kernel)
private theorem prime19889 : Nat.Prime 19889 :=
  lucasCertificate 15 19889 3 [2, 2, 2, 2, 11, 113]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime113 primesNil)))))) (by decide +kernel)
private theorem prime2187791 : Nat.Prime 2187791 :=
  lucasCertificate 22 2187791 7 [2, 5, 11, 19889]
    (primesCons prime2 (primesCons prime5 (primesCons prime11 (primesCons prime19889 primesNil)))) (by decide +kernel)
private theorem prime1061 : Nat.Prime 1061 :=
  lucasCertificate 11 1061 2 [2, 2, 5, 53]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime53 primesNil)))) (by decide +kernel)
private theorem prime21221 : Nat.Prime 21221 :=
  lucasCertificate 15 21221 2 [2, 2, 5, 1061]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime1061 primesNil)))) (by decide +kernel)
private theorem prime42443 : Nat.Prime 42443 :=
  lucasCertificate 16 42443 2 [2, 21221]
    (primesCons prime2 (primesCons prime21221 primesNil)) (by decide +kernel)
private theorem prime191 : Nat.Prime 191 :=
  lucasCertificate 8 191 19 [2, 5, 19]
    (primesCons prime2 (primesCons prime5 (primesCons prime19 primesNil))) (by decide +kernel)
private theorem prime619 : Nat.Prime 619 :=
  lucasCertificate 10 619 2 [2, 3, 103]
    (primesCons prime2 (primesCons prime3 (primesCons prime103 primesNil))) (by decide +kernel)
private theorem prime1237 : Nat.Prime 1237 :=
  lucasCertificate 11 1237 2 [2, 2, 3, 103]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime103 primesNil)))) (by decide +kernel)
private theorem prime2887 : Nat.Prime 2887 :=
  lucasCertificate 12 2887 5 [2, 3, 13, 37]
    (primesCons prime2 (primesCons prime3 (primesCons prime13 (primesCons prime37 primesNil)))) (by decide +kernel)
private theorem prime844443302303 : Nat.Prime 844443302303 :=
  lucasCertificate 40 844443302303 5 [2, 191, 619, 1237, 2887]
    (primesCons prime2 (primesCons prime191 (primesCons prime619 (primesCons prime1237 (primesCons prime2887 primesNil))))) (by decide +kernel)
private theorem prime1688886604607 : Nat.Prime 1688886604607 :=
  lucasCertificate 41 1688886604607 5 [2, 844443302303]
    (primesCons prime2 (primesCons prime844443302303 primesNil)) (by decide +kernel)
private theorem prime8028318385845508913 : Nat.Prime 8028318385845508913 :=
  lucasCertificate 63 8028318385845508913 3 [2, 2, 2, 2, 7, 42443, 1688886604607]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime42443 (primesCons prime1688886604607 primesNil))))))) (by decide +kernel)
private theorem prime1185590203229618435311592585977124763463 : Nat.Prime 1185590203229618435311592585977124763463 :=
  lucasCertificate 130 1185590203229618435311592585977124763463 3 [2, 3, 3, 3, 3, 7, 53, 157, 227, 31513, 2187791, 8028318385845508913]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime53 (primesCons prime157 (primesCons prime227 (primesCons prime31513 (primesCons prime2187791 (primesCons prime8028318385845508913 primesNil)))))))))))) (by decide +kernel)
private theorem prime9929 : Nat.Prime 9929 :=
  lucasCertificate 14 9929 3 [2, 2, 2, 17, 73]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime17 (primesCons prime73 primesNil))))) (by decide +kernel)
private theorem prime4904927 : Nat.Prime 4904927 :=
  lucasCertificate 23 4904927 5 [2, 13, 19, 9929]
    (primesCons prime2 (primesCons prime13 (primesCons prime19 (primesCons prime9929 primesNil)))) (by decide +kernel)
private theorem prime29429563 : Nat.Prime 29429563 :=
  lucasCertificate 25 29429563 2 [2, 3, 4904927]
    (primesCons prime2 (primesCons prime3 (primesCons prime4904927 primesNil))) (by decide +kernel)
private theorem prime269 : Nat.Prime 269 :=
  lucasCertificate 9 269 2 [2, 2, 67]
    (primesCons prime2 (primesCons prime2 (primesCons prime67 primesNil))) (by decide +kernel)
private theorem prime257 : Nat.Prime 257 :=
  lucasCertificate 9 257 3 [2, 2, 2, 2, 2, 2, 2, 2]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 primesNil)))))))) (by decide +kernel)
private theorem prime1543 : Nat.Prime 1543 :=
  lucasCertificate 11 1543 5 [2, 3, 257]
    (primesCons prime2 (primesCons prime3 (primesCons prime257 primesNil))) (by decide +kernel)
private theorem prime1129 : Nat.Prime 1129 :=
  lucasCertificate 11 1129 11 [2, 2, 2, 3, 47]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime47 primesNil))))) (by decide +kernel)
private theorem prime4517 : Nat.Prime 4517 :=
  lucasCertificate 13 4517 2 [2, 2, 1129]
    (primesCons prime2 (primesCons prime2 (primesCons prime1129 primesNil))) (by decide +kernel)
private theorem prime42821 : Nat.Prime 42821 :=
  lucasCertificate 16 42821 2 [2, 2, 5, 2141]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime2141 primesNil)))) (by decide +kernel)
private theorem prime6359 : Nat.Prime 6359 :=
  lucasCertificate 13 6359 13 [2, 11, 17, 17]
    (primesCons prime2 (primesCons prime11 (primesCons prime17 (primesCons prime17 primesNil)))) (by decide +kernel)
private theorem prime430046453 : Nat.Prime 430046453 :=
  lucasCertificate 29 430046453 5 [2, 2, 11, 29, 53, 6359]
    (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime29 (primesCons prime53 (primesCons prime6359 primesNil)))))) (by decide +kernel)
private theorem prime256695459864637034807 : Nat.Prime 256695459864637034807 :=
  lucasCertificate 68 256695459864637034807 5 [2, 1543, 4517, 42821, 430046453]
    (primesCons prime2 (primesCons prime1543 (primesCons prime4517 (primesCons prime42821 (primesCons prime430046453 primesNil))))) (by decide +kernel)
private theorem prime155557448677970043093043 : Nat.Prime 155557448677970043093043 :=
  lucasCertificate 78 155557448677970043093043 2 [2, 3, 101, 256695459864637034807]
    (primesCons prime2 (primesCons prime3 (primesCons prime101 (primesCons prime256695459864637034807 primesNil)))) (by decide +kernel)
private theorem prime334759629554991532736228537 : Nat.Prime 334759629554991532736228537 :=
  lucasCertificate 89 334759629554991532736228537 3 [2, 2, 2, 269, 155557448677970043093043]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime269 (primesCons prime155557448677970043093043 primesNil))))) (by decide +kernel)
private theorem prime580473197648355317764620283159 : Nat.Prime 580473197648355317764620283159 :=
  lucasCertificate 99 580473197648355317764620283159 6 [2, 3, 17, 17, 334759629554991532736228537]
    (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime17 (primesCons prime334759629554991532736228537 primesNil))))) (by decide +kernel)
private theorem prime88729478772779345938779107859623439711299 : Nat.Prime 88729478772779345938779107859623439711299 :=
  lucasCertificate 137 88729478772779345938779107859623439711299 6 [2, 7, 7, 53, 29429563, 580473197648355317764620283159]
    (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime53 (primesCons prime29429563 (primesCons prime580473197648355317764620283159 primesNil)))))) (by decide +kernel)
private theorem prime149 : Nat.Prime 149 :=
  lucasCertificate 8 149 2 [2, 2, 37]
    (primesCons prime2 (primesCons prime2 (primesCons prime37 primesNil))) (by decide +kernel)
private theorem prime3037 : Nat.Prime 3037 :=
  lucasCertificate 12 3037 2 [2, 2, 3, 11, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime23 primesNil))))) (by decide +kernel)
private theorem prime233 : Nat.Prime 233 :=
  lucasCertificate 8 233 3 [2, 2, 2, 29]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime29 primesNil)))) (by decide +kernel)
private theorem prime467 : Nat.Prime 467 :=
  lucasCertificate 9 467 2 [2, 233]
    (primesCons prime2 (primesCons prime233 primesNil)) (by decide +kernel)
private theorem prime20549 : Nat.Prime 20549 :=
  lucasCertificate 15 20549 2 [2, 2, 11, 467]
    (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime467 primesNil)))) (by decide +kernel)
private theorem prime3048320857 : Nat.Prime 3048320857 :=
  lucasCertificate 32 3048320857 10 [2, 2, 2, 3, 7, 883, 20549]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime883 (primesCons prime20549 primesNil))))))) (by decide +kernel)
private theorem prime131 : Nat.Prime 131 :=
  lucasCertificate 8 131 2 [2, 5, 13]
    (primesCons prime2 (primesCons prime5 (primesCons prime13 primesNil))) (by decide +kernel)
private theorem prime787 : Nat.Prime 787 :=
  lucasCertificate 10 787 2 [2, 3, 131]
    (primesCons prime2 (primesCons prime3 (primesCons prime131 primesNil))) (by decide +kernel)
private theorem prime37699 : Nat.Prime 37699 :=
  lucasCertificate 16 37699 3 [2, 3, 61, 103]
    (primesCons prime2 (primesCons prime3 (primesCons prime61 (primesCons prime103 primesNil)))) (by decide +kernel)
private theorem prime87049 : Nat.Prime 87049 :=
  lucasCertificate 17 87049 19 [2, 2, 2, 3, 3, 3, 13, 31]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime13 (primesCons prime31 primesNil)))))))) (by decide +kernel)
private theorem prime1571 : Nat.Prime 1571 :=
  lucasCertificate 11 1571 2 [2, 5, 157]
    (primesCons prime2 (primesCons prime5 (primesCons prime157 primesNil))) (by decide +kernel)
private theorem prime2971 : Nat.Prime 2971 :=
  lucasCertificate 12 2971 10 [2, 3, 3, 3, 5, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime11 primesNil)))))) (by decide +kernel)
private theorem prime924153319 : Nat.Prime 924153319 :=
  lucasCertificate 30 924153319 6 [2, 3, 3, 11, 1571, 2971]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime11 (primesCons prime1571 (primesCons prime2971 primesNil)))))) (by decide +kernel)
private theorem prime14320679558803932931819 : Nat.Prime 14320679558803932931819 :=
  lucasCertificate 74 14320679558803932931819 3 [2, 3, 787, 37699, 87049, 924153319]
    (primesCons prime2 (primesCons prime3 (primesCons prime787 (primesCons prime37699 (primesCons prime87049 (primesCons prime924153319 primesNil)))))) (by decide +kernel)
private theorem prime261924157113093520378158099893299 : Nat.Prime 261924157113093520378158099893299 :=
  lucasCertificate 108 261924157113093520378158099893299 2 [2, 3, 3048320857, 14320679558803932931819]
    (primesCons prime2 (primesCons prime3 (primesCons prime3048320857 (primesCons prime14320679558803932931819 primesNil)))) (by decide +kernel)
private theorem prime7954636651524650213884661493759490631 : Nat.Prime 7954636651524650213884661493759490631 :=
  lucasCertificate 123 7954636651524650213884661493759490631 7 [2, 5, 3037, 261924157113093520378158099893299]
    (primesCons prime2 (primesCons prime5 (primesCons prime3037 (primesCons prime261924157113093520378158099893299 primesNil)))) (by decide +kernel)
private theorem prime6874396994247602714839124462906951803310201 : Nat.Prime 6874396994247602714839124462906951803310201 :=
  lucasCertificate 143 6874396994247602714839124462906951803310201 3 [2, 2, 2, 5, 5, 29, 149, 7954636651524650213884661493759490631]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime29 (primesCons prime149 (primesCons prime7954636651524650213884661493759490631 primesNil)))))))) (by decide +kernel)
private theorem prime199321 : Nat.Prime 199321 :=
  lucasCertificate 18 199321 14 [2, 2, 2, 3, 5, 11, 151]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime11 (primesCons prime151 primesNil))))))) (by decide +kernel)
private theorem prime1049 : Nat.Prime 1049 :=
  lucasCertificate 11 1049 3 [2, 2, 2, 131]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime131 primesNil)))) (by decide +kernel)
private theorem prime7741 : Nat.Prime 7741 :=
  lucasCertificate 13 7741 7 [2, 2, 3, 3, 5, 43]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime43 primesNil)))))) (by decide +kernel)
private theorem prime48413 : Nat.Prime 48413 :=
  lucasCertificate 16 48413 2 [2, 2, 7, 7, 13, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime13 (primesCons prime19 primesNil)))))) (by decide +kernel)
private theorem prime96827 : Nat.Prime 96827 :=
  lucasCertificate 17 96827 2 [2, 48413]
    (primesCons prime2 (primesCons prime48413 primesNil)) (by decide +kernel)
private theorem prime31565603 : Nat.Prime 31565603 :=
  lucasCertificate 25 31565603 2 [2, 163, 96827]
    (primesCons prime2 (primesCons prime163 (primesCons prime96827 primesNil))) (by decide +kernel)
private theorem prime1021 : Nat.Prime 1021 :=
  lucasCertificate 10 1021 10 [2, 2, 3, 5, 17]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime17 primesNil))))) (by decide +kernel)
private theorem prime59219 : Nat.Prime 59219 :=
  lucasCertificate 16 59219 2 [2, 29, 1021]
    (primesCons prime2 (primesCons prime29 (primesCons prime1021 primesNil))) (by decide +kernel)
private theorem prime127 : Nat.Prime 127 :=
  lucasCertificate 7 127 3 [2, 3, 3, 7]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 primesNil)))) (by decide +kernel)
private theorem prime1429 : Nat.Prime 1429 :=
  lucasCertificate 11 1429 6 [2, 2, 3, 7, 17]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime17 primesNil))))) (by decide +kernel)
private theorem prime1999 : Nat.Prime 1999 :=
  lucasCertificate 11 1999 3 [2, 3, 3, 3, 37]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime37 primesNil))))) (by decide +kernel)
private theorem prime1451138069 : Nat.Prime 1451138069 :=
  lucasCertificate 31 1451138069 2 [2, 2, 127, 1429, 1999]
    (primesCons prime2 (primesCons prime2 (primesCons prime127 (primesCons prime1429 (primesCons prime1999 primesNil))))) (by decide +kernel)
private theorem prime69654627313 : Nat.Prime 69654627313 :=
  lucasCertificate 37 69654627313 5 [2, 2, 2, 2, 3, 1451138069]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime1451138069 primesNil)))))) (by decide +kernel)
private theorem prime9528466735900143571 : Nat.Prime 9528466735900143571 :=
  lucasCertificate 64 9528466735900143571 3 [2, 3, 5, 7, 11, 59219, 69654627313]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime11 (primesCons prime59219 (primesCons prime69654627313 primesNil))))))) (by decide +kernel)
private theorem prime6955841108381720668100685194324346017 : Nat.Prime 6955841108381720668100685194324346017 :=
  lucasCertificate 123 6955841108381720668100685194324346017 3 [2, 2, 2, 2, 2, 89, 1049, 7741, 31565603, 9528466735900143571]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime89 (primesCons prime1049 (primesCons prime7741 (primesCons prime31565603 (primesCons prime9528466735900143571 primesNil)))))))))) (by decide +kernel)
private theorem prime551805191814373672224025676099933343036873887 : Nat.Prime 551805191814373672224025676099933343036873887 :=
  lucasCertificate 149 551805191814373672224025676099933343036873887 5 [2, 199, 199321, 6955841108381720668100685194324346017]
    (primesCons prime2 (primesCons prime199 (primesCons prime199321 (primesCons prime6955841108381720668100685194324346017 primesNil)))) (by decide +kernel)
private theorem prime673 : Nat.Prime 673 :=
  lucasCertificate 10 673 5 [2, 2, 2, 2, 2, 3, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 primesNil))))))) (by decide +kernel)
private theorem prime2693 : Nat.Prime 2693 :=
  lucasCertificate 12 2693 2 [2, 2, 673]
    (primesCons prime2 (primesCons prime2 (primesCons prime673 primesNil))) (by decide +kernel)
private theorem prime5387 : Nat.Prime 5387 :=
  lucasCertificate 13 5387 2 [2, 2693]
    (primesCons prime2 (primesCons prime2693 primesNil)) (by decide +kernel)
private theorem prime17449 : Nat.Prime 17449 :=
  lucasCertificate 15 17449 14 [2, 2, 2, 3, 727]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime727 primesNil))))) (by decide +kernel)
private theorem prime55487821 : Nat.Prime 55487821 :=
  lucasCertificate 26 55487821 6 [2, 2, 3, 5, 53, 17449]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime53 (primesCons prime17449 primesNil)))))) (by decide +kernel)
private theorem prime499 : Nat.Prime 499 :=
  lucasCertificate 9 499 7 [2, 3, 83]
    (primesCons prime2 (primesCons prime3 (primesCons prime83 primesNil))) (by decide +kernel)
private theorem prime12611 : Nat.Prime 12611 :=
  lucasCertificate 14 12611 2 [2, 5, 13, 97]
    (primesCons prime2 (primesCons prime5 (primesCons prime13 (primesCons prime97 primesNil)))) (by decide +kernel)
private theorem prime463 : Nat.Prime 463 :=
  lucasCertificate 9 463 3 [2, 3, 7, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime11 primesNil)))) (by decide +kernel)
private theorem prime57413 : Nat.Prime 57413 :=
  lucasCertificate 16 57413 2 [2, 2, 31, 463]
    (primesCons prime2 (primesCons prime2 (primesCons prime31 (primesCons prime463 primesNil)))) (by decide +kernel)
private theorem prime114827 : Nat.Prime 114827 :=
  lucasCertificate 17 114827 2 [2, 57413]
    (primesCons prime2 (primesCons prime57413 primesNil)) (by decide +kernel)
private theorem prime769 : Nat.Prime 769 :=
  lucasCertificate 10 769 11 [2, 2, 2, 2, 2, 2, 2, 2, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 primesNil))))))))) (by decide +kernel)
private theorem prime992011 : Nat.Prime 992011 :=
  lucasCertificate 20 992011 10 [2, 3, 5, 43, 769]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime43 (primesCons prime769 primesNil))))) (by decide +kernel)
private theorem prime9920111 : Nat.Prime 9920111 :=
  lucasCertificate 24 9920111 11 [2, 5, 992011]
    (primesCons prime2 (primesCons prime5 (primesCons prime992011 primesNil))) (by decide +kernel)
private theorem prime496005551 : Nat.Prime 496005551 :=
  lucasCertificate 29 496005551 13 [2, 5, 5, 9920111]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime9920111 primesNil)))) (by decide +kernel)
private theorem prime25805550200944927813417 : Nat.Prime 25805550200944927813417 :=
  lucasCertificate 75 25805550200944927813417 5 [2, 2, 2, 3, 3, 499, 12611, 114827, 496005551]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime499 (primesCons prime12611 (primesCons prime114827 (primesCons prime496005551 primesNil))))))))) (by decide +kernel)
private theorem prime126210113541939227386118537523980763559 : Nat.Prime 126210113541939227386118537523980763559 :=
  lucasCertificate 127 126210113541939227386118537523980763559 6 [2, 3, 3, 3, 3, 101, 5387, 55487821, 25805550200944927813417]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime101 (primesCons prime5387 (primesCons prime55487821 (primesCons prime25805550200944927813417 primesNil))))))))) (by decide +kernel)
private theorem prime45759521773309900472077840444101264412608160037 : Nat.Prime 45759521773309900472077840444101264412608160037 :=
  lucasCertificate 156 45759521773309900472077840444101264412608160037 2 [2, 2, 7, 11, 13, 23, 31, 127, 126210113541939227386118537523980763559]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime11 (primesCons prime13 (primesCons prime23 (primesCons prime31 (primesCons prime127 (primesCons prime126210113541939227386118537523980763559 primesNil))))))))) (by decide +kernel)
private theorem prime929 : Nat.Prime 929 :=
  lucasCertificate 10 929 3 [2, 2, 2, 2, 2, 29]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime29 primesNil)))))) (by decide +kernel)
private theorem prime3137 : Nat.Prime 3137 :=
  lucasCertificate 12 3137 3 [2, 2, 2, 2, 2, 2, 7, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime7 primesNil)))))))) (by decide +kernel)
private theorem prime399527 : Nat.Prime 399527 :=
  lucasCertificate 19 399527 5 [2, 37, 5399]
    (primesCons prime2 (primesCons prime37 (primesCons prime5399 primesNil))) (by decide +kernel)
private theorem prime24049 : Nat.Prime 24049 :=
  lucasCertificate 15 24049 19 [2, 2, 2, 2, 3, 3, 167]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime167 primesNil))))))) (by decide +kernel)
private theorem prime240491 : Nat.Prime 240491 :=
  lucasCertificate 18 240491 2 [2, 5, 24049]
    (primesCons prime2 (primesCons prime5 (primesCons prime24049 primesNil))) (by decide +kernel)
private theorem prime464243826401 : Nat.Prime 464243826401 :=
  lucasCertificate 39 464243826401 3 [2, 2, 2, 2, 2, 5, 5, 19, 127, 240491]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime19 (primesCons prime127 (primesCons prime240491 primesNil)))))))))) (by decide +kernel)
private theorem prime29881 : Nat.Prime 29881 :=
  lucasCertificate 15 29881 7 [2, 2, 2, 3, 3, 5, 83]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime83 primesNil))))))) (by decide +kernel)
private theorem prime10763158491227 : Nat.Prime 10763158491227 :=
  lucasCertificate 44 10763158491227 2 [2, 19, 19, 23, 109, 199, 29881]
    (primesCons prime2 (primesCons prime19 (primesCons prime19 (primesCons prime23 (primesCons prime109 (primesCons prime199 (primesCons prime29881 primesNil))))))) (by decide +kernel)
private theorem prime19643024591102993425560339325753 : Nat.Prime 19643024591102993425560339325753 :=
  lucasCertificate 104 19643024591102993425560339325753 5 [2, 2, 2, 3, 19, 37, 233, 464243826401, 10763158491227]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime19 (primesCons prime37 (primesCons prime233 (primesCons prime464243826401 (primesCons prime10763158491227 primesNil))))))))) (by decide +kernel)
private theorem prime589290737733089802766810179772591 : Nat.Prime 589290737733089802766810179772591 :=
  lucasCertificate 109 589290737733089802766810179772591 21 [2, 3, 5, 19643024591102993425560339325753]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime19643024591102993425560339325753 primesNil)))) (by decide +kernel)
private theorem prime3919170709926431439825056656484386312593090074833 : Nat.Prime 3919170709926431439825056656484386312593090074833 :=
  lucasCertificate 162 3919170709926431439825056656484386312593090074833 5 [2, 2, 2, 2, 3, 7, 17, 929, 3137, 399527, 589290737733089802766810179772591]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime17 (primesCons prime929 (primesCons prime3137 (primesCons prime399527 (primesCons prime589290737733089802766810179772591 primesNil))))))))))) (by decide +kernel)
private theorem prime563 : Nat.Prime 563 :=
  lucasCertificate 10 563 2 [2, 281]
    (primesCons prime2 (primesCons prime281 primesNil)) (by decide +kernel)
private theorem prime1399 : Nat.Prime 1399 :=
  lucasCertificate 11 1399 13 [2, 3, 233]
    (primesCons prime2 (primesCons prime3 (primesCons prime233 primesNil))) (by decide +kernel)
private theorem prime1201 : Nat.Prime 1201 :=
  lucasCertificate 11 1201 11 [2, 2, 2, 2, 3, 5, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 primesNil))))))) (by decide +kernel)
private theorem prime433 : Nat.Prime 433 :=
  lucasCertificate 9 433 5 [2, 2, 2, 2, 3, 3, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil))))))) (by decide +kernel)
private theorem prime1733 : Nat.Prime 1733 :=
  lucasCertificate 11 1733 2 [2, 2, 433]
    (primesCons prime2 (primesCons prime2 (primesCons prime433 primesNil))) (by decide +kernel)
private theorem prime4162667 : Nat.Prime 4162667 :=
  lucasCertificate 22 4162667 2 [2, 1201, 1733]
    (primesCons prime2 (primesCons prime1201 (primesCons prime1733 primesNil))) (by decide +kernel)
private theorem prime373 : Nat.Prime 373 :=
  lucasCertificate 9 373 2 [2, 2, 3, 31]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime31 primesNil)))) (by decide +kernel)
private theorem prime305861 : Nat.Prime 305861 :=
  lucasCertificate 19 305861 2 [2, 2, 5, 41, 373]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime41 (primesCons prime373 primesNil))))) (by decide +kernel)
private theorem prime58725313 : Nat.Prime 58725313 :=
  lucasCertificate 26 58725313 7 [2, 2, 2, 2, 2, 2, 3, 305861]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime305861 primesNil)))))))) (by decide +kernel)
private theorem prime401 : Nat.Prime 401 :=
  lucasCertificate 9 401 3 [2, 2, 2, 2, 5, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 primesNil)))))) (by decide +kernel)
private theorem prime7219 : Nat.Prime 7219 :=
  lucasCertificate 13 7219 2 [2, 3, 3, 401]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime401 primesNil)))) (by decide +kernel)
private theorem prime1913 : Nat.Prime 1913 :=
  lucasCertificate 11 1913 3 [2, 2, 2, 239]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime239 primesNil)))) (by decide +kernel)
private theorem prime172171 : Nat.Prime 172171 :=
  lucasCertificate 18 172171 2 [2, 3, 3, 5, 1913]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime1913 primesNil))))) (by decide +kernel)
private theorem prime1033027 : Nat.Prime 1033027 :=
  lucasCertificate 20 1033027 2 [2, 3, 172171]
    (primesCons prime2 (primesCons prime3 (primesCons prime172171 primesNil))) (by decide +kernel)
private theorem prime743779441 : Nat.Prime 743779441 :=
  lucasCertificate 30 743779441 13 [2, 2, 2, 2, 3, 3, 5, 1033027]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime1033027 primesNil)))))))) (by decide +kernel)
private theorem prime498242887146223727 : Nat.Prime 498242887146223727 :=
  lucasCertificate 59 498242887146223727 5 [2, 13, 43, 83, 7219, 743779441]
    (primesCons prime2 (primesCons prime13 (primesCons prime43 (primesCons prime83 (primesCons prime7219 (primesCons prime743779441 primesNil)))))) (by decide +kernel)
private theorem prime478313171660374777921 : Nat.Prime 478313171660374777921 :=
  lucasCertificate 69 478313171660374777921 17 [2, 2, 2, 2, 2, 2, 3, 5, 498242887146223727]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime498242887146223727 primesNil))))))))) (by decide +kernel)
private theorem prime19156759869524758677948458134187 : Nat.Prime 19156759869524758677948458134187 :=
  lucasCertificate 104 19156759869524758677948458134187 5 [2, 11, 31, 58725313, 478313171660374777921]
    (primesCons prime2 (primesCons prime11 (primesCons prime31 (primesCons prime58725313 (primesCons prime478313171660374777921 primesNil))))) (by decide +kernel)
private theorem prime346325311673653202494742004103283158096218195540811 : Nat.Prime 346325311673653202494742004103283158096218195540811 :=
  lucasCertificate 168 346325311673653202494742004103283158096218195540811 2 [2, 3, 5, 7, 7, 11, 11, 31, 563, 1399, 4162667, 19156759869524758677948458134187]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime7 (primesCons prime11 (primesCons prime11 (primesCons prime31 (primesCons prime563 (primesCons prime1399 (primesCons prime4162667 (primesCons prime19156759869524758677948458134187 primesNil)))))))))))) (by decide +kernel)
private theorem prime211 : Nat.Prime 211 :=
  lucasCertificate 8 211 2 [2, 3, 5, 7]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 primesNil)))) (by decide +kernel)
private theorem prime4789 : Nat.Prime 4789 :=
  lucasCertificate 13 4789 2 [2, 2, 3, 3, 7, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime19 primesNil)))))) (by decide +kernel)
private theorem prime283 : Nat.Prime 283 :=
  lucasCertificate 9 283 3 [2, 3, 47]
    (primesCons prime2 (primesCons prime3 (primesCons prime47 primesNil))) (by decide +kernel)
private theorem prime136973 : Nat.Prime 136973 :=
  lucasCertificate 18 136973 2 [2, 2, 11, 11, 283]
    (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime11 (primesCons prime283 primesNil))))) (by decide +kernel)
private theorem prime62921 : Nat.Prime 62921 :=
  lucasCertificate 16 62921 14 [2, 2, 2, 5, 11, 11, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime11 (primesCons prime11 (primesCons prime13 primesNil))))))) (by decide +kernel)
private theorem prime1289 : Nat.Prime 1289 :=
  lucasCertificate 11 1289 6 [2, 2, 2, 7, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime23 primesNil))))) (by decide +kernel)
private theorem prime889411 : Nat.Prime 889411 :=
  lucasCertificate 20 889411 2 [2, 3, 5, 23, 1289]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime23 (primesCons prime1289 primesNil))))) (by decide +kernel)
private theorem prime46249373 : Nat.Prime 46249373 :=
  lucasCertificate 26 46249373 2 [2, 2, 13, 889411]
    (primesCons prime2 (primesCons prime2 (primesCons prime13 (primesCons prime889411 primesNil)))) (by decide +kernel)
private theorem prime2311 : Nat.Prime 2311 :=
  lucasCertificate 12 2311 3 [2, 3, 5, 7, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime11 primesNil))))) (by decide +kernel)
private theorem prime764816207 : Nat.Prime 764816207 :=
  lucasCertificate 30 764816207 7 [2, 7, 7, 11, 307, 2311]
    (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime11 (primesCons prime307 (primesCons prime2311 primesNil)))))) (by decide +kernel)
private theorem prime2897 : Nat.Prime 2897 :=
  lucasCertificate 12 2897 3 [2, 2, 2, 2, 181]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime181 primesNil))))) (by decide +kernel)
private theorem prime40559 : Nat.Prime 40559 :=
  lucasCertificate 16 40559 7 [2, 7, 2897]
    (primesCons prime2 (primesCons prime7 (primesCons prime2897 primesNil))) (by decide +kernel)
private theorem prime81119 : Nat.Prime 81119 :=
  lucasCertificate 17 81119 11 [2, 40559]
    (primesCons prime2 (primesCons prime40559 primesNil)) (by decide +kernel)
private theorem prime310523533 : Nat.Prime 310523533 :=
  lucasCertificate 29 310523533 5 [2, 2, 3, 11, 29, 81119]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime29 (primesCons prime81119 primesNil)))))) (by decide +kernel)
private theorem prime4968376529 : Nat.Prime 4968376529 :=
  lucasCertificate 33 4968376529 3 [2, 2, 2, 2, 310523533]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime310523533 primesNil))))) (by decide +kernel)
private theorem prime9936753059 : Nat.Prime 9936753059 :=
  lucasCertificate 34 9936753059 2 [2, 4968376529]
    (primesCons prime2 (primesCons prime4968376529 primesNil)) (by decide +kernel)
private theorem prime178861555063 : Nat.Prime 178861555063 :=
  lucasCertificate 38 178861555063 5 [2, 3, 3, 9936753059]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime9936753059 primesNil)))) (by decide +kernel)
private theorem prime4924663780370591017477 : Nat.Prime 4924663780370591017477 :=
  lucasCertificate 73 4924663780370591017477 6 [2, 2, 3, 3, 764816207, 178861555063]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime764816207 (primesCons prime178861555063 primesNil)))))) (by decide +kernel)
private theorem prime401269436807586568049477758786914749 : Nat.Prime 401269436807586568049477758786914749 :=
  lucasCertificate 119 401269436807586568049477758786914749 3 [2, 2, 7, 62921, 46249373, 4924663780370591017477]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime62921 (primesCons prime46249373 (primesCons prime4924663780370591017477 primesNil)))))) (by decide +kernel)
private theorem prime31553615058427282033030380863627213901971300781000523 : Nat.Prime 31553615058427282033030380863627213901971300781000523 :=
  lucasCertificate 175 31553615058427282033030380863627213901971300781000523 5 [2, 3, 3, 3, 3, 3, 7, 167, 211, 4789, 136973, 401269436807586568049477758786914749]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime167 (primesCons prime211 (primesCons prime4789 (primesCons prime136973 (primesCons prime401269436807586568049477758786914749 primesNil)))))))))))) (by decide +kernel)
private theorem prime4649 : Nat.Prime 4649 :=
  lucasCertificate 13 4649 3 [2, 2, 2, 7, 83]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime83 primesNil))))) (by decide +kernel)
private theorem prime409 : Nat.Prime 409 :=
  lucasCertificate 9 409 21 [2, 2, 2, 3, 17]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime17 primesNil))))) (by decide +kernel)
private theorem prime431 : Nat.Prime 431 :=
  lucasCertificate 9 431 7 [2, 5, 43]
    (primesCons prime2 (primesCons prime5 (primesCons prime43 primesNil))) (by decide +kernel)
private theorem prime863 : Nat.Prime 863 :=
  lucasCertificate 10 863 5 [2, 431]
    (primesCons prime2 (primesCons prime431 primesNil)) (by decide +kernel)
private theorem prime27617 : Nat.Prime 27617 :=
  lucasCertificate 15 27617 3 [2, 2, 2, 2, 2, 863]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime863 primesNil)))))) (by decide +kernel)
private theorem prime158134943 : Nat.Prime 158134943 :=
  lucasCertificate 28 158134943 5 [2, 7, 409, 27617]
    (primesCons prime2 (primesCons prime7 (primesCons prime409 (primesCons prime27617 primesNil)))) (by decide +kernel)
private theorem prime1031 : Nat.Prime 1031 :=
  lucasCertificate 11 1031 14 [2, 5, 103]
    (primesCons prime2 (primesCons prime5 (primesCons prime103 primesNil))) (by decide +kernel)
private theorem prime5790097 : Nat.Prime 5790097 :=
  lucasCertificate 23 5790097 5 [2, 2, 2, 2, 3, 3, 3, 13, 1031]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime13 (primesCons prime1031 primesNil))))))))) (by decide +kernel)
private theorem prime1103 : Nat.Prime 1103 :=
  lucasCertificate 11 1103 5 [2, 19, 29]
    (primesCons prime2 (primesCons prime19 (primesCons prime29 primesNil))) (by decide +kernel)
private theorem prime2207 : Nat.Prime 2207 :=
  lucasCertificate 12 2207 5 [2, 1103]
    (primesCons prime2 (primesCons prime1103 primesNil)) (by decide +kernel)
private theorem prime229 : Nat.Prime 229 :=
  lucasCertificate 8 229 6 [2, 2, 3, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime19 primesNil)))) (by decide +kernel)
private theorem prime64579 : Nat.Prime 64579 :=
  lucasCertificate 16 64579 2 [2, 3, 47, 229]
    (primesCons prime2 (primesCons prime3 (primesCons prime47 (primesCons prime229 primesNil)))) (by decide +kernel)
private theorem prime179012471369 : Nat.Prime 179012471369 :=
  lucasCertificate 38 179012471369 3 [2, 2, 2, 157, 2207, 64579]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime157 (primesCons prime2207 (primesCons prime64579 primesNil)))))) (by decide +kernel)
private theorem prime2506174599167 : Nat.Prime 2506174599167 :=
  lucasCertificate 42 2506174599167 5 [2, 7, 179012471369]
    (primesCons prime2 (primesCons prime7 (primesCons prime179012471369 primesNil))) (by decide +kernel)
private theorem prime11869993114996474244783 : Nat.Prime 11869993114996474244783 :=
  lucasCertificate 74 11869993114996474244783 5 [2, 409, 5790097, 2506174599167]
    (primesCons prime2 (primesCons prime409 (primesCons prime5790097 (primesCons prime2506174599167 primesNil)))) (by decide +kernel)
private theorem prime390428622407274859179143372492753 : Nat.Prime 390428622407274859179143372492753 :=
  lucasCertificate 109 390428622407274859179143372492753 3 [2, 2, 2, 2, 13, 158134943, 11869993114996474244783]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime13 (primesCons prime158134943 (primesCons prime11869993114996474244783 primesNil))))))) (by decide +kernel)
private theorem prime7260410662285683281295350154875234789 : Nat.Prime 7260410662285683281295350154875234789 :=
  lucasCertificate 123 7260410662285683281295350154875234789 2 [2, 2, 4649, 390428622407274859179143372492753]
    (primesCons prime2 (primesCons prime2 (primesCons prime4649 (primesCons prime390428622407274859179143372492753 primesNil)))) (by decide +kernel)
private theorem prime68133000528808063334666199016377080802238021 : Nat.Prime 68133000528808063334666199016377080802238021 :=
  lucasCertificate 146 68133000528808063334666199016377080802238021 2 [2, 2, 3, 5, 13, 53, 227, 7260410662285683281295350154875234789]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime13 (primesCons prime53 (primesCons prime227 (primesCons prime7260410662285683281295350154875234789 primesNil)))))))) (by decide +kernel)
private theorem prime116120299195257100886411626975193753598708699474679 : Nat.Prime 116120299195257100886411626975193753598708699474679 :=
  lucasCertificate 167 116120299195257100886411626975193753598708699474679 7 [2, 3, 7, 7, 11, 17, 31, 68133000528808063334666199016377080802238021]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime7 (primesCons prime11 (primesCons prime17 (primesCons prime31 (primesCons prime68133000528808063334666199016377080802238021 primesNil)))))))) (by decide +kernel)
private theorem prime2958745223495150930585768255327936841695097662614820921 : Nat.Prime 2958745223495150930585768255327936841695097662614820921 :=
  lucasCertificate 181 2958745223495150930585768255327936841695097662614820921 6 [2, 2, 2, 5, 7, 7, 13, 116120299195257100886411626975193753598708699474679]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime7 (primesCons prime7 (primesCons prime13 (primesCons prime116120299195257100886411626975193753598708699474679 primesNil)))))))) (by decide +kernel)
private theorem prime947 : Nat.Prime 947 :=
  lucasCertificate 10 947 2 [2, 11, 43]
    (primesCons prime2 (primesCons prime11 (primesCons prime43 primesNil))) (by decide +kernel)
private theorem prime3803 : Nat.Prime 3803 :=
  lucasCertificate 12 3803 2 [2, 1901]
    (primesCons prime2 (primesCons prime1901 primesNil)) (by decide +kernel)
private theorem prime3821 : Nat.Prime 3821 :=
  lucasCertificate 12 3821 3 [2, 2, 5, 191]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime191 primesNil)))) (by decide +kernel)
private theorem prime7643 : Nat.Prime 7643 :=
  lucasCertificate 13 7643 2 [2, 3821]
    (primesCons prime2 (primesCons prime3821 primesNil)) (by decide +kernel)
private theorem prime10141 : Nat.Prime 10141 :=
  lucasCertificate 14 10141 2 [2, 2, 3, 5, 13, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime13 (primesCons prime13 primesNil)))))) (by decide +kernel)
private theorem prime68713 : Nat.Prime 68713 :=
  lucasCertificate 17 68713 5 [2, 2, 2, 3, 7, 409]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime409 primesNil)))))) (by decide +kernel)
private theorem prime1093 : Nat.Prime 1093 :=
  lucasCertificate 11 1093 5 [2, 2, 3, 7, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime13 primesNil))))) (by decide +kernel)
private theorem prime2142281 : Nat.Prime 2142281 :=
  lucasCertificate 22 2142281 6 [2, 2, 2, 5, 7, 7, 1093]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime7 (primesCons prime7 (primesCons prime1093 primesNil))))))) (by decide +kernel)
private theorem prime616976929 : Nat.Prime 616976929 :=
  lucasCertificate 30 616976929 11 [2, 2, 2, 2, 2, 3, 3, 2142281]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime2142281 primesNil)))))))) (by decide +kernel)
private theorem prime66041 : Nat.Prime 66041 :=
  lucasCertificate 17 66041 3 [2, 2, 2, 5, 13, 127]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime13 (primesCons prime127 primesNil)))))) (by decide +kernel)
private theorem prime3435452821 : Nat.Prime 3435452821 :=
  lucasCertificate 32 3435452821 22 [2, 2, 3, 3, 5, 17, 17, 66041]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime17 (primesCons prime17 (primesCons prime66041 primesNil)))))))) (by decide +kernel)
private theorem prime743 : Nat.Prime 743 :=
  lucasCertificate 10 743 5 [2, 7, 53]
    (primesCons prime2 (primesCons prime7 (primesCons prime53 primesNil))) (by decide +kernel)
private theorem prime1549 : Nat.Prime 1549 :=
  lucasCertificate 11 1549 2 [2, 2, 3, 3, 43]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime43 primesNil))))) (by decide +kernel)
private theorem prime62530033 : Nat.Prime 62530033 :=
  lucasCertificate 26 62530033 5 [2, 2, 2, 2, 3, 29, 29, 1549]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime29 (primesCons prime29 (primesCons prime1549 primesNil)))))))) (by decide +kernel)
private theorem prime92919629039 : Nat.Prime 92919629039 :=
  lucasCertificate 37 92919629039 17 [2, 743, 62530033]
    (primesCons prime2 (primesCons prime743 (primesCons prime62530033 primesNil))) (by decide +kernel)
private theorem prime638442003416612138039 : Nat.Prime 638442003416612138039 :=
  lucasCertificate 70 638442003416612138039 7 [2, 3435452821, 92919629039]
    (primesCons prime2 (primesCons prime3435452821 (primesCons prime92919629039 primesNil))) (by decide +kernel)
private theorem prime34103569036459631495438780736550365781 : Nat.Prime 34103569036459631495438780736550365781 :=
  lucasCertificate 125 34103569036459631495438780736550365781 6 [2, 2, 3, 3, 5, 7, 68713, 616976929, 638442003416612138039]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime68713 (primesCons prime616976929 (primesCons prime638442003416612138039 primesNil))))))))) (by decide +kernel)
private theorem prime285646484296072729028702036790055459807484272701856866739 : Nat.Prime 285646484296072729028702036790055459807484272701856866739 :=
  lucasCertificate 188 285646484296072729028702036790055459807484272701856866739 2 [2, 3, 3, 947, 1667, 3803, 7643, 10141, 34103569036459631495438780736550365781]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime947 (primesCons prime1667 (primesCons prime3803 (primesCons prime7643 (primesCons prime10141 (primesCons prime34103569036459631495438780736550365781 primesNil))))))))) (by decide +kernel)
private theorem prime1423 : Nat.Prime 1423 :=
  lucasCertificate 11 1423 3 [2, 3, 3, 79]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime79 primesNil)))) (by decide +kernel)
private theorem prime1789 : Nat.Prime 1789 :=
  lucasCertificate 11 1789 6 [2, 2, 3, 149]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime149 primesNil)))) (by decide +kernel)
private theorem prime39887 : Nat.Prime 39887 :=
  lucasCertificate 16 39887 7 [2, 7, 7, 11, 37]
    (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime11 (primesCons prime37 primesNil))))) (by decide +kernel)
private theorem prime57751 : Nat.Prime 57751 :=
  lucasCertificate 16 57751 6 [2, 3, 5, 5, 5, 7, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime7 (primesCons prime11 primesNil))))))) (by decide +kernel)
private theorem prime2341 : Nat.Prime 2341 :=
  lucasCertificate 12 2341 7 [2, 2, 3, 3, 5, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime13 primesNil)))))) (by decide +kernel)
private theorem prime5981 : Nat.Prime 5981 :=
  lucasCertificate 13 5981 3 [2, 2, 5, 13, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime13 (primesCons prime23 primesNil))))) (by decide +kernel)
private theorem prime3187 : Nat.Prime 3187 :=
  lucasCertificate 12 3187 2 [2, 3, 3, 3, 59]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime59 primesNil))))) (by decide +kernel)
private theorem prime57367 : Nat.Prime 57367 :=
  lucasCertificate 16 57367 3 [2, 3, 3, 3187]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3187 primesNil)))) (by decide +kernel)
private theorem prime6884041 : Nat.Prime 6884041 :=
  lucasCertificate 23 6884041 7 [2, 2, 2, 3, 5, 57367]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime57367 primesNil)))))) (by decide +kernel)
private theorem prime6151 : Nat.Prime 6151 :=
  lucasCertificate 13 6151 3 [2, 3, 5, 5, 41]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime41 primesNil))))) (by decide +kernel)
private theorem prime12953 : Nat.Prime 12953 :=
  lucasCertificate 14 12953 3 [2, 2, 2, 1619]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime1619 primesNil)))) (by decide +kernel)
private theorem prime20237171363 : Nat.Prime 20237171363 :=
  lucasCertificate 35 20237171363 2 [2, 127, 6151, 12953]
    (primesCons prime2 (primesCons prime127 (primesCons prime6151 (primesCons prime12953 primesNil)))) (by decide +kernel)
private theorem prime5040961 : Nat.Prime 5040961 :=
  lucasCertificate 23 5040961 11 [2, 2, 2, 2, 2, 2, 3, 5, 59, 89]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime59 (primesCons prime89 primesNil)))))))))) (by decide +kernel)
private theorem prime5123209319677 : Nat.Prime 5123209319677 :=
  lucasCertificate 43 5123209319677 2 [2, 2, 3, 3, 7, 37, 109, 5040961]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime37 (primesCons prime109 (primesCons prime5040961 primesNil)))))))) (by decide +kernel)
private theorem prime219853434585739998179584550209721814443 : Nat.Prime 219853434585739998179584550209721814443 :=
  lucasCertificate 128 219853434585739998179584550209721814443 2 [2, 11, 2341, 5981, 6884041, 20237171363, 5123209319677]
    (primesCons prime2 (primesCons prime11 (primesCons prime2341 (primesCons prime5981 (primesCons prime6884041 (primesCons prime20237171363 (primesCons prime5123209319677 primesNil))))))) (by decide +kernel)
private theorem prime28335282459497268971694263083523938321339197487403869928107 : Nat.Prime 28335282459497268971694263083523938321339197487403869928107 :=
  lucasCertificate 195 28335282459497268971694263083523938321339197487403869928107 2 [2, 3, 3, 3, 11, 37, 1423, 1789, 39887, 57751, 219853434585739998179584550209721814443]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime11 (primesCons prime37 (primesCons prime1423 (primesCons prime1789 (primesCons prime39887 (primesCons prime57751 (primesCons prime219853434585739998179584550209721814443 primesNil))))))))))) (by decide +kernel)
private theorem prime3631 : Nat.Prime 3631 :=
  lucasCertificate 12 3631 15 [2, 3, 5, 11, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime11 (primesCons prime11 primesNil))))) (by decide +kernel)
private theorem prime252971 : Nat.Prime 252971 :=
  lucasCertificate 18 252971 2 [2, 5, 41, 617]
    (primesCons prime2 (primesCons prime5 (primesCons prime41 (primesCons prime617 primesNil)))) (by decide +kernel)
private theorem prime479 : Nat.Prime 479 :=
  lucasCertificate 9 479 13 [2, 239]
    (primesCons prime2 (primesCons prime239 primesNil)) (by decide +kernel)
private theorem prime1291 : Nat.Prime 1291 :=
  lucasCertificate 11 1291 2 [2, 3, 5, 43]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime43 primesNil)))) (by decide +kernel)
private theorem prime271 : Nat.Prime 271 :=
  lucasCertificate 9 271 6 [2, 3, 3, 3, 5]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 primesNil))))) (by decide +kernel)
private theorem prime2593 : Nat.Prime 2593 :=
  lucasCertificate 12 2593 7 [2, 2, 2, 2, 2, 3, 3, 3, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil))))))))) (by decide +kernel)
private theorem prime9754867 : Nat.Prime 9754867 :=
  lucasCertificate 24 9754867 2 [2, 3, 3, 11, 19, 2593]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime11 (primesCons prime19 (primesCons prime2593 primesNil)))))) (by decide +kernel)
private theorem prime359 : Nat.Prime 359 :=
  lucasCertificate 9 359 7 [2, 179]
    (primesCons prime2 (primesCons prime179 primesNil)) (by decide +kernel)
private theorem prime1433 : Nat.Prime 1433 :=
  lucasCertificate 11 1433 3 [2, 2, 2, 179]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime179 primesNil)))) (by decide +kernel)
private theorem prime8011 : Nat.Prime 8011 :=
  lucasCertificate 13 8011 14 [2, 3, 3, 5, 89]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime89 primesNil))))) (by decide +kernel)
private theorem prime677 : Nat.Prime 677 :=
  lucasCertificate 10 677 2 [2, 2, 13, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime13 (primesCons prime13 primesNil)))) (by decide +kernel)
private theorem prime9479 : Nat.Prime 9479 :=
  lucasCertificate 14 9479 7 [2, 7, 677]
    (primesCons prime2 (primesCons prime7 (primesCons prime677 primesNil))) (by decide +kernel)
private theorem prime18959 : Nat.Prime 18959 :=
  lucasCertificate 15 18959 13 [2, 9479]
    (primesCons prime2 (primesCons prime9479 primesNil)) (by decide +kernel)
private theorem prime53419 : Nat.Prime 53419 :=
  lucasCertificate 16 53419 2 [2, 3, 29, 307]
    (primesCons prime2 (primesCons prime3 (primesCons prime29 (primesCons prime307 primesNil)))) (by decide +kernel)
private theorem prime100172795290174964569 : Nat.Prime 100172795290174964569 :=
  lucasCertificate 67 100172795290174964569 23 [2, 2, 2, 3, 359, 1433, 8011, 18959, 53419]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime359 (primesCons prime1433 (primesCons prime8011 (primesCons prime18959 (primesCons prime53419 primesNil))))))))) (by decide +kernel)
private theorem prime400691181160699858277 : Nat.Prime 400691181160699858277 :=
  lucasCertificate 69 400691181160699858277 2 [2, 2, 100172795290174964569]
    (primesCons prime2 (primesCons prime2 (primesCons prime100172795290174964569 primesNil))) (by decide +kernel)
private theorem prime2392117778340866039579522305309 : Nat.Prime 2392117778340866039579522305309 :=
  lucasCertificate 101 2392117778340866039579522305309 2 [2, 2, 3, 3, 17, 9754867, 400691181160699858277]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime17 (primesCons prime9754867 (primesCons prime400691181160699858277 primesNil))))))) (by decide +kernel)
private theorem prime2593055671721498786904202178954957 : Nat.Prime 2593055671721498786904202178954957 :=
  lucasCertificate 111 2593055671721498786904202178954957 2 [2, 2, 271, 2392117778340866039579522305309]
    (primesCons prime2 (primesCons prime2 (primesCons prime271 (primesCons prime2392117778340866039579522305309 primesNil)))) (by decide +kernel)
private theorem prime248933344485263883542803409179675873 : Nat.Prime 248933344485263883542803409179675873 :=
  lucasCertificate 118 248933344485263883542803409179675873 10 [2, 2, 2, 2, 2, 3, 2593055671721498786904202178954957]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime2593055671721498786904202178954957 primesNil))))))) (by decide +kernel)
private theorem prime2943844332276076031511248880409473020562913117 : Nat.Prime 2943844332276076031511248880409473020562913117 :=
  lucasCertificate 152 2943844332276076031511248880409473020562913117 2 [2, 2, 3, 17, 83, 541, 1291, 248933344485263883542803409179675873]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime83 (primesCons prime541 (primesCons prime1291 (primesCons prime248933344485263883542803409179675873 primesNil)))))))) (by decide +kernel)
private theorem prime2820202870320480838187776427432275153699270766087 : Nat.Prime 2820202870320480838187776427432275153699270766087 :=
  lucasCertificate 161 2820202870320480838187776427432275153699270766087 5 [2, 479, 2943844332276076031511248880409473020562913117]
    (primesCons prime2 (primesCons prime479 (primesCons prime2943844332276076031511248880409473020562913117 primesNil))) (by decide +kernel)
private theorem prime2890956329517277572193085333206489053812238393381596908521493 : Nat.Prime 2890956329517277572193085333206489053812238393381596908521493 :=
  lucasCertificate 201 2890956329517277572193085333206489053812238393381596908521493 2 [2, 2, 3, 3, 31, 3631, 252971, 2820202870320480838187776427432275153699270766087]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime31 (primesCons prime3631 (primesCons prime252971 (primesCons prime2820202870320480838187776427432275153699270766087 primesNil)))))))) (by decide +kernel)
private theorem prime1671121 : Nat.Prime 1671121 :=
  lucasCertificate 21 1671121 23 [2, 2, 2, 2, 3, 3, 5, 11, 211]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime11 (primesCons prime211 primesNil))))))))) (by decide +kernel)
private theorem prime63743 : Nat.Prime 63743 :=
  lucasCertificate 16 63743 5 [2, 7, 29, 157]
    (primesCons prime2 (primesCons prime7 (primesCons prime29 (primesCons prime157 primesNil)))) (by decide +kernel)
private theorem prime23773 : Nat.Prime 23773 :=
  lucasCertificate 15 23773 5 [2, 2, 3, 7, 283]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime283 primesNil))))) (by decide +kernel)
private theorem prime570553 : Nat.Prime 570553 :=
  lucasCertificate 20 570553 10 [2, 2, 2, 3, 23773]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime23773 primesNil))))) (by decide +kernel)
private theorem prime653 : Nat.Prime 653 :=
  lucasCertificate 10 653 2 [2, 2, 163]
    (primesCons prime2 (primesCons prime2 (primesCons prime163 primesNil))) (by decide +kernel)
private theorem prime208961 : Nat.Prime 208961 :=
  lucasCertificate 18 208961 3 [2, 2, 2, 2, 2, 2, 5, 653]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime653 primesNil)))))))) (by decide +kernel)
private theorem prime1671689 : Nat.Prime 1671689 :=
  lucasCertificate 21 1671689 3 [2, 2, 2, 208961]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime208961 primesNil)))) (by decide +kernel)
private theorem prime7309 : Nat.Prime 7309 :=
  lucasCertificate 13 7309 6 [2, 2, 3, 3, 7, 29]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime29 primesNil)))))) (by decide +kernel)
private theorem prime1069 : Nat.Prime 1069 :=
  lucasCertificate 11 1069 6 [2, 2, 3, 89]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime89 primesNil)))) (by decide +kernel)
private theorem prime924385681 : Nat.Prime 924385681 :=
  lucasCertificate 30 924385681 11 [2, 2, 2, 2, 3, 3, 5, 1069, 1201]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime1069 (primesCons prime1201 primesNil))))))))) (by decide +kernel)
private theorem prime197 : Nat.Prime 197 :=
  lucasCertificate 8 197 2 [2, 2, 7, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime7 primesNil)))) (by decide +kernel)
private theorem prime9851 : Nat.Prime 9851 :=
  lucasCertificate 14 9851 2 [2, 5, 5, 197]
    (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime197 primesNil)))) (by decide +kernel)
private theorem prime17846229217 : Nat.Prime 17846229217 :=
  lucasCertificate 35 17846229217 5 [2, 2, 2, 2, 2, 3, 113, 167, 9851]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime113 (primesCons prime167 (primesCons prime9851 primesNil))))))))) (by decide +kernel)
private theorem prime405614643294230151764584853 : Nat.Prime 405614643294230151764584853 :=
  lucasCertificate 89 405614643294230151764584853 3 [2, 2, 29, 29, 7309, 924385681, 17846229217]
    (primesCons prime2 (primesCons prime2 (primesCons prime29 (primesCons prime29 (primesCons prime7309 (primesCons prime924385681 (primesCons prime17846229217 primesNil))))))) (by decide +kernel)
private theorem prime3516892283346824413565555046404946489863 : Nat.Prime 3516892283346824413565555046404946489863 :=
  lucasCertificate 132 3516892283346824413565555046404946489863 5 [2, 53, 167, 293, 1671689, 405614643294230151764584853]
    (primesCons prime2 (primesCons prime53 (primesCons prime167 (primesCons prime293 (primesCons prime1671689 (primesCons prime405614643294230151764584853 primesNil)))))) (by decide +kernel)
private theorem prime759648733202914073330159890023468441810409 : Nat.Prime 759648733202914073330159890023468441810409 :=
  lucasCertificate 140 759648733202914073330159890023468441810409 13 [2, 2, 2, 3, 3, 3, 3516892283346824413565555046404946489863]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3516892283346824413565555046404946489863 primesNil))))))) (by decide +kernel)
private theorem prime55254964740486633032028765857881142869874097927561023 : Nat.Prime 55254964740486633032028765857881142869874097927561023 :=
  lucasCertificate 176 55254964740486633032028765857881142869874097927561023 5 [2, 63743, 570553, 759648733202914073330159890023468441810409]
    (primesCons prime2 (primesCons prime63743 (primesCons prime570553 (primesCons prime759648733202914073330159890023468441810409 primesNil)))) (by decide +kernel)
private theorem prime110509929480973266064057531715762285739748195855122047 : Nat.Prime 110509929480973266064057531715762285739748195855122047 :=
  lucasCertificate 177 110509929480973266064057531715762285739748195855122047 5 [2, 55254964740486633032028765857881142869874097927561023]
    (primesCons prime2 (primesCons prime55254964740486633032028765857881142869874097927561023 primesNil)) (by decide +kernel)
private theorem prime302498409809516234536787106018820521427202353991584938079077307 : Nat.Prime 302498409809516234536787106018820521427202353991584938079077307 :=
  lucasCertificate 208 302498409809516234536787106018820521427202353991584938079077307 7 [2, 3, 3, 7, 13, 1671121, 110509929480973266064057531715762285739748195855122047]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime13 (primesCons prime1671121 (primesCons prime110509929480973266064057531715762285739748195855122047 primesNil))))))) (by decide +kernel)
private theorem prime3853 : Nat.Prime 3853 :=
  lucasCertificate 12 3853 2 [2, 2, 3, 3, 107]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime107 primesNil))))) (by decide +kernel)
private theorem prime2803 : Nat.Prime 2803 :=
  lucasCertificate 12 2803 2 [2, 3, 467]
    (primesCons prime2 (primesCons prime3 (primesCons prime467 primesNil))) (by decide +kernel)
private theorem prime3329 : Nat.Prime 3329 :=
  lucasCertificate 12 3329 3 [2, 2, 2, 2, 2, 2, 2, 2, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime13 primesNil))))))))) (by decide +kernel)
private theorem prime4793 : Nat.Prime 4793 :=
  lucasCertificate 13 4793 3 [2, 2, 2, 599]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime599 primesNil)))) (by decide +kernel)
private theorem prime12071 : Nat.Prime 12071 :=
  lucasCertificate 14 12071 11 [2, 5, 17, 71]
    (primesCons prime2 (primesCons prime5 (primesCons prime17 (primesCons prime71 primesNil)))) (by decide +kernel)
private theorem prime3581 : Nat.Prime 3581 :=
  lucasCertificate 12 3581 2 [2, 2, 5, 179]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime179 primesNil)))) (by decide +kernel)
private theorem prime7489 : Nat.Prime 7489 :=
  lucasCertificate 13 7489 7 [2, 2, 2, 2, 2, 2, 3, 3, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime13 primesNil))))))))) (by decide +kernel)
private theorem prime74891 : Nat.Prime 74891 :=
  lucasCertificate 17 74891 2 [2, 5, 7489]
    (primesCons prime2 (primesCons prime5 (primesCons prime7489 primesNil))) (by decide +kernel)
private theorem prime9901 : Nat.Prime 9901 :=
  lucasCertificate 14 9901 2 [2, 2, 3, 3, 5, 5, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime11 primesNil))))))) (by decide +kernel)
private theorem prime4851491 : Nat.Prime 4851491 :=
  lucasCertificate 23 4851491 2 [2, 5, 7, 7, 9901]
    (primesCons prime2 (primesCons prime5 (primesCons prime7 (primesCons prime7 (primesCons prime9901 primesNil))))) (by decide +kernel)
private theorem prime9702983 : Nat.Prime 9702983 :=
  lucasCertificate 24 9702983 5 [2, 4851491]
    (primesCons prime2 (primesCons prime4851491 primesNil)) (by decide +kernel)
private theorem prime1847 : Nat.Prime 1847 :=
  lucasCertificate 11 1847 5 [2, 13, 71]
    (primesCons prime2 (primesCons prime13 (primesCons prime71 primesNil))) (by decide +kernel)
private theorem prime2647 : Nat.Prime 2647 :=
  lucasCertificate 12 2647 3 [2, 3, 3, 3, 7, 7]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime7 primesNil)))))) (by decide +kernel)
private theorem prime10589 : Nat.Prime 10589 :=
  lucasCertificate 14 10589 2 [2, 2, 2647]
    (primesCons prime2 (primesCons prime2 (primesCons prime2647 primesNil))) (by decide +kernel)
private theorem prime21179 : Nat.Prime 21179 :=
  lucasCertificate 15 21179 2 [2, 10589]
    (primesCons prime2 (primesCons prime10589 primesNil)) (by decide +kernel)
private theorem prime74293 : Nat.Prime 74293 :=
  lucasCertificate 17 74293 5 [2, 2, 3, 41, 151]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime41 (primesCons prime151 primesNil))))) (by decide +kernel)
private theorem prime116246592904361 : Nat.Prime 116246592904361 :=
  lucasCertificate 47 116246592904361 6 [2, 2, 2, 5, 1847, 21179, 74293]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime1847 (primesCons prime21179 (primesCons prime74293 primesNil))))))) (by decide +kernel)
private theorem prime195412334039259007260768493841159 : Nat.Prime 195412334039259007260768493841159 :=
  lucasCertificate 108 195412334039259007260768493841159 7 [2, 17, 19, 3581, 74891, 9702983, 116246592904361]
    (primesCons prime2 (primesCons prime17 (primesCons prime19 (primesCons prime3581 (primesCons prime74891 (primesCons prime9702983 (primesCons prime116246592904361 primesNil))))))) (by decide +kernel)
private theorem prime693493751551241270133552527812049304967 : Nat.Prime 693493751551241270133552527812049304967 :=
  lucasCertificate 130 693493751551241270133552527812049304967 3 [2, 3, 7, 7, 12071, 195412334039259007260768493841159]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime7 (primesCons prime12071 (primesCons prime195412334039259007260768493841159 primesNil)))))) (by decide +kernel)
private theorem prime49456252280607126796089511803850661568526019604500598793 : Nat.Prime 49456252280607126796089511803850661568526019604500598793 :=
  lucasCertificate 186 49456252280607126796089511803850661568526019604500598793 5 [2, 2, 2, 3, 29, 29, 79, 2803, 3329, 4793, 693493751551241270133552527812049304967]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime29 (primesCons prime29 (primesCons prime79 (primesCons prime2803 (primesCons prime3329 (primesCons prime4793 (primesCons prime693493751551241270133552527812049304967 primesNil))))))))))) (by decide +kernel)
private theorem prime32489617276339063752479257571130340133511993477912007618977644501 : Nat.Prime 32489617276339063752479257571130340133511993477912007618977644501 :=
  lucasCertificate 215 32489617276339063752479257571130340133511993477912007618977644501 3 [2, 2, 5, 5, 5, 11, 31, 3853, 49456252280607126796089511803850661568526019604500598793]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime11 (primesCons prime31 (primesCons prime3853 (primesCons prime49456252280607126796089511803850661568526019604500598793 primesNil))))))))) (by decide +kernel)
private theorem prime28631 : Nat.Prime 28631 :=
  lucasCertificate 15 28631 11 [2, 5, 7, 409]
    (primesCons prime2 (primesCons prime5 (primesCons prime7 (primesCons prime409 primesNil)))) (by decide +kernel)
private theorem prime3877 : Nat.Prime 3877 :=
  lucasCertificate 12 3877 2 [2, 2, 3, 17, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime19 primesNil))))) (by decide +kernel)
private theorem prime4273 : Nat.Prime 4273 :=
  lucasCertificate 13 4273 5 [2, 2, 2, 2, 3, 89]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime89 primesNil)))))) (by decide +kernel)
private theorem prime1119527 : Nat.Prime 1119527 :=
  lucasCertificate 21 1119527 5 [2, 131, 4273]
    (primesCons prime2 (primesCons prime131 (primesCons prime4273 primesNil))) (by decide +kernel)
private theorem prime3299 : Nat.Prime 3299 :=
  lucasCertificate 12 3299 2 [2, 17, 97]
    (primesCons prime2 (primesCons prime17 (primesCons prime97 primesNil))) (by decide +kernel)
private theorem prime569 : Nat.Prime 569 :=
  lucasCertificate 10 569 3 [2, 2, 2, 71]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime71 primesNil)))) (by decide +kernel)
private theorem prime2003 : Nat.Prime 2003 :=
  lucasCertificate 11 2003 5 [2, 7, 11, 13]
    (primesCons prime2 (primesCons prime7 (primesCons prime11 (primesCons prime13 primesNil)))) (by decide +kernel)
private theorem prime172259 : Nat.Prime 172259 :=
  lucasCertificate 18 172259 2 [2, 43, 2003]
    (primesCons prime2 (primesCons prime43 (primesCons prime2003 primesNil))) (by decide +kernel)
private theorem prime1871 : Nat.Prime 1871 :=
  lucasCertificate 11 1871 14 [2, 5, 11, 17]
    (primesCons prime2 (primesCons prime5 (primesCons prime11 (primesCons prime17 primesNil)))) (by decide +kernel)
private theorem prime22453 : Nat.Prime 22453 :=
  lucasCertificate 15 22453 5 [2, 2, 3, 1871]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime1871 primesNil)))) (by decide +kernel)
private theorem prime1481899 : Nat.Prime 1481899 :=
  lucasCertificate 21 1481899 2 [2, 3, 11, 22453]
    (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime22453 primesNil)))) (by decide +kernel)
private theorem prime193 : Nat.Prime 193 :=
  lucasCertificate 8 193 5 [2, 2, 2, 2, 2, 2, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 primesNil))))))) (by decide +kernel)
private theorem prime3767 : Nat.Prime 3767 :=
  lucasCertificate 12 3767 5 [2, 7, 269]
    (primesCons prime2 (primesCons prime7 (primesCons prime269 primesNil))) (by decide +kernel)
private theorem prime197752433 : Nat.Prime 197752433 :=
  lucasCertificate 28 197752433 3 [2, 2, 2, 2, 17, 193, 3767]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime17 (primesCons prime193 (primesCons prime3767 primesNil))))))) (by decide +kernel)
private theorem prime395504867 : Nat.Prime 395504867 :=
  lucasCertificate 29 395504867 2 [2, 197752433]
    (primesCons prime2 (primesCons prime197752433 primesNil)) (by decide +kernel)
private theorem prime6373 : Nat.Prime 6373 :=
  lucasCertificate 13 6373 2 [2, 2, 3, 3, 3, 59]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime59 primesNil)))))) (by decide +kernel)
private theorem prime1709 : Nat.Prime 1709 :=
  lucasCertificate 11 1709 3 [2, 2, 7, 61]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime61 primesNil)))) (by decide +kernel)
private theorem prime20509 : Nat.Prime 20509 :=
  lucasCertificate 15 20509 2 [2, 2, 3, 1709]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime1709 primesNil)))) (by decide +kernel)
private theorem prime3136892569 : Nat.Prime 3136892569 :=
  lucasCertificate 32 3136892569 7 [2, 2, 2, 3, 6373, 20509]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime6373 (primesCons prime20509 primesNil)))))) (by decide +kernel)
private theorem prime188213554141 : Nat.Prime 188213554141 :=
  lucasCertificate 38 188213554141 10 [2, 2, 3, 5, 3136892569]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime3136892569 primesNil))))) (by decide +kernel)
private theorem prime49238923260266761808503337623667725303 : Nat.Prime 49238923260266761808503337623667725303 :=
  lucasCertificate 126 49238923260266761808503337623667725303 3 [2, 3, 3, 11, 23, 569, 172259, 1481899, 395504867, 188213554141]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime11 (primesCons prime23 (primesCons prime569 (primesCons prime172259 (primesCons prime1481899 (primesCons prime395504867 (primesCons prime188213554141 primesNil)))))))))) (by decide +kernel)
private theorem prime6499537870355212558722440566324139739997 : Nat.Prime 6499537870355212558722440566324139739997 :=
  lucasCertificate 133 6499537870355212558722440566324139739997 5 [2, 2, 3, 11, 49238923260266761808503337623667725303]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime49238923260266761808503337623667725303 primesNil))))) (by decide +kernel)
private theorem prime900562968240677541711463919988740154094504327 : Nat.Prime 900562968240677541711463919988740154094504327 :=
  lucasCertificate 150 900562968240677541711463919988740154094504327 3 [2, 3, 7, 3299, 6499537870355212558722440566324139739997]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime3299 (primesCons prime6499537870355212558722440566324139739997 primesNil))))) (by decide +kernel)
private theorem prime16932960899602568875079274387325714373614184902055354260957 : Nat.Prime 16932960899602568875079274387325714373614184902055354260957 :=
  lucasCertificate 194 16932960899602568875079274387325714373614184902055354260957 2 [2, 2, 3, 19, 19, 3877, 1119527, 900562968240677541711463919988740154094504327]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime19 (primesCons prime19 (primesCons prime3877 (primesCons prime1119527 (primesCons prime900562968240677541711463919988740154094504327 primesNil)))))))) (by decide +kernel)
private theorem prime3577880113951926083032472922778396258344394232128911737099493818461 : Nat.Prime 3577880113951926083032472922778396258344394232128911737099493818461 :=
  lucasCertificate 222 3577880113951926083032472922778396258344394232128911737099493818461 2 [2, 2, 3, 3, 5, 41, 28631, 16932960899602568875079274387325714373614184902055354260957]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime41 (primesCons prime28631 (primesCons prime16932960899602568875079274387325714373614184902055354260957 primesNil)))))))) (by decide +kernel)
private theorem prime1187 : Nat.Prime 1187 :=
  lucasCertificate 11 1187 2 [2, 593]
    (primesCons prime2 (primesCons prime593 primesNil)) (by decide +kernel)
private theorem prime6599 : Nat.Prime 6599 :=
  lucasCertificate 13 6599 13 [2, 3299]
    (primesCons prime2 (primesCons prime3299 primesNil)) (by decide +kernel)
private theorem prime15329 : Nat.Prime 15329 :=
  lucasCertificate 14 15329 3 [2, 2, 2, 2, 2, 479]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime479 primesNil)))))) (by decide +kernel)
private theorem prime183949 : Nat.Prime 183949 :=
  lucasCertificate 18 183949 6 [2, 2, 3, 15329]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime15329 primesNil)))) (by decide +kernel)
private theorem prime2153 : Nat.Prime 2153 :=
  lucasCertificate 12 2153 3 [2, 2, 2, 269]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime269 primesNil)))) (by decide +kernel)
private theorem prime2797 : Nat.Prime 2797 :=
  lucasCertificate 12 2797 2 [2, 2, 3, 233]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime233 primesNil)))) (by decide +kernel)
private theorem prime4967 : Nat.Prime 4967 :=
  lucasCertificate 13 4967 5 [2, 13, 191]
    (primesCons prime2 (primesCons prime13 (primesCons prime191 primesNil))) (by decide +kernel)
private theorem prime635777 : Nat.Prime 635777 :=
  lucasCertificate 20 635777 3 [2, 2, 2, 2, 2, 2, 2, 4967]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime4967 primesNil)))))))) (by decide +kernel)
private theorem prime7537 : Nat.Prime 7537 :=
  lucasCertificate 13 7537 7 [2, 2, 2, 2, 3, 157]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime157 primesNil)))))) (by decide +kernel)
private theorem prime315905819 : Nat.Prime 315905819 :=
  lucasCertificate 29 315905819 2 [2, 19, 1103, 7537]
    (primesCons prime2 (primesCons prime19 (primesCons prime1103 (primesCons prime7537 primesNil)))) (by decide +kernel)
private theorem prime3491 : Nat.Prime 3491 :=
  lucasCertificate 12 3491 2 [2, 5, 349]
    (primesCons prime2 (primesCons prime5 (primesCons prime349 primesNil))) (by decide +kernel)
private theorem prime1063 : Nat.Prime 1063 :=
  lucasCertificate 11 1063 3 [2, 3, 3, 59]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime59 primesNil)))) (by decide +kernel)
private theorem prime2657 : Nat.Prime 2657 :=
  lucasCertificate 12 2657 3 [2, 2, 2, 2, 2, 83]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime83 primesNil)))))) (by decide +kernel)
private theorem prime6043 : Nat.Prime 6043 :=
  lucasCertificate 13 6043 5 [2, 3, 19, 53]
    (primesCons prime2 (primesCons prime3 (primesCons prime19 (primesCons prime53 primesNil)))) (by decide +kernel)
private theorem prime921660919903 : Nat.Prime 921660919903 :=
  lucasCertificate 40 921660919903 3 [2, 3, 3, 3, 1063, 2657, 6043]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime1063 (primesCons prime2657 (primesCons prime6043 primesNil))))))) (by decide +kernel)
private theorem prime36866436796121 : Nat.Prime 36866436796121 :=
  lucasCertificate 46 36866436796121 6 [2, 2, 2, 5, 921660919903]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime921660919903 primesNil))))) (by decide +kernel)
private theorem prime32947387098946153217 : Nat.Prime 32947387098946153217 :=
  lucasCertificate 65 32947387098946153217 3 [2, 2, 2, 2, 2, 2, 2, 2, 3491, 36866436796121]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3491 (primesCons prime36866436796121 primesNil)))))))))) (by decide +kernel)
private theorem prime3955593218294064576000263229150810642629941126847 : Nat.Prime 3955593218294064576000263229150810642629941126847 :=
  lucasCertificate 162 3955593218294064576000263229150810642629941126847 5 [2, 17, 17, 199, 863, 2153, 2797, 635777, 315905819, 32947387098946153217]
    (primesCons prime2 (primesCons prime17 (primesCons prime17 (primesCons prime199 (primesCons prime863 (primesCons prime2153 (primesCons prime2797 (primesCons prime635777 (primesCons prime315905819 (primesCons prime32947387098946153217 primesNil)))))))))) (by decide +kernel)
private theorem prime2153033811345583218966140143823942717289298453658497563379612807 : Nat.Prime 2153033811345583218966140143823942717289298453658497563379612807 :=
  lucasCertificate 211 2153033811345583218966140143823942717289298453658497563379612807 5 [2, 3, 3, 29, 859, 6599, 183949, 3955593218294064576000263229150810642629941126847]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime29 (primesCons prime859 (primesCons prime6599 (primesCons prime183949 (primesCons prime3955593218294064576000263229150810642629941126847 primesNil)))))))) (by decide +kernel)
private theorem prime403792879182618750384223719413605160856738767789836584021592863501623 : Nat.Prime 403792879182618750384223719413605160856738767789836584021592863501623 :=
  lucasCertificate 228 403792879182618750384223719413605160856738767789836584021592863501623 5 [2, 79, 1187, 2153033811345583218966140143823942717289298453658497563379612807]
    (primesCons prime2 (primesCons prime79 (primesCons prime1187 (primesCons prime2153033811345583218966140143823942717289298453658497563379612807 primesNil)))) (by decide +kernel)
private theorem prime13217 : Nat.Prime 13217 :=
  lucasCertificate 14 13217 3 [2, 2, 2, 2, 2, 7, 59]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime59 primesNil))))))) (by decide +kernel)
private theorem prime16931 : Nat.Prime 16931 :=
  lucasCertificate 15 16931 2 [2, 5, 1693]
    (primesCons prime2 (primesCons prime5 (primesCons prime1693 primesNil))) (by decide +kernel)
private theorem prime337 : Nat.Prime 337 :=
  lucasCertificate 9 337 10 [2, 2, 2, 2, 3, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime7 primesNil)))))) (by decide +kernel)
private theorem prime103123 : Nat.Prime 103123 :=
  lucasCertificate 17 103123 3 [2, 3, 3, 17, 337]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime17 (primesCons prime337 primesNil))))) (by decide +kernel)
private theorem prime4027 : Nat.Prime 4027 :=
  lucasCertificate 12 4027 3 [2, 3, 11, 61]
    (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime61 primesNil)))) (by decide +kernel)
private theorem prime144973 : Nat.Prime 144973 :=
  lucasCertificate 18 144973 2 [2, 2, 3, 3, 4027]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime4027 primesNil))))) (by decide +kernel)
private theorem prime2683 : Nat.Prime 2683 :=
  lucasCertificate 12 2683 2 [2, 3, 3, 149]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime149 primesNil)))) (by decide +kernel)
private theorem prime10733 : Nat.Prime 10733 :=
  lucasCertificate 14 10733 2 [2, 2, 2683]
    (primesCons prime2 (primesCons prime2 (primesCons prime2683 primesNil))) (by decide +kernel)
private theorem prime1287961 : Nat.Prime 1287961 :=
  lucasCertificate 21 1287961 14 [2, 2, 2, 3, 5, 10733]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime10733 primesNil)))))) (by decide +kernel)
private theorem prime138181 : Nat.Prime 138181 :=
  lucasCertificate 18 138181 2 [2, 2, 3, 5, 7, 7, 47]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime7 (primesCons prime47 primesNil))))))) (by decide +kernel)
private theorem prime572985689 : Nat.Prime 572985689 :=
  lucasCertificate 30 572985689 3 [2, 2, 2, 11, 61, 173, 617]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime61 (primesCons prime173 (primesCons prime617 primesNil))))))) (by decide +kernel)
private theorem prime329431 : Nat.Prime 329431 :=
  lucasCertificate 19 329431 6 [2, 3, 5, 79, 139]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime79 (primesCons prime139 primesNil))))) (by decide +kernel)
private theorem prime782728057 : Nat.Prime 782728057 :=
  lucasCertificate 30 782728057 5 [2, 2, 2, 3, 3, 3, 11, 329431]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime11 (primesCons prime329431 primesNil)))))))) (by decide +kernel)
private theorem prime3130912229 : Nat.Prime 3130912229 :=
  lucasCertificate 32 3130912229 2 [2, 2, 782728057]
    (primesCons prime2 (primesCons prime2 (primesCons prime782728057 primesNil))) (by decide +kernel)
private theorem prime441316103580094332127 : Nat.Prime 441316103580094332127 :=
  lucasCertificate 69 441316103580094332127 6 [2, 3, 41, 572985689, 3130912229]
    (primesCons prime2 (primesCons prime3 (primesCons prime41 (primesCons prime572985689 (primesCons prime3130912229 primesNil))))) (by decide +kernel)
private theorem prime16582089618353171973685737185041 : Nat.Prime 16582089618353171973685737185041 :=
  lucasCertificate 104 16582089618353171973685737185041 13 [2, 2, 2, 2, 3, 5, 11, 103, 138181, 441316103580094332127]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime11 (primesCons prime103 (primesCons prime138181 (primesCons prime441316103580094332127 primesNil)))))))))) (by decide +kernel)
private theorem prime45633910629707929271583148733232833 : Nat.Prime 45633910629707929271583148733232833 :=
  lucasCertificate 116 45633910629707929271583148733232833 3 [2, 2, 2, 2, 2, 2, 43, 16582089618353171973685737185041]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime43 (primesCons prime16582089618353171973685737185041 primesNil)))))))) (by decide +kernel)
private theorem prime869897854299562265015579044967360549406188389287173731 : Nat.Prime 869897854299562265015579044967360549406188389287173731 :=
  lucasCertificate 180 869897854299562265015579044967360549406188389287173731 3 [2, 3, 3, 5, 11, 103123, 144973, 1287961, 45633910629707929271583148733232833]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime11 (primesCons prime103123 (primesCons prime144973 (primesCons prime1287961 (primesCons prime45633910629707929271583148733232833 primesNil))))))))) (by decide +kernel)
private theorem prime186450426499150977634379150182124190717524794606255668807617 : Nat.Prime 186450426499150977634379150182124190717524794606255668807617 :=
  lucasCertificate 197 186450426499150977634379150182124190717524794606255668807617 3 [2, 2, 2, 2, 2, 2, 17, 197, 869897854299562265015579044967360549406188389287173731]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime17 (primesCons prime197 (primesCons prime869897854299562265015579044967360549406188389287173731 primesNil))))))))) (by decide +kernel)
private theorem prime46646674135595742607466312606330246616887441385394805609449656945988763 : Nat.Prime 46646674135595742607466312606330246616887441385394805609449656945988763 :=
  lucasCertificate 235 46646674135595742607466312606330246616887441385394805609449656945988763 2 [2, 13, 43, 13217, 16931, 186450426499150977634379150182124190717524794606255668807617]
    (primesCons prime2 (primesCons prime13 (primesCons prime43 (primesCons prime13217 (primesCons prime16931 (primesCons prime186450426499150977634379150182124190717524794606255668807617 primesNil)))))) (by decide +kernel)
private theorem prime38149 : Nat.Prime 38149 :=
  lucasCertificate 16 38149 6 [2, 2, 3, 11, 17, 17]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime17 (primesCons prime17 primesNil)))))) (by decide +kernel)
private theorem prime487 : Nat.Prime 487 :=
  lucasCertificate 9 487 3 [2, 3, 3, 3, 3, 3]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil)))))) (by decide +kernel)
private theorem prime124673 : Nat.Prime 124673 :=
  lucasCertificate 17 124673 3 [2, 2, 2, 2, 2, 2, 2, 2, 487]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime487 primesNil))))))))) (by decide +kernel)
private theorem prime31391 : Nat.Prime 31391 :=
  lucasCertificate 15 31391 31 [2, 5, 43, 73]
    (primesCons prime2 (primesCons prime5 (primesCons prime43 (primesCons prime73 primesNil)))) (by decide +kernel)
private theorem prime112442563 : Nat.Prime 112442563 :=
  lucasCertificate 27 112442563 17 [2, 3, 3, 199, 31391]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime199 (primesCons prime31391 primesNil))))) (by decide +kernel)
private theorem prime40087 : Nat.Prime 40087 :=
  lucasCertificate 16 40087 3 [2, 3, 3, 17, 131]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime17 (primesCons prime131 primesNil))))) (by decide +kernel)
private theorem prime1174361 : Nat.Prime 1174361 :=
  lucasCertificate 21 1174361 3 [2, 2, 2, 5, 11, 17, 157]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime11 (primesCons prime17 (primesCons prime157 primesNil))))))) (by decide +kernel)
private theorem prime213733703 : Nat.Prime 213733703 :=
  lucasCertificate 28 213733703 7 [2, 7, 13, 1174361]
    (primesCons prime2 (primesCons prime7 (primesCons prime13 (primesCons prime1174361 primesNil)))) (by decide +kernel)
private theorem prime991 : Nat.Prime 991 :=
  lucasCertificate 10 991 6 [2, 3, 3, 5, 11]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime11 primesNil))))) (by decide +kernel)
private theorem prime45587 : Nat.Prime 45587 :=
  lucasCertificate 16 45587 2 [2, 23, 991]
    (primesCons prime2 (primesCons prime23 (primesCons prime991 primesNil))) (by decide +kernel)
private theorem prime11909 : Nat.Prime 11909 :=
  lucasCertificate 14 11909 2 [2, 2, 13, 229]
    (primesCons prime2 (primesCons prime2 (primesCons prime13 (primesCons prime229 primesNil)))) (by decide +kernel)
private theorem prime643087 : Nat.Prime 643087 :=
  lucasCertificate 20 643087 5 [2, 3, 3, 3, 11909]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime11909 primesNil))))) (by decide +kernel)
private theorem prime3858523 : Nat.Prime 3858523 :=
  lucasCertificate 22 3858523 2 [2, 3, 643087]
    (primesCons prime2 (primesCons prime3 (primesCons prime643087 primesNil))) (by decide +kernel)
private theorem prime200323 : Nat.Prime 200323 :=
  lucasCertificate 18 200323 3 [2, 3, 3, 31, 359]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime31 (primesCons prime359 primesNil))))) (by decide +kernel)
private theorem prime60096901 : Nat.Prime 60096901 :=
  lucasCertificate 26 60096901 6 [2, 2, 3, 5, 5, 200323]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime200323 primesNil)))))) (by decide +kernel)
private theorem prime535693665889434595643077 : Nat.Prime 535693665889434595643077 :=
  lucasCertificate 79 535693665889434595643077 2 [2, 2, 3, 41, 103, 45587, 3858523, 60096901]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime41 (primesCons prime103 (primesCons prime45587 (primesCons prime3858523 (primesCons prime60096901 primesNil)))))))) (by decide +kernel)
private theorem prime4121848471830971209311690486868717 : Nat.Prime 4121848471830971209311690486868717 :=
  lucasCertificate 112 4121848471830971209311690486868717 2 [2, 2, 3, 3, 213733703, 535693665889434595643077]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime213733703 (primesCons prime535693665889434595643077 primesNil)))))) (by decide +kernel)
private theorem prime1196614052437066730647722168074143523180719 : Nat.Prime 1196614052437066730647722168074143523180719 :=
  lucasCertificate 140 1196614052437066730647722168074143523180719 11 [2, 3, 17, 71, 40087, 4121848471830971209311690486868717]
    (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime71 (primesCons prime40087 (primesCons prime4121848471830971209311690486868717 primesNil)))))) (by decide +kernel)
private theorem prime72388088826078016515080565511313327815643996620024787 : Nat.Prime 72388088826078016515080565511313327815643996620024787 :=
  lucasCertificate 176 72388088826078016515080565511313327815643996620024787 2 [2, 269, 112442563, 1196614052437066730647722168074143523180719]
    (primesCons prime2 (primesCons prime269 (primesCons prime112442563 (primesCons prime1196614052437066730647722168074143523180719 primesNil)))) (by decide +kernel)
private theorem prime73541086304899787162132768758777526501091574198188541807337 : Nat.Prime 73541086304899787162132768758777526501091574198188541807337 :=
  lucasCertificate 196 73541086304899787162132768758777526501091574198188541807337 3 [2, 2, 2, 29, 29, 151, 72388088826078016515080565511313327815643996620024787]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime29 (primesCons prime29 (primesCons prime151 (primesCons prime72388088826078016515080565511313327815643996620024787 primesNil))))))) (by decide +kernel)
private theorem prime5517310752490896280102638341163705772172668116699219586403637869498373127 : Nat.Prime 5517310752490896280102638341163705772172668116699219586403637869498373127 :=
  lucasCertificate 242 5517310752490896280102638341163705772172668116699219586403637869498373127 3 [2, 3, 11, 239, 38149, 124673, 73541086304899787162132768758777526501091574198188541807337]
    (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime239 (primesCons prime38149 (primesCons prime124673 (primesCons prime73541086304899787162132768758777526501091574198188541807337 primesNil))))))) (by decide +kernel)
private theorem prime3083 : Nat.Prime 3083 :=
  lucasCertificate 12 3083 2 [2, 23, 67]
    (primesCons prime2 (primesCons prime23 (primesCons prime67 primesNil))) (by decide +kernel)
private theorem prime283637 : Nat.Prime 283637 :=
  lucasCertificate 19 283637 2 [2, 2, 23, 3083]
    (primesCons prime2 (primesCons prime2 (primesCons prime23 (primesCons prime3083 primesNil)))) (by decide +kernel)
private theorem prime527921 : Nat.Prime 527921 :=
  lucasCertificate 20 527921 3 [2, 2, 2, 2, 5, 6599]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime6599 primesNil)))))) (by decide +kernel)
private theorem prime26737 : Nat.Prime 26737 :=
  lucasCertificate 15 26737 10 [2, 2, 2, 2, 3, 557]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime557 primesNil)))))) (by decide +kernel)
private theorem prime106949 : Nat.Prime 106949 :=
  lucasCertificate 17 106949 2 [2, 2, 26737]
    (primesCons prime2 (primesCons prime2 (primesCons prime26737 primesNil))) (by decide +kernel)
private theorem prime442879 : Nat.Prime 442879 :=
  lucasCertificate 19 442879 3 [2, 3, 223, 331]
    (primesCons prime2 (primesCons prime3 (primesCons prime223 (primesCons prime331 primesNil)))) (by decide +kernel)
private theorem prime15641 : Nat.Prime 15641 :=
  lucasCertificate 14 15641 3 [2, 2, 2, 5, 17, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime17 (primesCons prime23 primesNil)))))) (by decide +kernel)
private theorem prime10303 : Nat.Prime 10303 :=
  lucasCertificate 14 10303 3 [2, 3, 17, 101]
    (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime101 primesNil)))) (by decide +kernel)
private theorem prime719 : Nat.Prime 719 :=
  lucasCertificate 10 719 11 [2, 359]
    (primesCons prime2 (primesCons prime359 primesNil)) (by decide +kernel)
private theorem prime56921 : Nat.Prime 56921 :=
  lucasCertificate 16 56921 3 [2, 2, 2, 5, 1423]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime1423 primesNil))))) (by decide +kernel)
private theorem prime113843 : Nat.Prime 113843 :=
  lucasCertificate 17 113843 2 [2, 56921]
    (primesCons prime2 (primesCons prime56921 primesNil)) (by decide +kernel)
private theorem prime139969 : Nat.Prime 139969 :=
  lucasCertificate 18 139969 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 primesNil))))))))))))) (by decide +kernel)
private theorem prime241 : Nat.Prime 241 :=
  lucasCertificate 8 241 7 [2, 2, 2, 2, 3, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 primesNil)))))) (by decide +kernel)
private theorem prime11087 : Nat.Prime 11087 :=
  lucasCertificate 14 11087 5 [2, 23, 241]
    (primesCons prime2 (primesCons prime23 (primesCons prime241 primesNil))) (by decide +kernel)
private theorem prime2394793 : Nat.Prime 2394793 :=
  lucasCertificate 22 2394793 5 [2, 2, 2, 3, 3, 3, 11087]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime11087 primesNil))))))) (by decide +kernel)
private theorem prime8017 : Nat.Prime 8017 :=
  lucasCertificate 13 8017 5 [2, 2, 2, 2, 3, 167]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime167 primesNil)))))) (by decide +kernel)
private theorem prime2391310153 : Nat.Prime 2391310153 :=
  lucasCertificate 32 2391310153 10 [2, 2, 2, 3, 3, 7, 7, 11, 43, 1433]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime7 (primesCons prime11 (primesCons prime43 (primesCons prime1433 primesNil)))))))))) (by decide +kernel)
private theorem prime230053601959213 : Nat.Prime 230053601959213 :=
  lucasCertificate 48 230053601959213 2 [2, 2, 3, 8017, 2391310153]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime8017 (primesCons prime2391310153 primesNil))))) (by decide +kernel)
private theorem prime37871747916949937479764450861942343 : Nat.Prime 37871747916949937479764450861942343 :=
  lucasCertificate 115 37871747916949937479764450861942343 3 [2, 3, 719, 113843, 139969, 2394793, 230053601959213]
    (primesCons prime2 (primesCons prime3 (primesCons prime719 (primesCons prime113843 (primesCons prime139969 (primesCons prime2394793 (primesCons prime230053601959213 primesNil))))))) (by decide +kernel)
private theorem prime39799647116410190997109339997520379912759 : Nat.Prime 39799647116410190997109339997520379912759 :=
  lucasCertificate 135 39799647116410190997109339997520379912759 3 [2, 3, 17, 10303, 37871747916949937479764450861942343]
    (primesCons prime2 (primesCons prime3 (primesCons prime17 (primesCons prime10303 (primesCons prime37871747916949937479764450861942343 primesNil))))) (by decide +kernel)
private theorem prime64740653176968266928121867437726491270408205977 : Nat.Prime 64740653176968266928121867437726491270408205977 :=
  lucasCertificate 156 64740653176968266928121867437726491270408205977 3 [2, 2, 2, 13, 15641, 39799647116410190997109339997520379912759]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime13 (primesCons prime15641 (primesCons prime39799647116410190997109339997520379912759 primesNil)))))) (by decide +kernel)
private theorem prime104260021410032560199831449623357339428247587581189379138279 : Nat.Prime 104260021410032560199831449623357339428247587581189379138279 :=
  lucasCertificate 197 104260021410032560199831449623357339428247587581189379138279 11 [2, 17, 106949, 442879, 64740653176968266928121867437726491270408205977]
    (primesCons prime2 (primesCons prime17 (primesCons prime106949 (primesCons prime442879 (primesCons prime64740653176968266928121867437726491270408205977 primesNil))))) (by decide +kernel)
private theorem prime667399305027152297154490512640542441646283086511083825060154519613024248251 : Nat.Prime 667399305027152297154490512640542441646283086511083825060154519613024248251 :=
  lucasCertificate 249 667399305027152297154490512640542441646283086511083825060154519613024248251 3 [2, 3, 3, 5, 5, 5, 19, 283637, 527921, 104260021410032560199831449623357339428247587581189379138279]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime19 (primesCons prime283637 (primesCons prime527921 (primesCons prime104260021410032560199831449623357339428247587581189379138279 primesNil)))))))))) (by decide +kernel)
private theorem prime2203 : Nat.Prime 2203 :=
  lucasCertificate 12 2203 5 [2, 3, 367]
    (primesCons prime2 (primesCons prime3 (primesCons prime367 primesNil))) (by decide +kernel)
private theorem prime4877 : Nat.Prime 4877 :=
  lucasCertificate 13 4877 2 [2, 2, 23, 53]
    (primesCons prime2 (primesCons prime2 (primesCons prime23 (primesCons prime53 primesNil)))) (by decide +kernel)
private theorem prime2543 : Nat.Prime 2543 :=
  lucasCertificate 12 2543 5 [2, 31, 41]
    (primesCons prime2 (primesCons prime31 (primesCons prime41 primesNil))) (by decide +kernel)
private theorem prime5087 : Nat.Prime 5087 :=
  lucasCertificate 13 5087 5 [2, 2543]
    (primesCons prime2 (primesCons prime2543 primesNil)) (by decide +kernel)
private theorem prime814309 : Nat.Prime 814309 :=
  lucasCertificate 20 814309 13 [2, 2, 3, 11, 31, 199]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime31 (primesCons prime199 primesNil)))))) (by decide +kernel)
private theorem prime811 : Nat.Prime 811 :=
  lucasCertificate 10 811 3 [2, 3, 3, 3, 3, 5]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 primesNil)))))) (by decide +kernel)
private theorem prime6922697 : Nat.Prime 6922697 :=
  lucasCertificate 23 6922697 3 [2, 2, 2, 11, 97, 811]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime97 (primesCons prime811 primesNil)))))) (by decide +kernel)
private theorem prime1381 : Nat.Prime 1381 :=
  lucasCertificate 11 1381 2 [2, 2, 3, 5, 23]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime23 primesNil))))) (by decide +kernel)
private theorem prime24859 : Nat.Prime 24859 :=
  lucasCertificate 15 24859 2 [2, 3, 3, 1381]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime1381 primesNil)))) (by decide +kernel)
private theorem prime919 : Nat.Prime 919 :=
  lucasCertificate 10 919 7 [2, 3, 3, 3, 17]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime17 primesNil))))) (by decide +kernel)
private theorem prime49627 : Nat.Prime 49627 :=
  lucasCertificate 16 49627 3 [2, 3, 3, 3, 919]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime919 primesNil))))) (by decide +kernel)
private theorem prime177664661 : Nat.Prime 177664661 :=
  lucasCertificate 28 177664661 3 [2, 2, 5, 179, 49627]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime179 (primesCons prime49627 primesNil))))) (by decide +kernel)
private theorem prime1223 : Nat.Prime 1223 :=
  lucasCertificate 11 1223 5 [2, 13, 47]
    (primesCons prime2 (primesCons prime13 (primesCons prime47 primesNil))) (by decide +kernel)
private theorem prime2447 : Nat.Prime 2447 :=
  lucasCertificate 12 2447 5 [2, 1223]
    (primesCons prime2 (primesCons prime1223 primesNil)) (by decide +kernel)
private theorem prime19577 : Nat.Prime 19577 :=
  lucasCertificate 15 19577 3 [2, 2, 2, 2447]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2447 primesNil)))) (by decide +kernel)
private theorem prime397 : Nat.Prime 397 :=
  lucasCertificate 9 397 5 [2, 2, 3, 3, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime11 primesNil))))) (by decide +kernel)
private theorem prime9437377 : Nat.Prime 9437377 :=
  lucasCertificate 24 9437377 5 [2, 2, 2, 2, 2, 2, 3, 13, 19, 199]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime13 (primesCons prime19 (primesCons prime199 primesNil)))))))))) (by decide +kernel)
private theorem prime264246557 : Nat.Prime 264246557 :=
  lucasCertificate 28 264246557 2 [2, 2, 7, 9437377]
    (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime9437377 primesNil)))) (by decide +kernel)
private theorem prime87722089660703543 : Nat.Prime 87722089660703543 :=
  lucasCertificate 57 87722089660703543 5 [2, 11, 191, 199, 397, 264246557]
    (primesCons prime2 (primesCons prime11 (primesCons prime191 (primesCons prime199 (primesCons prime397 (primesCons prime264246557 primesNil)))))) (by decide +kernel)
private theorem prime1397412888295007439991 : Nat.Prime 1397412888295007439991 :=
  lucasCertificate 71 1397412888295007439991 3 [2, 3, 3, 3, 5, 59, 87722089660703543]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime59 (primesCons prime87722089660703543 primesNil))))))) (by decide +kernel)
private theorem prime18767006350307833407754811603 : Nat.Prime 18767006350307833407754811603 :=
  lucasCertificate 94 18767006350307833407754811603 2 [2, 7, 7, 7, 19577, 1397412888295007439991]
    (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime7 (primesCons prime19577 (primesCons prime1397412888295007439991 primesNil)))))) (by decide +kernel)
private theorem prime35281971938578726806579045813641 : Nat.Prime 35281971938578726806579045813641 :=
  lucasCertificate 105 35281971938578726806579045813641 3 [2, 2, 2, 5, 47, 18767006350307833407754811603]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime47 (primesCons prime18767006350307833407754811603 primesNil)))))) (by decide +kernel)
private theorem prime2342052017961628586693949458098099985447143969771 : Nat.Prime 2342052017961628586693949458098099985447143969771 :=
  lucasCertificate 161 2342052017961628586693949458098099985447143969771 3 [2, 3, 3, 5, 167, 24859, 177664661, 35281971938578726806579045813641]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime167 (primesCons prime24859 (primesCons prime177664661 (primesCons prime35281971938578726806579045813641 primesNil)))))))) (by decide +kernel)
private theorem prime82585895484589336691571243582716647709524339329880140967874106828233583871951 : Nat.Prime 82585895484589336691571243582716647709524339329880140967874106828233583871951 :=
  lucasCertificate 256 82585895484589336691571243582716647709524339329880140967874106828233583871951 6 [2, 3, 5, 5, 7, 109, 2203, 4877, 5087, 814309, 6922697, 2342052017961628586693949458098099985447143969771]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime7 (primesCons prime109 (primesCons prime2203 (primesCons prime4877 (primesCons prime5087 (primesCons prime814309 (primesCons prime6922697 (primesCons prime2342052017961628586693949458098099985447143969771 primesNil)))))))))))) (by decide +kernel)
private theorem prime977 : Nat.Prime 977 :=
  lucasCertificate 10 977 3 [2, 2, 2, 2, 61]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime61 primesNil))))) (by decide +kernel)
private theorem prime1277 : Nat.Prime 1277 :=
  lucasCertificate 11 1277 2 [2, 2, 11, 29]
    (primesCons prime2 (primesCons prime2 (primesCons prime11 (primesCons prime29 primesNil)))) (by decide +kernel)
private theorem prime48527 : Nat.Prime 48527 :=
  lucasCertificate 16 48527 5 [2, 19, 1277]
    (primesCons prime2 (primesCons prime19 (primesCons prime1277 primesNil))) (by decide +kernel)
private theorem prime543161 : Nat.Prime 543161 :=
  lucasCertificate 20 543161 3 [2, 2, 2, 5, 37, 367]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime37 (primesCons prime367 primesNil)))))) (by decide +kernel)
private theorem prime20533 : Nat.Prime 20533 :=
  lucasCertificate 15 20533 2 [2, 2, 3, 29, 59]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime29 (primesCons prime59 primesNil))))) (by decide +kernel)
private theorem prime109001 : Nat.Prime 109001 :=
  lucasCertificate 17 109001 3 [2, 2, 2, 5, 5, 5, 109]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime109 primesNil))))))) (by decide +kernel)
private theorem prime526474831 : Nat.Prime 526474831 :=
  lucasCertificate 29 526474831 11 [2, 3, 5, 7, 23, 109001]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime7 (primesCons prime23 (primesCons prime109001 primesNil)))))) (by decide +kernel)
private theorem prime523 : Nat.Prime 523 :=
  lucasCertificate 10 523 2 [2, 3, 3, 29]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime29 primesNil)))) (by decide +kernel)
private theorem prime12553 : Nat.Prime 12553 :=
  lucasCertificate 14 12553 5 [2, 2, 2, 3, 523]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime523 primesNil))))) (by decide +kernel)
private theorem prime340321 : Nat.Prime 340321 :=
  lucasCertificate 19 340321 13 [2, 2, 2, 2, 2, 3, 5, 709]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime709 primesNil)))))))) (by decide +kernel)
private theorem prime3528712897739 : Nat.Prime 3528712897739 :=
  lucasCertificate 42 3528712897739 2 [2, 7, 59, 12553, 340321]
    (primesCons prime2 (primesCons prime7 (primesCons prime59 (primesCons prime12553 (primesCons prime340321 primesNil))))) (by decide +kernel)
private theorem prime11617 : Nat.Prime 11617 :=
  lucasCertificate 14 11617 10 [2, 2, 2, 2, 2, 3, 11, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime11 (primesCons prime11 primesNil)))))))) (by decide +kernel)
private theorem prime4391227 : Nat.Prime 4391227 :=
  lucasCertificate 23 4391227 11 [2, 3, 3, 3, 7, 11617]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime11617 primesNil)))))) (by decide +kernel)
private theorem prime2017 : Nat.Prime 2017 :=
  lucasCertificate 11 2017 5 [2, 2, 2, 2, 2, 3, 3, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 primesNil)))))))) (by decide +kernel)
private theorem prime194454937 : Nat.Prime 194454937 :=
  lucasCertificate 28 194454937 5 [2, 2, 2, 3, 3, 13, 103, 2017]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime13 (primesCons prime103 (primesCons prime2017 primesNil)))))))) (by decide +kernel)
private theorem prime20493498471304777 : Nat.Prime 20493498471304777 :=
  lucasCertificate 55 20493498471304777 5 [2, 2, 2, 3, 4391227, 194454937]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime4391227 (primesCons prime194454937 primesNil)))))) (by decide +kernel)
private theorem prime1599040018486521541335682084279867907107 : Nat.Prime 1599040018486521541335682084279867907107 :=
  lucasCertificate 131 1599040018486521541335682084279867907107 2 [2, 3, 7, 526474831, 3528712897739, 20493498471304777]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime526474831 (primesCons prime3528712897739 (primesCons prime20493498471304777 primesNil)))))) (by decide +kernel)
private theorem prime97082452655186802582467268294229335700993120206289 : Nat.Prime 97082452655186802582467268294229335700993120206289 :=
  lucasCertificate 167 97082452655186802582467268294229335700993120206289 7 [2, 2, 2, 2, 3, 229, 269, 20533, 1599040018486521541335682084279867907107]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime229 (primesCons prime269 (primesCons prime20533 (primesCons prime1599040018486521541335682084279867907107 primesNil))))))))) (by decide +kernel)
private theorem prime8061726868486712086448081959152804036610468701930238561 : Nat.Prime 8061726868486712086448081959152804036610468701930238561 :=
  lucasCertificate 183 8061726868486712086448081959152804036610468701930238561 13 [2, 2, 2, 2, 2, 3, 5, 173, 97082452655186802582467268294229335700993120206289]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime173 (primesCons prime97082452655186802582467268294229335700993120206289 primesNil))))))))) (by decide +kernel)
private theorem prime10437127154566452917846771424213419838674341355979795094656521389394623043542829 : Nat.Prime 10437127154566452917846771424213419838674341355979795094656521389394623043542829 :=
  lucasCertificate 263 10437127154566452917846771424213419838674341355979795094656521389394623043542829 2 [2, 2, 19, 47, 79, 163, 977, 1093, 48527, 543161, 8061726868486712086448081959152804036610468701930238561]
    (primesCons prime2 (primesCons prime2 (primesCons prime19 (primesCons prime47 (primesCons prime79 (primesCons prime163 (primesCons prime977 (primesCons prime1093 (primesCons prime48527 (primesCons prime543161 (primesCons prime8061726868486712086448081959152804036610468701930238561 primesNil))))))))))) (by decide +kernel)
private theorem prime2741 : Nat.Prime 2741 :=
  lucasCertificate 12 2741 2 [2, 2, 5, 137]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime137 primesNil)))) (by decide +kernel)
private theorem prime3212453 : Nat.Prime 3212453 :=
  lucasCertificate 22 3212453 2 [2, 2, 293, 2741]
    (primesCons prime2 (primesCons prime2 (primesCons prime293 (primesCons prime2741 primesNil)))) (by decide +kernel)
private theorem prime353 : Nat.Prime 353 :=
  lucasCertificate 9 353 3 [2, 2, 2, 2, 2, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime11 primesNil)))))) (by decide +kernel)
private theorem prime881 : Nat.Prime 881 :=
  lucasCertificate 10 881 3 [2, 2, 2, 2, 5, 11]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime11 primesNil)))))) (by decide +kernel)
private theorem prime317 : Nat.Prime 317 :=
  lucasCertificate 9 317 2 [2, 2, 79]
    (primesCons prime2 (primesCons prime2 (primesCons prime79 primesNil))) (by decide +kernel)
private theorem prime8243 : Nat.Prime 8243 :=
  lucasCertificate 14 8243 2 [2, 13, 317]
    (primesCons prime2 (primesCons prime13 (primesCons prime317 primesNil))) (by decide +kernel)
private theorem prime17891 : Nat.Prime 17891 :=
  lucasCertificate 15 17891 2 [2, 5, 1789]
    (primesCons prime2 (primesCons prime5 (primesCons prime1789 primesNil))) (by decide +kernel)
private theorem prime34905259 : Nat.Prime 34905259 :=
  lucasCertificate 26 34905259 2 [2, 3, 3, 67, 103, 281]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime67 (primesCons prime103 (primesCons prime281 primesNil)))))) (by decide +kernel)
private theorem prime1601 : Nat.Prime 1601 :=
  lucasCertificate 11 1601 3 [2, 2, 2, 2, 2, 2, 5, 5]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime5 primesNil)))))))) (by decide +kernel)
private theorem prime1831 : Nat.Prime 1831 :=
  lucasCertificate 11 1831 3 [2, 3, 5, 61]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime61 primesNil)))) (by decide +kernel)
private theorem prime10987 : Nat.Prime 10987 :=
  lucasCertificate 14 10987 2 [2, 3, 1831]
    (primesCons prime2 (primesCons prime3 (primesCons prime1831 primesNil))) (by decide +kernel)
private theorem prime2927 : Nat.Prime 2927 :=
  lucasCertificate 12 2927 5 [2, 7, 11, 19]
    (primesCons prime2 (primesCons prime7 (primesCons prime11 (primesCons prime19 primesNil)))) (by decide +kernel)
private theorem prime3529 : Nat.Prime 3529 :=
  lucasCertificate 12 3529 17 [2, 2, 2, 3, 3, 7, 7]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime7 primesNil))))))) (by decide +kernel)
private theorem prime35291 : Nat.Prime 35291 :=
  lucasCertificate 16 35291 2 [2, 5, 3529]
    (primesCons prime2 (primesCons prime5 (primesCons prime3529 primesNil))) (by decide +kernel)
private theorem prime3637 : Nat.Prime 3637 :=
  lucasCertificate 12 3637 2 [2, 2, 3, 3, 101]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime101 primesNil))))) (by decide +kernel)
private theorem prime58193 : Nat.Prime 58193 :=
  lucasCertificate 16 58193 3 [2, 2, 2, 2, 3637]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3637 primesNil))))) (by decide +kernel)
private theorem prime10313 : Nat.Prime 10313 :=
  lucasCertificate 14 10313 3 [2, 2, 2, 1289]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime1289 primesNil)))) (by decide +kernel)
private theorem prime948797 : Nat.Prime 948797 :=
  lucasCertificate 20 948797 2 [2, 2, 23, 10313]
    (primesCons prime2 (primesCons prime2 (primesCons prime23 (primesCons prime10313 primesNil)))) (by decide +kernel)
private theorem prime80637211396880587 : Nat.Prime 80637211396880587 :=
  lucasCertificate 57 80637211396880587 13 [2, 3, 3, 7, 67, 173, 58193, 948797]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime7 (primesCons prime67 (primesCons prime173 (primesCons prime58193 (primesCons prime948797 primesNil)))))))) (by decide +kernel)
private theorem prime3709311724256507003 : Nat.Prime 3709311724256507003 :=
  lucasCertificate 62 3709311724256507003 2 [2, 23, 80637211396880587]
    (primesCons prime2 (primesCons prime23 (primesCons prime80637211396880587 primesNil))) (by decide +kernel)
private theorem prime167824023856185629386267900699 : Nat.Prime 167824023856185629386267900699 :=
  lucasCertificate 98 167824023856185629386267900699 2 [2, 3, 73, 2927, 35291, 3709311724256507003]
    (primesCons prime2 (primesCons prime3 (primesCons prime73 (primesCons prime2927 (primesCons prime35291 (primesCons prime3709311724256507003 primesNil)))))) (by decide +kernel)
private theorem prime90994172994966549282470957788628922137513 : Nat.Prime 90994172994966549282470957788628922137513 :=
  lucasCertificate 137 90994172994966549282470957788628922137513 3 [2, 2, 2, 1601, 3853, 10987, 167824023856185629386267900699]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime1601 (primesCons prime3853 (primesCons prime10987 (primesCons prime167824023856185629386267900699 primesNil))))))) (by decide +kernel)
private theorem prime16506700155653260079654724368299018220512687110395018772330041 : Nat.Prime 16506700155653260079654724368299018220512687110395018772330041 :=
  lucasCertificate 204 16506700155653260079654724368299018220512687110395018772330041 3 [2, 2, 2, 5, 881, 8243, 17891, 34905259, 90994172994966549282470957788628922137513]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime881 (primesCons prime8243 (primesCons prime17891 (primesCons prime34905259 (primesCons prime90994172994966549282470957788628922137513 primesNil))))))))) (by decide +kernel)
private theorem prime839942612085408356490226666744677127199877057978095010479075519782951 : Nat.Prime 839942612085408356490226666744677127199877057978095010479075519782951 :=
  lucasCertificate 229 839942612085408356490226666744677127199877057978095010479075519782951 3 [2, 3, 5, 5, 31, 31, 353, 16506700155653260079654724368299018220512687110395018772330041]
    (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime31 (primesCons prime31 (primesCons prime353 (primesCons prime16506700155653260079654724368299018220512687110395018772330041 primesNil)))))))) (by decide +kernel)
private theorem prime1347950840498633658730394939956413002812939291538458147038961438836718692274426681 : Nat.Prime 1347950840498633658730394939956413002812939291538458147038961438836718692274426681 :=
  lucasCertificate 270 1347950840498633658730394939956413002812939291538458147038961438836718692274426681 11 [2, 2, 2, 3, 5, 23, 181, 3212453, 839942612085408356490226666744677127199877057978095010479075519782951]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime23 (primesCons prime181 (primesCons prime3212453 (primesCons prime839942612085408356490226666744677127199877057978095010479075519782951 primesNil))))))))) (by decide +kernel)
private theorem prime2129 : Nat.Prime 2129 :=
  lucasCertificate 12 2129 3 [2, 2, 2, 2, 7, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime19 primesNil)))))) (by decide +kernel)
private theorem prime4259 : Nat.Prime 4259 :=
  lucasCertificate 13 4259 2 [2, 2129]
    (primesCons prime2 (primesCons prime2129 primesNil)) (by decide +kernel)
private theorem prime761 : Nat.Prime 761 :=
  lucasCertificate 10 761 6 [2, 2, 2, 5, 19]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime19 primesNil))))) (by decide +kernel)
private theorem prime6089 : Nat.Prime 6089 :=
  lucasCertificate 13 6089 3 [2, 2, 2, 761]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime761 primesNil)))) (by decide +kernel)
private theorem prime1283 : Nat.Prime 1283 :=
  lucasCertificate 11 1283 2 [2, 641]
    (primesCons prime2 (primesCons prime641 primesNil)) (by decide +kernel)
private theorem prime3739 : Nat.Prime 3739 :=
  lucasCertificate 12 3739 7 [2, 3, 7, 89]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime89 primesNil)))) (by decide +kernel)
private theorem prime6761 : Nat.Prime 6761 :=
  lucasCertificate 13 6761 3 [2, 2, 2, 5, 13, 13]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime13 (primesCons prime13 primesNil)))))) (by decide +kernel)
private theorem prime13523 : Nat.Prime 13523 :=
  lucasCertificate 14 13523 2 [2, 6761]
    (primesCons prime2 (primesCons prime6761 primesNil)) (by decide +kernel)
private theorem prime270461 : Nat.Prime 270461 :=
  lucasCertificate 19 270461 2 [2, 2, 5, 13523]
    (primesCons prime2 (primesCons prime2 (primesCons prime5 (primesCons prime13523 primesNil)))) (by decide +kernel)
private theorem prime607 : Nat.Prime 607 :=
  lucasCertificate 10 607 3 [2, 3, 101]
    (primesCons prime2 (primesCons prime3 (primesCons prime101 primesNil))) (by decide +kernel)
private theorem prime3643 : Nat.Prime 3643 :=
  lucasCertificate 12 3643 2 [2, 3, 607]
    (primesCons prime2 (primesCons prime3 (primesCons prime607 primesNil))) (by decide +kernel)
private theorem prime123863 : Nat.Prime 123863 :=
  lucasCertificate 17 123863 5 [2, 17, 3643]
    (primesCons prime2 (primesCons prime17 (primesCons prime3643 primesNil))) (by decide +kernel)
private theorem prime25309 : Nat.Prime 25309 :=
  lucasCertificate 15 25309 13 [2, 2, 3, 3, 19, 37]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime19 (primesCons prime37 primesNil)))))) (by decide +kernel)
private theorem prime97287797 : Nat.Prime 97287797 :=
  lucasCertificate 27 97287797 2 [2, 2, 31, 31, 25309]
    (primesCons prime2 (primesCons prime2 (primesCons prime31 (primesCons prime31 (primesCons prime25309 primesNil))))) (by decide +kernel)
private theorem prime5563 : Nat.Prime 5563 :=
  lucasCertificate 13 5563 2 [2, 3, 3, 3, 103]
    (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime103 primesNil))))) (by decide +kernel)
private theorem prime55631 : Nat.Prime 55631 :=
  lucasCertificate 16 55631 7 [2, 5, 5563]
    (primesCons prime2 (primesCons prime5 (primesCons prime5563 primesNil))) (by decide +kernel)
private theorem prime111263 : Nat.Prime 111263 :=
  lucasCertificate 17 111263 5 [2, 55631]
    (primesCons prime2 (primesCons prime55631 primesNil)) (by decide +kernel)
private theorem prime15751502910001 : Nat.Prime 15751502910001 :=
  lucasCertificate 44 15751502910001 7 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 11, 11, 13, 111263]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime11 (primesCons prime11 (primesCons prime13 (primesCons prime111263 primesNil)))))))))))))) (by decide +kernel)
private theorem prime1051631995698057708743830825505911063 : Nat.Prime 1051631995698057708743830825505911063 :=
  lucasCertificate 120 1051631995698057708743830825505911063 3 [2, 3, 7, 59, 1381, 1619, 123863, 97287797, 15751502910001]
    (primesCons prime2 (primesCons prime3 (primesCons prime7 (primesCons prime59 (primesCons prime1381 (primesCons prime1619 (primesCons prime123863 (primesCons prime97287797 (primesCons prime15751502910001 primesNil))))))))) (by decide +kernel)
private theorem prime14356800782150935920140376776427204582524935489501 : Nat.Prime 14356800782150935920140376776427204582524935489501 :=
  lucasCertificate 164 14356800782150935920140376776427204582524935489501 2 [2, 2, 3, 3, 3, 5, 5, 5, 3739, 270461, 1051631995698057708743830825505911063]
    (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime3 (primesCons prime5 (primesCons prime5 (primesCons prime5 (primesCons prime3739 (primesCons prime270461 (primesCons prime1051631995698057708743830825505911063 primesNil))))))))))) (by decide +kernel)
private theorem prime1326223829051974856558887445099239450515323440778144377 : Nat.Prime 1326223829051974856558887445099239450515323440778144377 :=
  lucasCertificate 180 1326223829051974856558887445099239450515323440778144377 10 [2, 2, 2, 3, 3, 1283, 14356800782150935920140376776427204582524935489501]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime3 (primesCons prime1283 (primesCons prime14356800782150935920140376776427204582524935489501 primesNil))))))) (by decide +kernel)
private theorem prime6067155724193812494791335928342196668639481063934223770124521 : Nat.Prime 6067155724193812494791335928342196668639481063934223770124521 :=
  lucasCertificate 202 6067155724193812494791335928342196668639481063934223770124521 7 [2, 2, 2, 3, 5, 67, 569, 1326223829051974856558887445099239450515323440778144377]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime3 (primesCons prime5 (primesCons prime67 (primesCons prime569 (primesCons prime1326223829051974856558887445099239450515323440778144377 primesNil)))))))) (by decide +kernel)
private theorem prime177749015747203734854995506168907114734382404233774155037769607987479550724524736513 : Nat.Prime 177749015747203734854995506168907114734382404233774155037769607987479550724524736513 :=
  lucasCertificate 277 177749015747203734854995506168907114734382404233774155037769607987479550724524736513 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 11, 61, 4259, 6089, 6067155724193812494791335928342196668639481063934223770124521]
    (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime2 (primesCons prime7 (primesCons prime7 (primesCons prime11 (primesCons prime61 (primesCons prime4259 (primesCons prime6089 (primesCons prime6067155724193812494791335928342196668639481063934223770124521 primesNil)))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

theorem table (n : ℕ) (hn : 7 ≤ n) (hu : n ≤ 50) : Below n := by
  interval_cases n
  · exact certify 7 123407 prime123407 (by decide +kernel)
  · exact certify 8 2141413 prime2141413 (by decide +kernel)
  · exact certify 9 43889101 prime43889101 (by decide +kernel)
  · exact certify 10 1014352687 prime1014352687 (by decide +kernel)
  · exact certify 11 26411685007 prime26411685007 (by decide +kernel)
  · exact certify 12 750920292761 prime750920292761 (by decide +kernel)
  · exact certify 13 23516881585831 prime23516881585831 (by decide +kernel)
  · exact certify 14 798500596785113 prime798500596785113 (by decide +kernel)
  · exact certify 15 29472979279349321 prime29472979279349321 (by decide +kernel)
  · exact certify 16 1160209257649833901 prime1160209257649833901 (by decide +kernel)
  · exact certify 17 48910164902734793929 prime48910164902734793929 (by decide +kernel)
  · exact certify 18 2197130332573009935547 prime2197130332573009935547 (by decide +kernel)
  · exact certify 19 104748549787186100576201 prime104748549787186100576201 (by decide +kernel)
  · exact certify 20 5264373632580866961193291 prime5264373632580866961193291 (by decide +kernel)
  · exact certify 21 279170927226512725554978431 prime279170927226512725554978431 (by decide +kernel)
  · exact certify 22 15554785949481145655424292339 prime15554785949481145655424292339 (by decide +kernel)
  · exact certify 23 911442435205695017835051441547 prime911442435205695017835051441547 (by decide +kernel)
  · exact certify 24 55746849162470489226916787338643 prime55746849162470489226916787338643 (by decide +kernel)
  · exact certify 25 3562011925482651944899373012415253 prime3562011925482651944899373012415253 (by decide +kernel)
  · exact certify 26 237354203959975785561061773408515651 prime237354203959975785561061773408515651 (by decide +kernel)
  · exact certify 27 16470575756393551068707978455804018723 prime16470575756393551068707978455804018723 (by decide +kernel)
  · exact certify 28 1185590203229618435311592585977124763463 prime1185590203229618435311592585977124763463 (by decide +kernel)
  · exact certify 29 88729478772779345938779107859623439711299 prime88729478772779345938779107859623439711299 (by decide +kernel)
  · exact certify 30 6874396994247602714839124462906951803310201 prime6874396994247602714839124462906951803310201 (by decide +kernel)
  · exact certify 31 551805191814373672224025676099933343036873887 prime551805191814373672224025676099933343036873887 (by decide +kernel)
  · exact certify 32 45759521773309900472077840444101264412608160037 prime45759521773309900472077840444101264412608160037 (by decide +kernel)
  · exact certify 33 3919170709926431439825056656484386312593090074833 prime3919170709926431439825056656484386312593090074833 (by decide +kernel)
  · exact certify 34 346325311673653202494742004103283158096218195540811 prime346325311673653202494742004103283158096218195540811 (by decide +kernel)
  · exact certify 35 31553615058427282033030380863627213901971300781000523 prime31553615058427282033030380863627213901971300781000523 (by decide +kernel)
  · exact certify 36 2958745223495150930585768255327936841695097662614820921 prime2958745223495150930585768255327936841695097662614820921 (by decide +kernel)
  · exact certify 37 285646484296072729028702036790055459807484272701856866739 prime285646484296072729028702036790055459807484272701856866739 (by decide +kernel)
  · exact certify 38 28335282459497268971694263083523938321339197487403869928107 prime28335282459497268971694263083523938321339197487403869928107 (by decide +kernel)
  · exact certify 39 2890956329517277572193085333206489053812238393381596908521493 prime2890956329517277572193085333206489053812238393381596908521493 (by decide +kernel)
  · exact certify 40 302498409809516234536787106018820521427202353991584938079077307 prime302498409809516234536787106018820521427202353991584938079077307 (by decide +kernel)
  · exact certify 41 32489617276339063752479257571130340133511993477912007618977644501 prime32489617276339063752479257571130340133511993477912007618977644501 (by decide +kernel)
  · exact certify 42 3577880113951926083032472922778396258344394232128911737099493818461 prime3577880113951926083032472922778396258344394232128911737099493818461 (by decide +kernel)
  · exact certify 43 403792879182618750384223719413605160856738767789836584021592863501623 prime403792879182618750384223719413605160856738767789836584021592863501623 (by decide +kernel)
  · exact certify 44 46646674135595742607466312606330246616887441385394805609449656945988763 prime46646674135595742607466312606330246616887441385394805609449656945988763 (by decide +kernel)
  · exact certify 45 5517310752490896280102638341163705772172668116699219586403637869498373127 prime5517310752490896280102638341163705772172668116699219586403637869498373127 (by decide +kernel)
  · exact certify 46 667399305027152297154490512640542441646283086511083825060154519613024248251 prime667399305027152297154490512640542441646283086511083825060154519613024248251 (by decide +kernel)
  · exact certify 47 82585895484589336691571243582716647709524339329880140967874106828233583871951 prime82585895484589336691571243582716647709524339329880140967874106828233583871951 (by decide +kernel)
  · exact certify 48 10437127154566452917846771424213419838674341355979795094656521389394623043542829 prime10437127154566452917846771424213419838674341355979795094656521389394623043542829 (by decide +kernel)
  · exact certify 49 1347950840498633658730394939956413002812939291538458147038961438836718692274426681 prime1347950840498633658730394939956413002812939291538458147038961438836718692274426681 (by decide +kernel)
  · exact certify 50 177749015747203734854995506168907114734382404233774155037769607987479550724524736513 prime177749015747203734854995506168907114734382404233774155037769607987479550724524736513 (by decide +kernel)

#print axioms table
end DigitCertificates
