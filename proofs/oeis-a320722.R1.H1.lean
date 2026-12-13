import OMAReductions.R_oeis_a320722_R1
import Mathlib

/-!
The correspondence suggested in A320722 desk note #535791 by
@perturbedmuffin works at all positive target depths. At depths at
least two, one of the two primes dividing the base must be absent.
-/

namespace PersistenceBoxes
open OMA.S_oeis_a320722

def Smooth (m : ℕ) := ∀ p : ℕ, p.Prime → p ∣ m → p < 15

lemma hit {n : ℕ} (h : 0 < pers n) : dp^[pers n] n < 15 := by
  have he : {j : ℕ | dp^[j] n < 15}.Nonempty := by
    by_contra ht
    rw [pers, Set.not_nonempty_iff_eq_empty.mp ht] at h
    simp at h
  exact Nat.sInf_mem he

lemma large {n : ℕ} (h : 0 < pers n) : 15 ≤ n := by
  by_contra! hlt
  exact h.not_ge (Nat.sInf_le (s := {j : ℕ | dp^[j] n < 15}) (m := 0) hlt)

lemma shift {n : ℕ} (hn : 15 ≤ n) (h : 0 < pers n ∨ 0 < pers (dp n)) :
    pers n = pers (dp n) + 1 := by
  have after : dp^[pers (dp n)] (dp n) < 15 := by
    rcases h with h | h
    · have he : {j : ℕ | dp^[j] (dp n) < 15}.Nonempty := by
        obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have ht := hit h
        rw [hj, Function.iterate_succ_apply] at ht
        exact ⟨j,ht⟩
      exact Nat.sInf_mem he
    · exact hit h
  have he : {j : ℕ | dp^[j] n < 15}.Nonempty :=
    ⟨pers (dp n)+1, by simp only [Set.mem_ofPred_eq]; rw [Function.iterate_succ_apply]; exact after⟩
  have ht : dp^[pers n] n < 15 := Nat.sInf_mem he
  refine le_antisymm (Nat.sInf_le (s := {j : ℕ | dp^[j] n < 15}) ?_) ?_
  · change dp^[pers (dp n)+1] n < 15
    rwa [Function.iterate_succ_apply]
  · cases hh : pers n with
    | zero => rw [hh] at ht; exact (hn.not_gt ht).elim
    | succ i =>
      rw [hh, Function.iterate_succ_apply] at ht
      exact Nat.succ_le_succ (Nat.sInf_le (s := {j : ℕ | dp^[j] (dp n) < 15}) ht)

lemma smooth_product (l : List ℕ) (h : ∀ d ∈ l, d < 15) (hn : l.prod ≠ 0) :
    Smooth l.prod := by
  intro p hp hd
  induction l with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a l ih =>
    rw [List.prod_cons] at hn hd
    rcases hp.dvd_mul.mp hd with ha | hl
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)) ha).trans_lt
        (h a (by simp))
    · exact ih (fun d hd => h d (by simp [hd])) (right_ne_zero_of_mul hn) hl

lemma realize {m : ℕ} (hm : 15 ≤ m) (hs : Smooth m) : ∃ n, dp n = m := by
  refine ⟨Nat.ofDigits 15 m.primeFactorsList, ?_⟩
  unfold dp
  rw [Nat.digits_ofDigits 15 (by decide), Nat.prod_primeFactorsList (by omega)]
  · exact fun p hp => hs p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)
  · exact fun h => (Nat.prime_of_mem_primeFactorsList (List.getLast_mem h)).ne_zero

lemma correspondence (j : ℕ) (hj : 2 ≤ j) :
    Set.BijOn dp {n : ℕ | IsReduced n ∧ pers n = j+1} {m | Smooth m ∧ pers m = j} := by
  refine ⟨?_,?_,?_⟩
  · rintro n ⟨_,hn⟩
    have pos : 0 < pers n := by omega
    have he := shift (large pos) (.inl pos)
    have hdp : pers (dp n) = j := by omega
    have hbig := large (n := dp n) (by omega)
    exact ⟨smooth_product _ (fun _ hd => Nat.digits_lt_base (by decide) hd)
      (show dp n ≠ 0 by omega),hdp⟩
  · rintro a ⟨ha,_⟩ b ⟨hb,_⟩ hab
    exact le_antisymm (ha b hab.symm) (hb a hab)
  · rintro m ⟨hs,hp⟩
    have hm := large (n := m) (by omega)
    have he : {n | dp n = m}.Nonempty := realize hm hs
    let n := sInf {n | dp n = m}
    have hd : dp n = m := Nat.sInf_mem he
    have hn : 15 ≤ n := by
      by_contra! hlt
      by_cases hz : n = 0
      · simp [dp,hz] at hd; omega
      · simp [dp,Nat.digits_of_lt 15 n hz hlt] at hd; omega
    refine ⟨n,⟨?_,?_⟩,hd⟩
    · exact fun t ht => Nat.sInf_le (s := {x | dp x = m}) (ht.trans hd)
    · rw [shift hn (.inr (by rw [hd,hp]; omega)), hd,hp]

lemma missing {m : ℕ} (hm : 2 ≤ pers m) : ¬ (3 ∣ m ∧ 5 ∣ m) := by
  intro h
  have pos := large (n := m) (by omega)
  have hz : m % 15 = 0 := by omega
  have hdp : dp m = 0 := by
    simp [dp,Nat.digits_def' (by decide : 1 < 15) (by omega : 0 < m),hz]
  have low : pers m ≤ 1 := Nat.sInf_le (s := {j : ℕ | dp^[j] m < 15})
    (m := 1) (show dp m < 15 by omega)
  omega

def code (B m : ℕ) : Bool × (Fin 5 → Fin (B+1)) :=
  (decide (3 ∣ m), fun i =>
    ⟨m.factorization (![2,7,11,13,if 3 ∣ m then 3 else 5] i) % (B+1),
     Nat.mod_lt _ (by omega)⟩)

lemma boxes (j : ℕ) (hj : 2 ≤ j) (B : ℕ) :
    let T := {m ∈ {m | Smooth m ∧ pers m = j} | ∀ p : ℕ, m.factorization p ≤ B}
    T.Finite ∧ T.ncard ≤ 2 * (B+1)^5 := by
  intro T
  have inj : Set.InjOn (code B) T := by
    rintro a ⟨⟨ha,pa⟩,ba⟩ b ⟨⟨hb,pb⟩,bb⟩ eq
    have la := large (n := a) (by omega)
    have lb := large (n := b) (by omega)
    have same : 3 ∣ a ↔ 3 ∣ b := by simpa [code] using congrArg Prod.fst eq
    have coords (i : Fin 5) :
        a.factorization (![2,7,11,13,if 3 ∣ a then 3 else 5] i) =
        b.factorization (![2,7,11,13,if 3 ∣ b then 3 else 5] i) := by
      have h := congrArg Fin.val (congrFun (congrArg Prod.snd eq) i)
      simpa only [code, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (ba _)),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (bb _))] using h
    apply Nat.factorization_inj (show a ≠ 0 by omega) (show b ≠ 0 by omega)
    ext p
    by_cases hp : p.Prime
    · by_cases lt : p < 15
      · have cases : p = 2 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 3 ∨ p = 5 := by
          interval_cases p <;> first | decide | contradiction
        rcases cases with rfl | rfl | rfl | rfl | rem
        · exact coords 0
        · exact coords 1
        · exact coords 2
        · exact coords 3
        by_cases h : 3 ∣ a
        · have h' := same.mp h
          rcases rem with rfl | rfl
          · simpa [h,h'] using coords 4
          · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ a from
                  fun d => missing (by omega : 2 ≤ pers a) ⟨h,d⟩),
                Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ b from
                  fun d => missing (by omega : 2 ≤ pers b) ⟨h',d⟩)]
        · have h' := mt same.mpr h
          rcases rem with rfl | rfl
          · rw [Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_eq_zero_of_not_dvd h']
          · simpa [h,h'] using coords 4
      · rw [Nat.factorization_eq_zero_of_not_dvd (mt (ha p hp) lt),
            Nat.factorization_eq_zero_of_not_dvd (mt (hb p hp) lt)]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have maps : Set.MapsTo (code B) T Set.univ := fun _ _ => trivial
  refine ⟨Set.Finite.of_injOn maps inj Set.finite_univ, ?_⟩
  simpa [Set.ncard_univ] using Set.ncard_le_ncard_of_injOn (code B) maps inj

end PersistenceBoxes

theorem OMA.solution : OMA.R_oeis_a320722_R1.H1 := by
  intro j hj
  exact ⟨PersistenceBoxes.correspondence j hj, PersistenceBoxes.boxes j hj⟩
