import PrimeResearch.Barrier
import PrimeResearch.Epoch

namespace PrimeEpoch
open PrimeBarrier Finset

def Large (a : ℕ → ℕ) (n i : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ primeAt n ≤ p ∧ p ∣ a i

noncomputable def debut (a : ℕ → ℕ) (n : ℕ) := sInf {i | Large a n i}

theorem derive {a : ℕ → ℕ} (a0 : a 0 = 1) (a1 : a 1 = 2) (a2 : a 2 = 3)
    (g : Greedy a) : ∃ r, Data a r (debut a) ∧ Force a r (debut a) := by
  obtain ⟨r,follow,rule⟩ := extract g
  have init (i : ℕ) (hi : i < 3) : a i = i+1 := by interval_cases i <;> assumption
  have inj : Function.Injective a := by
    have ne (i j : ℕ) (lt : i < j) : a i ≠ a j := by
      by_cases hj : j < 3
      · rw [init j hj, init i (by omega)]
        omega
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
      exact (g n).1.2.1 i lt
    intro i j eq
    exact le_antisymm (le_of_not_gt fun h => ne j i h eq.symm) (le_of_not_gt fun h => ne i j h eq)
  have pos (i : ℕ) : 0 < a i := by
    by_cases hi : i < 3
    · rw [init i hi]; omega
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
    exact (g n).1.1
  have prior (i : ℕ) (hi : 3 ≤ i) : ∃ j < i, r i ∣ a j := by
    rcases (rule i hi).2 with d | d | d
    · exact ⟨_, by show i-3 < i; omega, d⟩
    · exact ⟨_, by show i-2 < i; omega, d⟩
    · exact ⟨_, by show i-1 < i; omega, d⟩
  have small (n i : ℕ) (hi : 3 ≤ i) (no : ∀ j < i, ¬ Large a n j) :
      r i < primeAt n ∧ a i ≤ r i * primeAt n := by
    obtain ⟨j,hj,dj⟩ := prior i hi
    obtain ⟨pr,_,least⟩ := (rule i hi).1
    have pq : (primeAt n).Prime := Nat.prime_nth_prime n
    refine ⟨lt_of_not_ge fun ge => no j hj ⟨_,pr,ge,dj⟩,
      least _ (Nat.mul_pos pr.pos pq.pos) (dvd_mul_right _ _) ?_⟩
    intro k hk eq
    exact no k hk ⟨_,pq,le_rfl,eq.symm ▸ dvd_mul_left _ _⟩
  have hit (n : ℕ) : Large a n (debut a n) := by
    apply Nat.sInf_mem (s := {i | Large a n i})
    by_contra empty
    have no (j : ℕ) : ¬ Large a n j := fun hj => empty ⟨j,hj⟩
    apply (Set.infinite_range_of_injective inj)
    apply (Set.finite_Iic (primeAt n * primeAt n + 3)).subset
    rintro _ ⟨i,rfl⟩
    change a i ≤ _
    by_cases hi : i < 3
    · rw [init i hi]; omega
    obtain ⟨lt,le⟩ := small n i (by omega) (fun j _ => no j)
    exact le.trans ((Nat.mul_le_mul_right _ lt.le).trans (Nat.le_add_right _ _))
  have early (n i : ℕ) (hi : i < debut a n) : ¬ Large a n i :=
    fun h => hi.not_ge (Nat.sInf_le (s := {j | Large a n j}) h)
  have mono : StrictMono primeAt := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have order : Monotone (debut a) := by
    intro m n le
    obtain ⟨p,hp,ge,d⟩ := hit n
    exact Nat.sInf_le (s := {i | Large a m i}) ⟨p,hp,(mono.monotone le).trans ge,d⟩
  have start (n : ℕ) (hn : 2 ≤ n) : 3 ≤ debut a n := by
    by_contra! h
    obtain ⟨p,_,ge,d⟩ := hit n
    have le := Nat.le_of_dvd (pos _) d
    rw [init _ h] at le
    have low : n + 2 ≤ primeAt n := Nat.add_two_le_nth_prime n
    omega
  have first (n : ℕ) (hn : 2 ≤ n) : primeAt n ∣ a (debut a n) := by
    obtain ⟨p,hp,ge,d⟩ := hit n
    obtain ⟨lt,le⟩ := small n _ (start n hn) (early n)
    obtain ⟨pr,dr,_⟩ := (rule _ (start n hn)).1
    have dvd := ((Nat.coprime_primes pr hp).mpr (lt.trans_le ge).ne).mul_dvd_of_dvd_of_dvd dr d
    have eq := le_antisymm (Nat.le_of_mul_le_mul_left
      ((Nat.le_of_dvd (pos _) dvd).trans le) pr.pos) ge
    exact eq ▸ d
  have horizon (n i : ℕ) (hi : i < debut a (n+1)) (p : ℕ) (hp : p.Prime)
      (d : p ∣ a i) : p ≤ primeAt n := by
    by_contra! lt
    have eq : primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    have le : n+1 ≤ Nat.count Nat.Prime p := mono.lt_iff_lt.mp (lt.trans_eq eq.symm)
    exact early _ _ hi ⟨p,hp,(mono.monotone le).trans_eq eq,d⟩
  refine ⟨r,⟨inj,order,start,first,fun n _ i hi d =>
    early n i hi ⟨_,Nat.prime_nth_prime n,le_rfl,d⟩,
    fun n _ => horizon n,fun i _ => pos i,fun i hi => (rule i hi).1,prior⟩,?_⟩
  intro n _ i hi up old new
  have diff : InPrimeDifference (a (i-3)) (a (i-1)) (primeAt n) :=
    ⟨Nat.prime_nth_prime n,Or.inl ⟨old,new⟩⟩
  rcases follow i (by omega) with greatest | empty
  · obtain ⟨pr,dr,_⟩ := (rule i (by omega)).1
    exact le_antisymm (horizon n i up _ pr dr) (greatest.2 diff)
  · exact (empty.1 _ diff).elim

theorem longPrefixes {a : ℕ → ℕ} (a0 : a 0 = 1) (a1 : a 1 = 2) (a2 : a 2 = 3)
    (g : Greedy a) (K N : ℕ) :
    ∃ n ≥ N, 2 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∃ i ∈ Ico (debut a n) (debut a (n+1)), a i = primeAt n * k := by
  obtain ⟨_,h,f⟩ := derive a0 a1 a2 g
  exact completePrefix h f K N

end PrimeEpoch
#print axioms PrimeEpoch.longPrefixes
