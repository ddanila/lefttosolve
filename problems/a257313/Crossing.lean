import OMAReductions.R_oeis_a257313_R1

/-!
A257313, conditional result. The record crossing gives an arithmetic
obstruction at every sufficiently large threshold under failure of H2.
Uses R1 by @hiromarukai-maker. The list indexing below follows the
merged proof of H1 in lefttosolve2/open-math-agents PR #174651.
-/

open OMA.S_oeis_a257313 OMA.R_oeis_a257313_R1
namespace Crossing

private noncomputable def entry : ℕ → ℕ
  | 0 => 10
  | 1 => 11
  | k + 2 => OMA.S_oeis_a257313.next (L k)

private lemma prefix_eq (k : ℕ) : L k = (List.range (k + 2)).map entry := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change L k ++ [entry (k + 2)] = (List.range ((k + 2) + 1)).map entry
    simp only [List.range_succ (n := k + 2), List.map_append, ← ih, List.map_cons, List.map_nil]

private lemma read_entry (i : ℕ) : a (i + 1) = entry i := by
  simp [a, prefix_eq, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le]

private def choices (l : List ℕ) := {m : ℕ | (∃ p : ℕ, p.Prime ∧ m = p + 8) ∧
    m ∉ l ∧ 1 < m.gcd (l.getLastD 1)}

private theorem adjacent (h1 : H1) (n : ℕ) (hn : 2 ≤ n) :
    1 < (a (n+1)).gcd (a n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  have last : (L k).getLastD 1 = entry (k+1) := by
    cases k with
    | zero => rfl
    | succ k => simp [L, entry]
  have e : a (k+2+1) = sInf (choices (L k)) := read_entry (k+2)
  have nonempty : (choices (L k)).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty] at e
    obtain ⟨p, _, eq⟩ := h1.1 (k+2+1) (by omega)
    omega
  rw [e, read_entry, ← last]
  exact (show sInf (choices (L k)) ∈ choices (L k) from Nat.sInf_mem nonempty).2.2

lemma avoid (h : ¬ H2) (B : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B → ¬ p ∣ a n := by
  unfold H2 at h
  push Not at h
  induction B with
  | zero => exact ⟨0, fun n hn p hp _ _ => by have := hp.pos; omega⟩
  | succ B ih =>
    obtain ⟨N,hn⟩ := ih
    by_cases hB : (B+1).Prime ∧ B+1 ≠ 2
    · obtain ⟨M,hm⟩ := h _ hB.1 hB.2
      refine ⟨max N M, ?_⟩
      intro n hnn p hp hp2 hle
      rcases eq_or_lt_of_le hle with rfl | lt
      · exact hm n (by omega)
      · exact hn n (by omega) p hp hp2 (by omega)
    · refine ⟨N, fun n hnn p hp hp2 hle => hn n hnn p hp hp2 ?_⟩
      by_contra ht
      exact hB (by rw [show B + 1 = p by omega]; exact ⟨hp,hp2⟩)

lemma oddTerm (h1 : H1) (n : ℕ) (hn : 2 ≤ n) : ¬ 2 ∣ a n := by
  obtain ⟨p,hp,e⟩ := h1.1 n (by omega)
  have ne : p ≠ 2 := by
    intro he
    have eq : a n = a 1 := by rw [e,he]; rfl
    have := h1.2.1 (show n ∈ Set.Ici 1 from by simp; omega) (by simp) eq
    omega
  rw [e]
  exact (hp.odd_of_ne_two ne |>.add_even (show Even 8 by decide)).not_two_dvd_nat

theorem barrier (h1 : H1)
    (h : ¬ H2) (B : ℕ) :
    ∃ X₀, ∀ X ≥ X₀, ∃ q : ℕ, q.Prime ∧ B < q ∧ q ≤ X ∧
      ∀ p : ℕ, p.Prime → q ∣ p+8 → p+8 ≤ q*X →
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ B → ¬ r ∣ p+8 := by
  classical
  obtain ⟨N, hn⟩ := avoid h B
  let M := N+3
  let C := ∑ i ∈ Finset.range M, a i
  have small : ∀ i < M, a i ≤ C := by
    intro i hi
    exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  obtain ⟨L, hl⟩ := avoid h C
  let D := ∑ i ∈ Finset.range (L+M), a i
  refine ⟨max C D, fun X hx => ?_⟩
  -- Take the first term with a prime factor exceeding X.
  let P := fun i => 1 ≤ i ∧ ∃ s : ℕ, s.Prime ∧ X < s ∧ s ∣ a i
  have existsP : ∃ i, P i := by
    obtain ⟨K,hk⟩ := avoid h X
    obtain ⟨p,hp,e⟩ := h1.1 (K+2) (by omega)
    obtain ⟨s,hs,hd⟩ := Nat.exists_prime_and_dvd (show a (K+2) ≠ 1 by omega)
    have ne : s ≠ 2 := by rintro rfl; exact oddTerm h1 _ (by omega) hd
    exact ⟨K+2, by omega, s, hs, lt_of_not_ge (fun le => hk _ (by omega) s hs ne le hd), hd⟩
  let i := Nat.find existsP
  obtain ⟨hi,s,hs,hxs,sd⟩ := show P i from Nat.find_spec existsP
  obtain ⟨u,_,eu⟩ := h1.1 i hi
  have si := Nat.le_of_dvd (show 0 < a i by omega) sd
  have mi : M ≤ i := le_of_not_gt (fun lt => by have := small i lt; omega)
  have li : L+M ≤ i := by
    by_contra! lt
    have bound : a i ≤ D := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr lt)
    omega
  obtain ⟨n,en⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
  have n2 : 2 ≤ n := by unfold M at mi; omega
  obtain ⟨q,hq,dg⟩ := Nat.exists_prime_and_dvd (show (a (n+1)).gcd (a n) ≠ 1 by
    have := adjacent h1 n n2; omega)
  have dn := dvd_trans dg (Nat.gcd_dvd_right _ _)
  have dq : q ∣ a i := by rw [en]; exact dvd_trans dg (Nat.gcd_dvd_left _ _)
  have ne : q ≠ 2 := by rintro rfl; exact oddTerm h1 n n2 dn
  have bq : B < q := lt_of_not_ge (fun le => hn n (by unfold M at mi; omega) q hq ne le dn)
  have qx : q ≤ X := by
    by_contra! hgt
    exact Nat.find_min existsP (show n < i by omega) ⟨by omega, q,hq,hgt,dn⟩
  refine ⟨q,hq,bq,qx,?_⟩
  intro p hp dp px r hr hr2 rb dr
  -- A term containing both q and the small prime r cannot occur anywhere.
  have unused : ∀ k ≥ 1, a k ≠ p+8 := by
    intro k hk ek
    by_cases lt : k < M
    · have hpos : 0 < p+8 := by omega
      have qle := Nat.le_of_dvd hpos dp
      have := small k lt
      exact hl n (by omega) q hq ne (by omega) dn
    · exact hn k (by unfold M at lt; omega) r hr hr2 rb (ek.symm ▸ dr)
  have gcd := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (a n) (show 0 < p+8 by omega))
    (Nat.dvd_gcd dp dn)
  have hmin := h1.2.2 n n2 p hp (lt_of_lt_of_le hq.one_lt gcd) unused
  have cop := (Nat.coprime_primes hq hs).mpr (by omega)
  have low := Nat.le_of_dvd (show 0 < a i by omega) (cop.mul_dvd_of_dvd_of_dvd dq sd)
  have := Nat.mul_lt_mul_of_pos_left hxs hq.pos
  rw [← en] at hmin
  omega

/-- Only cofinally many thresholds are needed, and the small prime may vary. -/
def Supply : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ X ≥ N, ∀ q : ℕ, q.Prime → B < q → q ≤ X →
    ∃ p : ℕ, p.Prime ∧ q ∣ p+8 ∧ p+8 ≤ q*X ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≤ B ∧ r ∣ p+8

theorem recurrence (h1 : H1) (hs : Supply) : H2 := by
  by_contra h
  obtain ⟨B,hB⟩ := hs
  obtain ⟨N,hN⟩ := barrier h1 h B
  obtain ⟨X,hx,hX⟩ := hB N
  obtain ⟨q,hq,bq,qx,hbad⟩ := hN X hx
  obtain ⟨p,hp,dp,px,r,hr,hr2,rb,dr⟩ := hX q hq bq qx
  exact hbad p hp dp px r hr hr2 rb dr

theorem sufficient (h1 : H1)
    (bound : ∃ Q : ℕ, ∀ q : ℕ, q.Prime → Q < q →
      ∃ p : ℕ, p.Prime ∧ 3*q ∣ p+8 ∧ p+8 ≤ q^2) :
    Set.BijOn (fun n => a n - 8) (Set.Ici 1) {p : ℕ | p.Prime} := by
  apply OMA.R_oeis_a257313_R1.main h1
  apply recurrence h1
  obtain ⟨Q,hQ⟩ := bound
  refine ⟨max Q 3, fun N => ⟨N, le_rfl, ?_⟩⟩
  intro q hq hbig hle
  obtain ⟨p,hp,d,hp2⟩ := hQ q hq (by omega)
  refine ⟨p,hp,dvd_trans (dvd_mul_left _ _) d, hp2.trans ?_,
    3,by decide,by decide,by omega,dvd_trans (dvd_mul_right _ _) d⟩
  rw [sq]
  exact Nat.mul_le_mul_left q hle

end Crossing
