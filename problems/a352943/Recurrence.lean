import OMAStatements.S_oeis_a352943
import Mathlib

open OMA.S_oeis_a352943
namespace A352943

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

-- The sorted list has two positive entries. A multiple of their sum
-- above the maximum of the old list is always available.
private theorem fresh (l : List ℕ) (hl : 2 ≤ l.length)
    (pos : ∀ x ∈ l, 0 < x) :
    0 < OMA.S_oeis_a352943.next l ∧ OMA.S_oeis_a352943.next l ∉ l ∧
      1 < Nat.gcd (OMA.S_oeis_a352943.next l) (top2 l) := by
  let s := l.insertionSort (· ≥ ·)
  have len : 2 ≤ s.length := by simpa [s] using hl
  have good (i : ℕ) (hi : i < s.length) : 0 < s.getD i 0 := by
    rw [List.getD_eq_getElem s 0 hi]
    apply pos
    exact (List.perm_insertionSort (· ≥ ·) l).mem_iff.mp (List.getElem_mem hi)
  have h : 1 < top2 l := by
    change 1 < s.getD 0 0 + s.getD 1 0
    have := good 0 (by omega)
    have := good 1 (by omega)
    omega
  let M := l.toFinset.sup id
  let z := top2 l * (M + 1)
  have hz : M < z := Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by omega))
  have nz : z ∉ l := by
    intro hm
    exact hz.not_ge (Finset.le_sup (f := id) (List.mem_toFinset.mpr hm))
  have gcd : Nat.gcd z (top2 l) = top2 l :=
    Nat.gcd_eq_right (dvd_mul_right _ _)
  have spec := Nat.sInf_mem (show {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (top2 l)}.Nonempty from
    ⟨z, by omega, nz, by rwa [gcd]⟩)
  exact spec

private theorem invariant_terms (k : ℕ) :
    (∀ x ∈ terms k, 0 < x) ∧ (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨hp, hn, _⟩ := fresh (terms k) (by rw [length_terms]; omega) ih.1
    rw [terms]
    exact ⟨List.forall_mem_cons.mpr ⟨hp, ih.1⟩, List.nodup_cons.mpr ⟨hn, ih.2⟩⟩

private theorem read_at (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    a n = (terms k).reverse[n-1]'(by rw [List.length_reverse, length_terms]; omega) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [a, if_neg (by omega)]
    exact List.getD_eq_getElem _ _ _
  | succ k hk ih =>
    simp only [terms, List.reverse_cons]
    rw [List.getElem_append_left (by rw [List.length_reverse, length_terms]; omega)]
    exact ih

private theorem injective : Set.InjOn a {i | 1 ≤ i} := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [read_at i (i+j) hi (by omega), read_at j (i+j) hj (by omega)] at eq
  have nd : (terms (i+j)).reverse.Nodup := by simpa using (invariant_terms (i+j)).2
  have := nd.getElem_inj_iff.mp eq
  omega

private theorem step (k : ℕ) : a (k+3) = OMA.S_oeis_a352943.next (terms k) := by
  have h : k+3-1 < (terms (k+3)).reverse.length := by
    rw [List.length_reverse, length_terms]; omega
  rw [a, if_neg (by omega), List.getD_eq_getElem _ _ h, List.getElem_reverse]
  simp [length_terms, terms]

private theorem occurs {m k : ℕ} (hm : m ∈ terms k) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  induction k with
  | zero =>
    simp [terms] at hm
    rcases hm with rfl | rfl
    · exact ⟨2, by decide, by simp [a, terms]⟩
    · exact ⟨1, by decide, by simp [a, terms]⟩
  | succ k ih =>
    rw [terms, List.mem_cons] at hm
    exact hm.elim (fun e => ⟨k+3, by omega, (step k).trans e.symm⟩) ih

def hits (p : ℕ) : Set ℕ := {k | p ∣ top2 (terms k)}

/-- Without m, stages that admit any prime divisor of m inject into [3,m). -/
theorem missing_bound {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m)
    (miss : ¬ ∃ i : ℕ, 1 ≤ i ∧ a i = m) :
    Set.InjOn (fun k => a (k+3)) (hits p) ∧
    Set.MapsTo (fun k => a (k+3)) (hits p) (Set.Ico 3 m) := by
  constructor
  · intro i _ j _ e
    have := @injective (i+3) (by change 1 ≤ i+3; omega) (j+3) (by change 1 ≤ j+3; omega) e
    omega
  intro k hk
  have hg := Nat.dvd_gcd hd (show p ∣ top2 (terms k) from hk)
  have hc : 1 < Nat.gcd m (top2 (terms k)) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hg)
  have hle : a (k+3) ≤ m := by
    rw [step]
    exact Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x (top2 (terms k))})
      (show m ∈ _ from ⟨hm, fun h => miss (occurs h), hc⟩)
  have ht := (fresh (terms k) (by rw [length_terms]; omega) (invariant_terms k).1).1
  rw [← step] at ht
  have h1 : a (k+3) ≠ 1 := by
    intro he
    have := @injective (k+3) (by change 1 ≤ k+3; omega) 1 (by decide)
      (by simpa [show a 1 = 1 by simp [a, terms]] using he)
    omega
  have h2 : a (k+3) ≠ 2 := by
    intro he
    have := @injective (k+3) (by change 1 ≤ k+3; omega) 2 (by decide)
      (by simpa [show a 2 = 2 by simp [a, terms]] using he)
    omega
  exact ⟨by change 3 ≤ a (k+3); omega, lt_of_le_of_ne hle (fun e => miss ⟨k+3, by omega, e⟩)⟩

theorem surjective_iff :
    Set.SurjOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m} ↔
      ∀ p : ℕ, p.Prime → (hits p).Infinite := by
  constructor
  · intro surj p hp fin
    have infinite : (Set.range fun i : ℕ => p ^ i).Infinite :=
      Set.infinite_range_of_injective (pow_right_strictMono₀ hp.one_lt).injective
    apply infinite
    apply ((fin.image (fun k => a (k+3))).insert 1 |>.insert 2).subset
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn, he⟩ := surj (show p^i ∈ {m : ℕ | 1 ≤ m} from Nat.one_le_pow i p hp.pos)
    change 1 ≤ n at hn
    match n with
    | 0 => omega
    | 1 => simp [← he, a, terms]
    | 2 => simp [← he, a, terms]
    | k+3 =>
      have hg := (fresh (terms k) (by rw [length_terms]; omega) (invariant_terms k).1).2.2
      rw [← step, he] at hg
      obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
      have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow (dvd_trans hd (Nat.gcd_dvd_left _ _)))
      subst q
      exact Or.inr (Or.inr ⟨k, dvd_trans hd (Nat.gcd_dvd_right _ _), he⟩)
  · intro recur m hm
    change 1 ≤ m at hm
    change ∃ i : ℕ, 1 ≤ i ∧ a i = m
    by_cases h : m = 1
    · exact ⟨1, by decide, by simp [h, a, terms]⟩
    by_contra miss
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨inj,maps⟩ := missing_bound hm hp hd miss
    exact recur p hp (((Set.finite_Ico 3 m).subset maps.image_subset).of_finite_image inj)

/-- A finite certificate of occurrence: m-2 distinct stages suffice. -/
theorem occurs_of_hits {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m)
    (s : Finset ℕ) (hs : ∀ k ∈ s, p ∣ top2 (terms k)) (hc : m - 2 ≤ s.card) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  by_contra miss
  obtain ⟨inj,maps⟩ := missing_bound (by omega) hp hd miss
  have sub : (s : Set ℕ) ⊆ hits p := hs
  have bound := Set.ncard_le_ncard_of_injOn (fun k => a (k+3))
    (fun k hk => maps (sub hk)) (inj.mono sub) (Set.finite_Ico 3 m)
  simp at bound
  omega

theorem permutation_iff :
    Set.BijOn a {i : ℕ | 1 ≤ i} {m : ℕ | 1 ≤ m} ↔
      ∀ p : ℕ, p.Prime → (hits p).Infinite := by
  refine ⟨fun h => surjective_iff.mp h.2.2, fun h => ⟨?_, injective, surjective_iff.mpr h⟩⟩
  intro n hn
  change 1 ≤ n at hn
  change 0 < a n
  rw [read_at n n hn le_rfl]
  exact (invariant_terms n).1 _ (List.mem_reverse.mp (List.getElem_mem _))

#print axioms occurs_of_hits
#print axioms permutation_iff
#print axioms surjective_iff
end A352943
