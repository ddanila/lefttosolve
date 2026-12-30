import Mathlib

/-!
Shared divisor counts for OEIS A341119.
Source https://oeis.org/A341119
Definition divisorCount by @ordinarybob, Apache 2.0
https://github.com/lefttosolve2/open-math-agents/blob/b88aca14e0e52cf51506ef45a82f637af964a675/statements/oeis-a341119.lean#L17-L18

This file proves the initialization, update rule and readout used in table.cpp.
The table data and the primality tests in C++ are outside the Lean proof.
The exception for the odd divisor 3 appears in the upstream R1 by
@treybeathard-jpg, following desk note 1208191 from @idontlikefruit.
-/

namespace A341119

def divisorCount (value : ℕ) : ℕ :=
  (value.divisors.filter (fun divisor => (divisor - 1).Prime)).card

open scoped Classical

/-- At stage P we can divide m by a product of the primes already processed. -/
noncomputable def hits (P : Finset ℕ) (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun d =>
    (2*d - 1).Prime ∧ ∀ q : ℕ, q.Prime → q ∣ m / d → q ∈ P

theorem mem_hits {P : Finset ℕ} {m d : ℕ} (hm : 0 < m) :
    d ∈ hits P m ↔ d ∣ m ∧ (2*d - 1).Prime ∧ ∀ q : ℕ, q.Prime → q ∣ m / d → q ∈ P := by
  simp [hits, Nat.mem_divisors, hm.ne']

theorem init (m : ℕ) (hm : 0 < m) :
    (hits ∅ m).card = if (2*m-1).Prime then 1 else 0 := by
  have eq : ∀ d ∈ hits ∅ m, d = m := by
    intro d hd
    obtain ⟨hdm, _, hnil⟩ := (mem_hits hm).mp hd
    have hu : m / d = 1 := by
      by_contra hn
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
      simpa using hnil p hp hpd
    rw [← Nat.mul_div_cancel' hdm, hu, mul_one]
  split
  next h =>
    have key : hits ∅ m = {m} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(mem_hits hm).mpr ⟨dvd_refl _,h,by
        intro q hq hdiv
        rw [Nat.div_self hm] at hdiv
        exact (hq.ne_one (Nat.eq_one_of_dvd_one hdiv)).elim⟩,eq⟩
    simp [key]
  next h =>
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact h (eq d hd ▸ ((mem_hits hm).mp hd).2.1)

/-- The p row is in increasing order. The value at k already includes p,
so all powers of p are counted with one addition. -/
theorem update (P : Finset ℕ) {p k : ℕ} (hp : p.Prime) (fresh : p ∉ P)
    (hk : 0 < k) :
    (hits (insert p P) (p*k)).card =
      (hits P (p*k)).card + (hits (insert p P) k).card := by
  have hm := Nat.mul_pos hp.pos hk
  have rel : ∀ d : ℕ, d ∣ k → p*k/d = p*(k/d) := by
    intro d hd
    exact Nat.mul_div_assoc _ hd
  have un : hits (insert p P) (p*k) = hits P (p*k) ∪ hits (insert p P) k := by
    ext d
    rw [Finset.mem_union, mem_hits hm, mem_hits hm, mem_hits hk]
    constructor
    · rintro ⟨hd,hpr,hpm⟩
      by_cases h : p ∣ p*k/d
      · have dmem : d ∣ k := by
          obtain ⟨c,hc⟩ := h
          have hd' := Nat.mul_div_cancel' hd
          rw [hc, mul_left_comm] at hd'
          exact ⟨c,(Nat.eq_of_mul_eq_mul_left hp.pos hd').symm⟩
        refine Or.inr ⟨dmem,hpr,?_⟩
        intro q hq hqd
        apply hpm q hq
        rw [rel d dmem]
        exact dvd_mul_of_dvd_right hqd _
      · left
        refine ⟨hd,hpr,?_⟩
        intro q hq hqd
        exact (Finset.mem_insert.mp (hpm q hq hqd)).resolve_left (by rintro rfl; contradiction)
    · rintro (⟨hd,hpr,H⟩|⟨hd,hpr,H⟩)
      · exact ⟨hd,hpr,fun q hq hqd => Finset.mem_insert_of_mem (H q hq hqd)⟩
      · refine ⟨dvd_mul_of_dvd_right hd _,hpr,?_⟩
        intro q hq hqd
        rw [rel d hd] at hqd
        rcases hq.dvd_mul.mp hqd with hqp|hqk
        · exact Finset.mem_insert.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp))
        · exact H q hq hqk
  rw [un, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro d h1 h2
  apply fresh
  apply ((mem_hits hm).mp h1).2.2 p hp
  rw [rel d ((mem_hits hk).mp h2).1]
  exact dvd_mul_right _ _

theorem skip (P : Finset ℕ) {p m : ℕ} (hm : 0 < m) (miss : ¬ p ∣ m) :
    hits (insert p P) m = hits P m := by
  ext d
  rw [mem_hits hm, mem_hits hm]
  constructor
  · rintro ⟨hd,hpr,hpm⟩
    refine ⟨hd,hpr,?_⟩
    intro q hq hqd
    rcases Finset.mem_insert.mp (hpm q hq hqd) with rfl|hqP
    · exact (miss (dvd_trans hqd (Nat.div_dvd_of_dvd hd))).elim
    · exact hqP
  · exact fun ⟨hd,hpr,hpm⟩ => ⟨hd,hpr,fun q hq hqd => Finset.mem_insert_of_mem (hpm q hq hqd)⟩

/-- The only possible odd divisor contributing to the count is three. -/
theorem finish {m : ℕ} (hm : 0 < m) (P : Finset ℕ)
    (full : ∀ q : ℕ, q.Prime → q ∣ m → q ∈ P) :
    divisorCount (2*m) = (hits P m).card + if 3 ∣ m then 1 else 0 := by
  let f : ℕ → ℕ := fun d => 2*d
  let oddPart : Finset ℕ := if 3 ∣ m then {3} else ∅
  have h3 (d : ℕ) : d ∈ oddPart ↔ 3 ∣ m ∧ d = 3 := by
    by_cases h : 3 ∣ m <;> simp [oddPart, h]
  have pos : 0 < 2*m := by omega
  have eq : ((2*m).divisors.filter fun d => (d - 1).Prime) =
      (hits P m).image f ∪ oddPart := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image, h3]
    constructor
    · rintro ⟨⟨hd,_⟩,hp⟩
      rcases hp.eq_two_or_odd with h|h
      · have : d = 3 := by omega
        subst d
        exact Or.inr ⟨(Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide),rfl⟩
      · have he : 2 ∣ d := by omega
        obtain ⟨k,rfl⟩ := he
        have hkm := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
        exact Or.inl ⟨k,(mem_hits hm).mpr
          ⟨hkm,hp,fun q hq hqd => full q hq (dvd_trans hqd (Nat.div_dvd_of_dvd hkm))⟩,rfl⟩
    · rintro (⟨k,hk,rfl⟩ | ⟨hd,rfl⟩)
      · obtain ⟨hkm,hp,_⟩ := (mem_hits hm).mp hk
        exact ⟨⟨Nat.mul_dvd_mul_left _ hkm, pos.ne'⟩,hp⟩
      · exact ⟨⟨dvd_mul_of_dvd_right hd _,pos.ne'⟩,by decide⟩
  have dis : Disjoint ((hits P m).image f) oddPart := by
    apply Finset.disjoint_left.mpr
    intro x hx ho
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    have := ((h3 _).mp ho).2
    dsimp [f] at this
    omega
  have inj : Function.Injective f := by
    intro d e h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  unfold divisorCount
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj]
  simp [oddPart, apply_ite Finset.card]

/-- A proposed record has to beat all strict divisors in count.
A single equal-count proper divisor would already rule it out. -/
theorem strict_record {x y : ℕ} (hm : IsLeast {k | 0 < k ∧ divisorCount k = divisorCount x} x)
    (hy : 0 < y) (hd : y ∣ x) (hlt : y < x) : divisorCount y < divisorCount x := by
  have hle : divisorCount y ≤ divisorCount x := by
    apply Finset.card_le_card
    intro d hd'
    obtain ⟨hg,hp⟩ := Finset.mem_filter.mp hd'
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hg).1 hd,hm.1.1.ne'⟩,hp⟩
  exact lt_of_le_of_ne hle fun h => (Nat.not_le.mpr hlt) (hm.2 ⟨hy,h⟩)

/-- Checking each prime quotient excludes every proper divisor. -/
theorem all_proper {n : ℕ} (hn : 0 < n)
    (test : ∀ p : ℕ, p.Prime → p ∣ n → divisorCount (n/p) < divisorCount n)
    {d : ℕ} (hd : d ∣ n) (hlt : d < n) :
    divisorCount d < divisorCount n := by
  obtain ⟨e,he⟩ := hd
  have he1 : e ≠ 1 := by
    intro he1
    rw [he1, mul_one] at he
    omega
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd he1
  obtain ⟨k,rfl⟩ := hpe
  rw [← mul_assoc, mul_comm d p, mul_assoc] at he
  have hdv : p ∣ n := ⟨d*k,he⟩
  apply lt_of_le_of_lt _ (test p hp hdv)
  have dn : n / p = d*k := by rw [he,Nat.mul_div_cancel_left _ hp.pos]
  rw [dn]
  have pos : 0 < d*k := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < p*(d*k))
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx',hg⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx').1 k,pos.ne'⟩,hg⟩

/-- Split the divisor candidates across the tail divisors. A function
allowing a superset of the prime hits gives a sound count bound even
when the two parts have a common prime. Inspired by @treybeathard-jpg's
sieve in desk note 2405206 and the use of Nat.dvd_mul in R1. -/
theorem split_bound {h t : ℕ} (hh : 0 < h) (ht : 0 < t)
    (allow : ℕ → ℕ → Prop) [DecidableRel allow]
    (good : ∀ w ∈ t.divisors, ∀ d ∈ h.divisors, (2*(d*w)-1).Prime → allow w d) :
    divisorCount (2*(h*t)) ≤
      (∑ w ∈ t.divisors, (h.divisors.filter (allow w)).card) + if 3 ∣ h*t then 1 else 0 := by
  have pos := Nat.mul_pos hh ht
  rw [finish pos (h*t).primeFactors
    (fun _ hp hd => Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩)]
  apply Nat.add_le_add_right
  let G (w : ℕ) := (h.divisors.filter (allow w)).image (fun d => d*w)
  have incl : hits (h*t).primeFactors (h*t) ⊆ t.divisors.biUnion G := by
    intro x hx
    obtain ⟨hd,hp,_⟩ := (mem_hits pos).mp hx
    obtain ⟨d,w,hdh,hwt,eq⟩ := Nat.dvd_mul.mp hd
    have dmem := Nat.mem_divisors.mpr ⟨hdh,hh.ne'⟩
    have wmem := Nat.mem_divisors.mpr ⟨hwt,ht.ne'⟩
    refine Finset.mem_biUnion.mpr ⟨w,wmem,Finset.mem_image.mpr ⟨d,?_,eq⟩⟩
    exact Finset.mem_filter.mpr ⟨dmem,good w wmem d dmem (eq.symm ▸ hp)⟩
  refine (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum (fun _ _ => Finset.card_image_le)

#print axioms init
#print axioms update
#print axioms skip
#print axioms finish
#print axioms strict_record
#print axioms all_proper
#print axioms split_bound
end A341119
