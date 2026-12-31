import FormalConjectures.ErdosProblems.«137»

/-!
Erdős 137. Compare Xiru An, Theorem 1 (the prime-witness form), with
the exact catalog question and with the author's explicit statement audit.
The all-length prime theorem is an external input.
-/

namespace Block137

open Finset

def Simple (a k : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ (∏ i ∈ range k, (a + i)) ∧ ¬ p ^ 2 ∣ (∏ i ∈ range k, (a + i))

def TheoremOne : Prop := ∀ a k : ℕ, 1 ≤ a → 3 ≤ k → Simple a k

def Explicit : Prop :=
  ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, ∀ p : ℕ, p.Prime →
    p ∣ (∏ x ∈ Ioc n (n + k), x) → p ^ 2 ∣ (∏ x ∈ Ioc n (n + k), x)

theorem shift (n k : ℕ) :
    (∏ x ∈ Ioc n (n + k), x) = ∏ i ∈ range k, (n + 1 + i) := by
  have he : Ioc n (n + k) = Ico (n + 1) (n + k + 1) := by
    ext x
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, prod_Ico_eq_prod_range (fun x => x), show n + k + 1 - (n + 1) = k by omega]

theorem positive (n k : ℕ) : 0 < ∏ x ∈ Ioc n (n + k), x := by
  apply Finset.prod_pos
  exact fun _ hx => lt_of_le_of_lt (Nat.zero_le n) (mem_Ioc.mp hx).1

theorem full {m : ℕ} (hm : 0 < m) :
    m.Powerful ↔ ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m := by
  constructor
  · intro h p hp hd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)
  · intro h p hp
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p pr dv

theorem exact_block (n k : ℕ) :
    Simple (n + 1) k ↔ ¬ (∏ x ∈ Ioc n (n + k), x).Powerful := by
  rw [full (positive n k)]
  unfold Simple
  rw [shift]
  push Not
  rfl

theorem explicit_iff : Explicit ↔ ¬ (type_of% @Erdos137.erdos_137) := by
  unfold Explicit
  exact not_congr (exists_congr fun k => and_congr_right fun _ =>
    exists_congr fun n => (full (positive n k)).symm)

theorem exact_iff : TheoremOne ↔ ¬ (type_of% @Erdos137.erdos_137) := by
  constructor
  · rintro h ⟨k, hk, n, hn⟩
    exact (exact_block n k).mp (h (n + 1) k (by omega) hk) hn
  · intro h a k ha hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    exact (exact_block n k).mpr fun hp => h ⟨k, hk, n, hp⟩

theorem transfer (h : TheoremOne) : ¬ (type_of% @Erdos137.erdos_137) :=
  exact_iff.mp h

theorem boundary : Simple 1 3 ∧ Simple 1 4 ∧ ¬ Simple 8 2 ∧ Simple 48 3 := by
  refine ⟨⟨2, by norm_num, ?_, ?_⟩, ⟨3, by norm_num, ?_, ?_⟩,
    ?_, ⟨3, by norm_num, ?_, ?_⟩⟩
  all_goals try norm_num [Finset.prod_range_succ]
  rw [exact_block 7 2, not_not, shift]
  norm_num [Finset.prod_range_succ, Nat.Powerful, Nat.Full, Nat.primeFactors, Nat.primeFactorsList]

/-- The arithmetic classification in Proposition 2 after its height bound. -/
def Restricted (a : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x → x < a + 3 →
    ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ x → p ^ 2 ∣ x

def Classification : Prop :=
  ∀ a : ℕ, 1 ≤ a → Restricted a → a = 1 ∨ a = 2 ∨ a = 48

theorem short_restricted (n k : ℕ) (hk : k = 3 ∨ k = 4)
    (h : (∏ x ∈ Ioc n (n + k), x).Powerful) : Restricted (n + 1) := by
  intro x hx hx' p hp hp5 hd
  let s := Ioc n (n + k)
  have hxs : x ∈ s := mem_Ioc.mpr (by omega)
  have co : ¬ p ∣ ∏ y ∈ s.erase x, y := by
    intro hy
    obtain ⟨y, hys, hy⟩ := (hp.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp hy
    obtain ⟨ne, hy0⟩ := mem_erase.mp hys
    obtain ⟨hy1, hy2⟩ := mem_Ioc.mp hy0
    rcases lt_or_gt_of_ne ne with hyx | hxy
    · have := Nat.le_of_dvd (show 0 < x - y by omega) (Nat.dvd_sub hd hy)
      omega
    · have := Nat.le_of_dvd (show 0 < y - x by omega) (Nat.dvd_sub hy hd)
      omega
  have dv := (full (positive n k)).mp h p hp
    (hd.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z) hxs))
  have eq : x * (∏ y ∈ s.erase x, y) = ∏ y ∈ s, y :=
    mul_prod_erase s (fun z : ℕ => z) hxs
  change p ^ 2 ∣ ∏ y ∈ s, y at dv
  rw [← eq] at dv
  exact ((hp.coprime_iff_not_dvd.mpr co).pow_left 2).dvd_of_dvd_mul_right dv

theorem short (hc : Classification) (n k : ℕ) (hk : k = 3 ∨ k = 4) :
    ¬ (∏ x ∈ Ioc n (n + k), x).Powerful := by
  intro h
  have e := hc (n + 1) (by omega) (short_restricted n k hk h)
  have hh : ¬ Simple (n + 1) k := fun he => (exact_block n k).mp he h
  apply hh
  rcases e with e | e | e <;> rw [e] <;> rcases hk with rfl | rfl
  · exact boundary.1
  · exact boundary.2.1
  · exact ⟨3, by norm_num, by norm_num [Finset.prod_range_succ],
      by norm_num [Finset.prod_range_succ]⟩
  · exact ⟨5, by norm_num, by norm_num [Finset.prod_range_succ],
      by norm_num [Finset.prod_range_succ]⟩
  · exact boundary.2.2.2
  · exact ⟨17, by norm_num, by norm_num [Finset.prod_range_succ],
      by norm_num [Finset.prod_range_succ]⟩

#print axioms short_restricted
#print axioms short

#print axioms shift
#print axioms positive
#print axioms full
#print axioms exact_block
#print axioms explicit_iff
#print axioms exact_iff
#print axioms transfer
#print axioms boundary

end Block137
