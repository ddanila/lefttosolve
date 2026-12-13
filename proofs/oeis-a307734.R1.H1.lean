import OMAReductions.R_oeis_a307734_R1
import Mathlib

/-!
Formalizing the exponent multiset observation of @zhoubobby (A307734 desk,
2026-12-05). Each round counts equal entries. The next width is the number
of different counts, whose sum is at least the corresponding triangular number.
-/

namespace ExponentProfiles
open OMA.S_oeis_a307734

def μ (s : Multiset ℕ) := s.toFinset.val.map fun x => s.count x

def E (m : ℕ) := m.primeFactors.val.map fun p => m.factorization p

noncomputable def code (e : ℕ) := if e = 0 then 0 else Nat.nth Nat.Prime (e-1)

lemma positive {m e : ℕ} (h : e ∈ E m) : 0 < e := by
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp hp
  exact h₁.factorization_pos_of_dvd h₃ h₂

lemma injective : Function.Injective code := by
  intro x y h
  unfold code at h
  split_ifs at h with hx hy hy
  · omega
  · exact ((Nat.prime_nth_prime _).ne_zero h.symm).elim
  · exact ((Nat.prime_nth_prime _).ne_zero h).elim
  · have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega

lemma product (m : ℕ) : frequencyStep m = ((E m).map code).prod := by
  unfold frequencyStep Finset.prod E
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  have h := positive (m := m) (Multiset.mem_map.mpr ⟨p,hp,rfl⟩ : m.factorization p ∈ E m)
  simp [code, h.ne']

lemma factors (m : ℕ) :
    ((frequencyStep m).primeFactorsList : Multiset ℕ) = (E m).map code := by
  have aux (s : Multiset ℕ) (h : ∀ p ∈ s, Nat.Prime p) :
      (s.prod.primeFactorsList : Multiset ℕ) = s := by
    induction s using Quot.inductionOn with
    | _ l =>
      change ((l : Multiset ℕ).prod.primeFactorsList : Multiset ℕ) = ↑l
      rw [Multiset.prod_coe]
      exact Multiset.coe_eq_coe.mpr (Nat.primeFactorsList_unique rfl h).symm
  rw [product]
  apply aux
  intro p hp
  obtain ⟨e,he,rfl⟩ := Multiset.mem_map.mp hp
  rw [code, if_neg (positive he).ne']
  exact Nat.prime_nth_prime _

lemma step (m : ℕ) : E (frequencyStep m) = μ (E m) := by
  have aux (n : ℕ) : E n = μ n.primeFactorsList := by
    unfold E μ
    apply Multiset.map_congr rfl
    intro x _
    rw [Multiset.coe_count, Nat.primeFactorsList_count_eq]
  rw [aux, factors]
  unfold μ
  change (((E m).map code).dedup.map _) = _
  rw [Multiset.dedup_map_of_injective injective, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro x _
  exact Multiset.count_map_eq_count' code _ injective x

lemma prime (m : ℕ) : (frequencyStep m).Prime ↔ (E m).card = 1 := by
  constructor
  · intro h
    simpa [Nat.primeFactorsList_prime h] using congrArg Multiset.card (factors m).symm
  · intro h
    obtain ⟨e,he⟩ := Multiset.card_eq_one.mp h
    have ep := positive (m := m) (e := e) (by simp [he])
    rw [product, he]
    simp [code, ep.ne']

lemma triangle (t : Finset ℕ) (h : ∀ a ∈ t, 0 < a) :
    t.card * (t.card + 1) ≤ 2 * ∑ a ∈ t, a := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : t.Nonempty
    · let b := t.max' ht
      have hb : b ∈ t := t.max'_mem ht
      have le : t.card ≤ b := by
        have sub : t ⊆ Finset.Icc 1 b := fun a ha =>
          Finset.mem_Icc.mpr ⟨h a ha,t.le_max' a ha⟩
        simpa using Finset.card_le_card sub
      have recu := ih (t.erase b) (Finset.erase_ssubset hb)
        (fun a ha => h a (Finset.mem_of_mem_erase ha))
      have hc : (t.erase b).card + 1 = t.card := Finset.card_erase_add_one hb
      rw [← Finset.sum_erase_add _ _ hb, ← hc]
      nlinarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

lemma bound (s : Multiset ℕ) :
    (μ (μ s)).card * ((μ (μ s)).card + 1) ≤ 2 * s.card := by
  have pos : ∀ a ∈ (μ s).toFinset, 0 < a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp ha)
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
  have lower : (∑ a ∈ (μ s).toFinset, a) ≤ (μ s).sum := by
    obtain ⟨u,hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le (μ s))
    rw [Finset.sum, Multiset.map_id']
    change (μ s).dedup.sum ≤ _
    exact le_trans (Nat.le_add_right _ u.sum) (by rw [← Multiset.sum_add, ← hu])
  have total : (μ s).sum = s.card := Multiset.toFinset_sum_count_eq s
  rw [show (μ (μ s)).card = (μ s).toFinset.card from Multiset.card_map _ _]
  exact (triangle _ pos).trans (Nat.mul_le_mul_left 2 (lower.trans_eq total))

lemma iterate (m j : ℕ) : μ^[j] (E m) = E (frequencyStep^[j] m) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step]

end ExponentProfiles
open ExponentProfiles OMA.S_oeis_a307734

theorem OMA.solution : OMA.R_oeis_a307734_R1.H1 := by
  classical
  intro m hm
  let w (j : ℕ) := (μ^[j] (E m)).card
  have two (j : ℕ) : w (j+2) * (w (j+2)+1) ≤ 2 * w j := by
    unfold w
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bound _
  refine ⟨two, ?_⟩
  have pos (j : ℕ) : 0 < w j := by
    induction j with
    | zero =>
      simpa [w,E] using Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm)
    | succ j ih =>
      obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp ih
      unfold w
      rw [Function.iterate_succ_apply', μ, Multiset.card_map]
      exact Finset.card_pos.mpr ⟨a,Multiset.mem_toFinset.mpr ha⟩
  have anti : Antitone w := by
    apply antitone_nat_of_succ_le
    intro i
    unfold w
    rw [Function.iterate_succ_apply', μ, Multiset.card_map]
    exact Multiset.toFinset_card_le _
  have next (j : ℕ) : (frequencyStep^[j+1] m).Prime ↔ w j = 1 := by
    unfold w
    rw [Function.iterate_succ_apply', iterate, prime]
  have reaches : ∃ i : ℕ, (frequencyStep^[i] m).Prime := by
    obtain ⟨j,hj⟩ := Nat.sInf_mem (Set.range_nonempty w)
    have le : w j ≤ w (j+2) := hj.le.trans (Nat.sInf_le (Set.mem_range_self _))
    refine ⟨j+1, (next j).mpr ?_⟩
    nlinarith [two j, pos j]
  let i := Nat.find reaches
  have hi : (frequencyStep^[i] m).Prime := Nat.find_spec reaches
  refine ⟨i+1, Or.inr ⟨hm,i,rfl,hi,fun _ h => Nat.find_min reaches h⟩, ?_⟩
  intro j
  change 1 < w j ↔ j + 2 < i + 1
  constructor
  · intro h
    have wi : w i = 1 := by
      unfold w
      rw [iterate]
      simp [E,hi.primeFactors]
    have lt : j < i := lt_of_not_ge (fun ge => by have := anti ge; omega)
    have ne : j+1 ≠ i := fun e => h.ne' ((next j).mp (e.symm ▸ hi))
    omega
  · intro h
    by_contra! hle
    have he : w j = 1 := le_antisymm hle (pos j)
    have : i ≤ j+1 := Nat.find_min' reaches ((next j).mpr he)
    omega
