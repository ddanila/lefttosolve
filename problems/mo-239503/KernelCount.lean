import Mathlib

namespace ModularDiscrepancy

def difference {n : ℕ} (a b : ZMod n) : ZMod n × ZMod n →+ ZMod n where
  toFun p := a * p.1 - b * p.2
  map_zero' := by simp
  map_add' p q := by
    change a * (p.1 + q.1) - b * (p.2 + q.2) =
      (a * p.1 - b * p.2) + (a * q.1 - b * q.2)
    ring

theorem kernel_card_ge {n : ℕ} [NeZero n] (a b : ZMod n) :
    n ≤ Nat.card (difference a b).ker := by
  let f := difference a b
  have he := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, Nat.card_prod, Nat.card_zmod] at he
  have hle : Nat.card f.range ≤ n :=
    calc
      _ ≤ Nat.card (ZMod n) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = n := Nat.card_zmod n
  change n ≤ Nat.card f.ker
  nlinarith [NeZero.pos n, Nat.mul_le_mul_left (Nat.card f.ker) hle]

theorem kernel_card_ge_twice {m : ℕ} [NeZero m] (a b : ZMod (2 * m)) :
    4 * m ≤ Nat.card (difference (2 * a) (2 * b)).ker := by
  let : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  let f := difference (2 * a) (2 * b)
  have hdiv : 2 ∣ 2 * m := dvd_mul_right _ _
  let π := (ZMod.castHom hdiv (ZMod 2)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective hdiv
  have hπ := π.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at hπ
  have hm : Nat.card π.ker = m := by omega
  have hs : f.range ≤ π.ker := by
    rintro z ⟨p, rfl⟩
    change (ZMod.castHom hdiv (ZMod 2)) (2 * a * p.1 - 2 * b * p.2) = 0
    simp only [map_sub, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero]
  have hle : Nat.card f.range ≤ m :=
    calc
      _ ≤ Nat.card π.ker := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hs)
      _ = m := hm
  have he := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, Nat.card_prod, Nat.card_zmod] at he
  have hmpos := NeZero.pos m
  change 4 * m ≤ Nat.card f.ker
  nlinarith [Nat.mul_le_mul_left (Nat.card f.ker) hle]

theorem kernel_sum_lower (m : ℕ) [NeZero m] :
    10 * m ^ 3 ≤
      ∑ p : Fin (2 * m) × Fin (2 * m),
        Nat.card (difference (p.1.val : ZMod (2 * m)) (p.2.val : ZMod (2 * m))).ker := by
  classical
  let : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  let evenIndex (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by have := i.isLt; omega⟩
  let evenPair (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) :=
    (evenIndex p.1, evenIndex p.2)
  have heven : Function.Injective evenPair := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      have hh := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) h
      change 2 * a.1.val = 2 * b.1.val at hh
      omega
    · apply Fin.ext
      have hh := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.2.val) h
      change 2 * a.2.val = 2 * b.2.val at hh
      omega
  let E := Finset.univ.image evenPair
  let count (p : Fin (2 * m) × Fin (2 * m)) :=
    Nat.card (difference (p.1.val : ZMod (2 * m)) (p.2.val : ZMod (2 * m))).ker
  have hE : E.card = m * m := by
    simp [E, Finset.card_image_of_injective _ heven]
  have hterm (p : Fin (2 * m) × Fin (2 * m)) (_ : p ∈ Finset.univ) :
      2 * m + (if p ∈ E then 2 * m else 0) ≤ count p := by
    by_cases h : p ∈ E
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
      have hcount := kernel_card_ge_twice (m := m)
        (q.1.val : ZMod (2 * m)) (q.2.val : ZMod (2 * m))
      simp only [if_pos h, count, evenPair, evenIndex, Nat.cast_mul, Nat.cast_ofNat]
      omega
    · simpa only [if_neg h, add_zero, count] using
        kernel_card_ge (p.1.val : ZMod (2 * m)) (p.2.val : ZMod (2 * m))
  have hs := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Finset.sum_ite_mem, Finset.univ_inter, hE] at hs
  change 10 * m ^ 3 ≤ ∑ p, count p
  calc
    10 * m ^ 3 = 2 * m * (2 * m) * (2 * m) + m * m * (2 * m) := by ring
    _ ≤ _ := hs

end ModularDiscrepancy
