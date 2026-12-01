import SymbolicCanonical

namespace OMA.S_oeis_a383586

structure AffineMemoNode where
  fuel : ℕ
  bounds : ℤ × ℤ
  amounts : Fin 4 → AffineAmount
  refs : Fin 4 → Fin 4 → ℕ

def affineMemoLinkCheck (child : AffineMemoNode) (fuel : ℕ) (bounds : ℤ × ℤ)
    (amounts : Fin 4 → AffineAmount) : Bool :=
  decide (child.fuel = fuel ∧ child.bounds = bounds ∧
    ∀ k : Fin 4, child.amounts k = canonicalAffine amounts k)

theorem affineMemoLinkCheck_sound (width fuel : ℕ) (target : BitVec width)
    (child : AffineMemoNode) (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount)
    (checked : affineMemoLinkCheck child fuel bounds amounts = true)
    (safe : affineSafeOn width child.fuel target child.bounds child.amounts) :
    affineSafeOn width fuel target bounds amounts := by
  obtain ⟨depth, interval, values⟩ := of_decide_eq_true checked
  have same : child.amounts = canonicalAffine amounts := funext values
  rw [depth, interval, same] at safe
  exact (affineSafeOn_canonical_iff width fuel target bounds amounts).mp safe

def affineMemoExcludedCheck (width : ℕ) (target : BitVec width) (bounds : ℤ × ℤ) : Bool :=
  decide (intervalMask width bounds.1.toNat (min bounds.2.toNat (width - 1)) &&& target = 0)

theorem affineMemoExcludedCheck_sound (width fuel : ℕ) (target : BitVec width)
    (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount)
    (checked : affineMemoExcludedCheck width target bounds = true) :
    affineSafeOn width fuel target bounds amounts := by
  intro n state index selected lower upper rep reached
  have low : bounds.1.toNat ≤ n := Int.toNat_le.mpr lower
  have top : n ≤ bounds.2.toNat := by omega
  have bit : (intervalMask width bounds.1.toNat (min bounds.2.toNat (width - 1))).getLsbD n = true :=
    (intervalMask_bit _ _ _ _).mpr (by omega)
  have miss : intervalMask width bounds.1.toNat (min bounds.2.toNat (width - 1)) &&& target = 0 :=
    of_decide_eq_true checked
  have conflict := congrArg (fun mask : BitVec width => mask.getLsbD n) miss
  simp [bit, selected] at conflict

end OMA.S_oeis_a383586
