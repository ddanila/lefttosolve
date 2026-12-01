import SymbolicCore

namespace OMA.S_oeis_a383586

def affineSafeOn (width fuel : ℕ) (target : BitVec width) (bounds : ℤ × ℤ)
    (amounts : Fin 4 → AffineAmount) : Prop :=
  ∀ (n : ℕ) (state : State), n < width → target.getLsbD n = true →
    bounds.1 ≤ (n : ℤ) → (n : ℤ) ≤ bounds.2 →
    (∀ i, affineAmountAt n (amounts i) = (state i : ℤ)) → ¬ canEmptyWithin fuel state

theorem affineSafeOn_checked (width fuel : ℕ) (target : BitVec width) (bounds : ℤ × ℤ)
    (amounts : Fin 4 → AffineAmount)
    (checked : affineAvoidCheck width target fuel bounds amounts = true) :
    affineSafeOn width fuel target bounds amounts :=
  fun n state index selected lower upper rep =>
    affineAvoidCheck_sound width fuel n target bounds amounts state index selected lower upper rep checked

theorem affineSafeOn_relabel (width fuel : ℕ) (target : BitVec width)
    (bounds : ℤ × ℤ) (amounts : Fin 4 → AffineAmount)
    (perm : Equiv.Perm (Fin 4))
    (safe : affineSafeOn width fuel target bounds amounts) :
    affineSafeOn width fuel target bounds (amounts ∘ perm) := by
  intro n state index selected lower upper rep reached
  apply safe n (state ∘ perm.symm) index selected lower upper
  · intro i
    simpa [Function.comp_def] using rep (perm.symm i)
  · exact canEmptyWithin_relabel fuel state perm.symm reached

theorem affineSafeOn_restrict (width fuel : ℕ) (target : BitVec width)
    (bounds narrower : ℤ × ℤ) (amounts : Fin 4 → AffineAmount)
    (lower : bounds.1 ≤ narrower.1) (upper : narrower.2 ≤ bounds.2)
    (safe : affineSafeOn width fuel target bounds amounts) :
    affineSafeOn width fuel target narrower amounts :=
  fun n state index selected lo hi rep =>
    safe n state index selected (lower.trans lo) (hi.trans upper) rep

end OMA.S_oeis_a383586
