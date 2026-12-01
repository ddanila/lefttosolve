import SymbolicReuseStep

namespace OMA.S_oeis_a383586

private def affineCompareSwap (a : Fin 4 → AffineAmount) (i j : Fin 4) :
    Fin 4 → AffineAmount :=
  if (a i).1 < (a j).1 ∨ ((a i).1 = (a j).1 ∧ (a i).2 ≤ (a j).2) then a
  else a ∘ Equiv.swap i j

private theorem affineCompareSwap_perm (a : Fin 4 → AffineAmount) (i j : Fin 4) :
    ∃ e : Equiv.Perm (Fin 4), affineCompareSwap a i j = a ∘ e := by
  unfold affineCompareSwap
  split
  · exact ⟨Equiv.refl _, by simp⟩
  · exact ⟨Equiv.swap i j, rfl⟩

def canonicalAffine (a : Fin 4 → AffineAmount) : Fin 4 → AffineAmount :=
  let b := affineCompareSwap a 0 1
  let c := affineCompareSwap b 2 3
  let d := affineCompareSwap c 0 2
  let e := affineCompareSwap d 1 3
  affineCompareSwap e 1 2

theorem canonicalAffine_perm (a : Fin 4 → AffineAmount) :
    ∃ e : Equiv.Perm (Fin 4), canonicalAffine a = a ∘ e := by
  unfold canonicalAffine
  dsimp only
  obtain ⟨p, hp⟩ := affineCompareSwap_perm a 0 1
  obtain ⟨q, hq⟩ := affineCompareSwap_perm (affineCompareSwap a 0 1) 2 3
  obtain ⟨r, hr⟩ := affineCompareSwap_perm (affineCompareSwap (affineCompareSwap a 0 1) 2 3) 0 2
  obtain ⟨s, hs⟩ := affineCompareSwap_perm
    (affineCompareSwap (affineCompareSwap (affineCompareSwap a 0 1) 2 3) 0 2) 1 3
  obtain ⟨t, ht⟩ := affineCompareSwap_perm
    (affineCompareSwap (affineCompareSwap (affineCompareSwap (affineCompareSwap a 0 1) 2 3) 0 2) 1 3) 1 2
  exact ⟨t.trans (s.trans (r.trans (q.trans p))), by rw [ht, hs, hr, hq, hp]; rfl⟩

theorem affineSafeOn_canonical_iff (width fuel : ℕ) (target : BitVec width) (bounds : ℤ × ℤ)
    (amounts : Fin 4 → AffineAmount) :
    affineSafeOn width fuel target bounds (canonicalAffine amounts) ↔
      affineSafeOn width fuel target bounds amounts := by
  obtain ⟨perm, eq⟩ := canonicalAffine_perm amounts
  rw [eq]
  constructor
  · intro safe
    simpa [Function.comp_def] using
      affineSafeOn_relabel width fuel target bounds (amounts ∘ perm) perm.symm safe
  · exact affineSafeOn_relabel width fuel target bounds amounts perm

end OMA.S_oeis_a383586
