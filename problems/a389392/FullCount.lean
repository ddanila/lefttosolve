import Classification

open OMA.S_oeis_a389392

namespace A389392

/-- A full-side description contains four different shapes precisely
when the three inner legs are not all equal. -/
theorem full_card_four_iff {n h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hn : n = t + (h + k + l)) :
    (fullShapes n h k l t).card = 4 ↔ ¬ (h = k ∧ k = l) := by
  let entries : List Shape := [(n, t), (h + k, h), (k + l, k), (l + h, l)]
  have he : fullShapes n h k l t = (entries : Multiset Shape).toFinset := by
    ext p
    simp [fullShapes, entries]
  rw [he]
  change ((entries : Multiset Shape).toFinset.card = (entries : Multiset Shape).card) ↔ _
  rw [Multiset.toFinset_card_eq_card_iff_nodup]
  change entries.Nodup ↔ _
  simp [entries, List.nodup_cons]
  omega

/-- The only changes of full-side parameters that preserve the set are
cyclic rotations of its three inner legs. -/
theorem full_shape_collision {n h k l t H K L T : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hH : 0 < H) (_hK : 0 < K) (_hL : 0 < L) (hT : 0 < T)
    (hn : n = t + (h + k + l)) (hN : n = T + (H + K + L))
    (he : fullShapes n h k l t = fullShapes n H K L T) :
    t = T ∧ ((h = H ∧ k = K ∧ l = L) ∨ (h = K ∧ k = L ∧ l = H) ∨
      (h = L ∧ k = H ∧ l = K)) := by
  have hm (p : Shape) (hp : p ∈ fullShapes n h k l t) :
      p = (n, T) ∨ p = (H + K, H) ∨ p = (K + L, K) ∨ p = (L + H, L) := by
    rw [he] at hp
    simpa [fullShapes] using hp
  have ht' := hm (n, t) (by simp [fullShapes])
  have hh' := hm (h + k, h) (by simp [fullShapes])
  simp only [Prod.mk.injEq, true_and] at ht' hh'
  have htT : t = T := by omega
  exact ⟨htT, by omega⟩

theorem full_cyclic (n h k l t : ℕ) :
    fullShapes n h k l t = fullShapes n k l h t := by
  ext p
  simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton]
  tauto

end A389392
