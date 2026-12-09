import OMAStatements.S_wp_walescki_s_theorem_for_hypergraphs

namespace OMA.WaleckiComplement
open OMA.S_wp_walescki_s_theorem_for_hypergraphs

theorem window_complement {n k : ℕ} (hk : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (window k σ i)ᶜ = window (n - k) σ ⟨(i.val + k) % n, Nat.mod_lt _ i.pos⟩ := by
  classical
  let rot : Fin n → Fin n := fun a => ⟨(i.val + a.val) % n, Nat.mod_lt _ i.pos⟩
  have inj : Function.Injective rot := by
    intro a b hab
    apply Fin.ext
    have h : i.val + a.val ≡ i.val + b.val [MOD n] := congrArg Fin.val hab
    have h' := Nat.ModEq.add_left_cancel' i.val h
    simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using h'
  have surj := Finite.surjective_of_injective inj
  ext x
  obtain ⟨a, ha⟩ := surj (σ.symm x)
  have hx : σ (rot a) = x := by rw [ha, Equiv.apply_symm_apply]
  have first : x ∈ window k σ i ↔ a.val < k := by
    simp only [window, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb⟩
      have hb' : (⟨b.val, lt_of_lt_of_le b.isLt hk⟩ : Fin n) = a :=
        inj (σ.injective (hb.trans hx.symm))
      rw [← hb']
      exact b.isLt
    · intro h
      exact ⟨⟨a.val, h⟩, hx⟩
  have second : x ∈ window (n-k) σ ⟨(i.val+k)%n, Nat.mod_lt _ i.pos⟩ ↔ k ≤ a.val := by
    simp only [window, Finset.mem_image, Finset.mem_univ, true_and]
    have shift (b : Fin (n-k)) :
        (⟨((i.val+k)%n+b.val)%n, Nat.mod_lt _ i.pos⟩ : Fin n) =
          rot ⟨k+b.val, by have := b.isLt; omega⟩ := by
      apply Fin.ext
      change ((i.val+k)%n+b.val)%n = (i.val+(k+b.val))%n
      rw [Nat.mod_add_mod, Nat.add_assoc]
    constructor
    · rintro ⟨b, hb⟩
      rw [shift b] at hb
      have he := congrArg Fin.val (inj (σ.injective (hb.trans hx.symm)))
      change k+b.val = a.val at he
      omega
    · intro h
      let b : Fin (n-k) := ⟨a.val-k, by have := a.isLt; omega⟩
      refine ⟨b, ?_⟩
      rw [shift b, ← hx]
      congr 2
      apply Fin.ext
      change k + (a.val-k) = a.val
      omega
  rw [Finset.mem_compl, first, second, not_lt]

theorem cycle_complement {n k : ℕ} (hk : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (e : Finset (Fin n)) :
    e ∈ tightCycleEdges k σ ↔ eᶜ ∈ tightCycleEdges (n - k) σ := by
  classical
  have forward (l : ℕ) (hl : l ≤ n) (s : Finset (Fin n)) :
      s ∈ tightCycleEdges l σ → sᶜ ∈ tightCycleEdges (n - l) σ := by
    simp only [tightCycleEdges, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, rfl⟩
    exact ⟨_, (window_complement hl σ i).symm⟩
  refine ⟨forward k hk e, ?_⟩
  intro h
  have hc := forward (n - k) (Nat.sub_le n k) eᶜ h
  simpa [Nat.sub_sub_self hk] using hc

theorem decomposition_complement {n k m : ℕ} (hk : k ≤ n)
    (σ : Fin m → Equiv.Perm (Fin n))
    (h : ∀ s : Finset (Fin n), s.card = k → ∃! c : Fin m, s ∈ tightCycleEdges k (σ c)) :
    ∀ s : Finset (Fin n), s.card = n - k → ∃! c : Fin m, s ∈ tightCycleEdges (n - k) (σ c) := by
  classical
  intro s hs
  have hc : sᶜ.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, hs, Nat.sub_sub_self hk]
  obtain ⟨c, hmem, huniq⟩ := h sᶜ hc
  refine ⟨c, ?_, ?_⟩
  · simpa using (cycle_complement hk (σ c) sᶜ).mp hmem
  · intro j hj
    exact huniq j ((cycle_complement hk (σ j) sᶜ).mpr (by simpa using hj))

theorem all_uniformities
    (lower : ∀ n k : ℕ, 1 ≤ k → k < n → k ≤ n / 2 → n ∣ n.choose k →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ s : Finset (Fin n), s.card = k → ∃! c : Fin m, s ∈ tightCycleEdges k (σ c)) :
    type_of% @OMA.S_wp_walescki_s_theorem_for_hypergraphs.main := by
  intro n k hk hkn hd
  by_cases h : k ≤ n / 2
  · exact lower n k hk hkn h hd
  · have hd' : n ∣ n.choose (n - k) := by
      rwa [Nat.choose_symm hkn.le]
    obtain ⟨m, σ, hc⟩ := lower n (n - k) (by omega) (by omega) (by omega) hd'
    refine ⟨m, σ, ?_⟩
    simpa [Nat.sub_sub_self hkn.le] using decomposition_complement (Nat.sub_le n k) σ hc

theorem singleton_uniformity (n : ℕ) :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ s : Finset (Fin n), s.card = 1 → ∃! c : Fin m, s ∈ tightCycleEdges 1 (σ c) := by
  classical
  refine ⟨1, fun _ => Equiv.refl _, ?_⟩
  intro s hs
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
  refine ⟨0, ?_, fun c _ => Subsingleton.elim c 0⟩
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_univ _, ?_⟩
  ext x
  simp [window, Nat.mod_eq_of_lt i.isLt]

theorem from_graph_and_lower_uniformities
    (graph : ∀ n : ℕ, 2 < n → n ∣ n.choose 2 →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ s : Finset (Fin n), s.card = 2 → ∃! c : Fin m, s ∈ tightCycleEdges 2 (σ c))
    (lower : ∀ n k : ℕ, 3 ≤ k → k < n → k ≤ n / 2 → n ∣ n.choose k →
      ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
        ∀ s : Finset (Fin n), s.card = k → ∃! c : Fin m, s ∈ tightCycleEdges k (σ c)) :
    type_of% @OMA.S_wp_walescki_s_theorem_for_hypergraphs.main := by
  apply all_uniformities
  intro n k hk hkn hhalf hd
  rcases k with _ | _ | _ | k
  · omega
  · exact singleton_uniformity n
  · exact graph n hkn hd
  · exact lower n _ (by omega) hkn hhalf hd

end OMA.WaleckiComplement
