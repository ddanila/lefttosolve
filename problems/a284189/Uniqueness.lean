import OMAStatements.S_oeis_a284189

namespace A284189Audit

open OMA.S_oeis_a284189

private theorem next_spec (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ)
    (positive : ∀ e ∈ l, 0 < e.2.2) :
    0 < next l p ∧ (∀ e ∈ l, e.2.2 ≠ next l p) ∧
      ∀ e ∈ l, onLine (e.1, e.2.1) p → Nat.Coprime (next l p) e.2.2 := by
  let values := l.map fun e => e.2.2
  have prodpos : 0 < values.prod := by
    have posvalues : ∀ x ∈ values, 0 < x := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact positive e he
    generalize values = xs at posvalues ⊢
    induction xs with
    | nil => simp
    | cons x tail ih =>
      exact Nat.mul_pos (posvalues x (by simp)) (ih fun y hy => posvalues y (by simp [hy]))
  let admissible : Set ℕ := {m | 0 < m ∧ (∀ e ∈ l, e.2.2 ≠ m) ∧
    ∀ e ∈ l, onLine (e.1, e.2.1) p → Nat.Coprime m e.2.2}
  have exists_candidate : admissible.Nonempty := by
    refine ⟨values.prod+1, ?_⟩
    change 0 < values.prod+1 ∧ _ ∧ _
    refine ⟨by omega, ?_, ?_⟩
    · intro e he
      have hd : e.2.2 ∣ values.prod := List.dvd_prod (List.mem_map_of_mem he)
      have hle := Nat.le_of_dvd prodpos hd
      omega
    · intro e he _
      have hd : e.2.2 ∣ values.prod := List.dvd_prod (List.mem_map_of_mem he)
      obtain ⟨m, hm⟩ := hd
      rw [hm, Nat.add_comm, Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left _
  exact Nat.sInf_mem exists_candidate

private theorem st_positive (t : ℕ) : ∀ e ∈ st t, 0 < e.2.2 := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (next_spec (st t) (pos t) ih).1
    · exact ih e he

private theorem earlier_mem {s t : ℕ} (hs : s < t) :
    ((pos s).1, (pos s).2, val s) ∈ st t := by
  induction t with
  | zero => omega
  | succ t ih =>
    apply List.mem_cons.mpr
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (ih h)

theorem val_injective : Function.Injective val := by
  intro s t same
  wlog h : s ≤ t generalizing s t
  · exact (this same.symm (by omega)).symm
  rcases eq_or_lt_of_le h with eq | lt
  · exact eq
  · exact False.elim ((next_spec (st t) (pos t) (st_positive t)).2.1 _ (earlier_mem lt) same)

theorem prime_unique_on_line {s t p : ℕ} (hp : p.Prime) (hs : p ∣ val s) (ht : p ∣ val t)
    (line : onLine (pos s) (pos t)) : s = t := by
  wlog h : s ≤ t generalizing s t
  · have reverse : onLine (pos t) (pos s) := by
      unfold onLine at *
      aesop
    exact (this ht hs reverse (by omega)).symm
  rcases eq_or_lt_of_le h with eq | lt
  · exact eq
  · have coprime := (next_spec (st t) (pos t) (st_positive t)).2.2 _ (earlier_mem lt) line
    change (val t).Coprime (val s) at coprime
    have dvd : p ∣ (val t).gcd (val s) := Nat.dvd_gcd ht hs
    rw [coprime.gcd_eq_one] at dvd
    exact False.elim (hp.not_dvd_one dvd)

private theorem earlier_index {e : ℕ × ℕ × ℕ} {t : ℕ} (he : e ∈ st t) :
    ∃ s < t, e.2.2 = val s := by
  induction t with
  | zero => simp [st] at he
  | succ t ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨t, Nat.lt_succ_self t, rfl⟩
    · obtain ⟨s, hs, hval⟩ := ih he
      exact ⟨s, by omega, hval⟩

private theorem val_le_prime {t p : ℕ} (hp : p.Prime)
    (fresh : ∀ s < t, ¬ p ∣ val s) : val t ≤ p := by
  unfold val next
  apply Nat.sInf_le
  change 0 < p ∧ (∀ e ∈ st t, e.2.2 ≠ p) ∧
    ∀ e ∈ st t, onLine (e.1, e.2.1) (pos t) → Nat.Coprime p e.2.2
  refine ⟨hp.pos, ?_, ?_⟩
  · intro e he eq
    obtain ⟨s, hs, heq⟩ := earlier_index he
    exact fresh s hs (by rw [← heq, eq])
  · intro e he _
    obtain ⟨s, hs, heq⟩ := earlier_index he
    exact hp.coprime_iff_not_dvd.mpr (heq ▸ fresh s hs)

theorem first_prime_multiple {t p : ℕ} (hp : p.Prime) (dvd : p ∣ val t)
    (fresh : ∀ s < t, ¬ p ∣ val s) : val t = p := by
  have pos := (next_spec (st t) (pos t) (st_positive t)).1
  exact le_antisymm (val_le_prime hp fresh) (Nat.le_of_dvd pos dvd)

theorem prime_appears_early {p : ℕ} (hp : p.Prime) : ∃ t < p, val t = p := by
  by_contra! missing
  have nodvd : ∀ t < p, ¬ p ∣ val t := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro dvd
      exact missing t ht (first_prime_multiple hp dvd (fun s hs => ih s hs (hs.trans ht)))
  let f (t : Fin p) : Fin (p-1) := ⟨val t-1, by
    have le : val (t : ℕ) ≤ p := val_le_prime hp (fun s hs => nodvd s (hs.trans t.isLt))
    have ne : val (t : ℕ) ≠ p := missing t t.isLt
    have hp2 := hp.two_le
    omega⟩
  have inj : Function.Injective f := by
    intro x y he
    have same := congrArg Fin.val he
    change val x-1 = val y-1 at same
    have hx : 0 < val x := (next_spec (st x) (pos x) (st_positive x)).1
    have hy : 0 < val y := (next_spec (st y) (pos y) (st_positive y)).1
    exact Fin.ext (val_injective (by omega))
  have card := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at card
  have := hp.pos
  omega

#print axioms prime_unique_on_line
#print axioms prime_appears_early

end A284189Audit
