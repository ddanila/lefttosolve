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

private theorem earlier_entry {e : ℕ × ℕ × ℕ} {t : ℕ} (he : e ∈ st t) :
    ∃ s < t, e = ((pos s).1, (pos s).2, val s) := by
  induction t with
  | zero => simp [st] at he
  | succ t ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨t, Nat.lt_succ_self t, rfl⟩
    · obtain ⟨s, hs, hval⟩ := ih he
      exact ⟨s, by omega, hval⟩

private theorem val_le_of_coprime {m t : ℕ} (hm : 0 < m)
    (fresh : ∀ s < t, val s ≠ m)
    (clear : ∀ s < t, onLine (pos s) (pos t) → Nat.Coprime m (val s)) :
    val t ≤ m := by
  unfold val next
  apply Nat.sInf_le
  change 0 < m ∧ (∀ e ∈ st t, e.2.2 ≠ m) ∧
    ∀ e ∈ st t, onLine (e.1, e.2.1) (pos t) → Nat.Coprime m e.2.2
  refine ⟨hm, ?_, ?_⟩
  · intro e he
    obtain ⟨s, hs, rfl⟩ := earlier_entry he
    exact fresh s hs
  · intro e he line
    obtain ⟨s, hs, rfl⟩ := earlier_entry he
    exact clear s hs line

private theorem val_le_of_radical_dvd {m t : ℕ} (hm : 0 < m)
    (fresh : ∀ s < t, val s ≠ m) (dvd : UniqueFactorizationMonoid.radical m ∣ val t) :
    val t ≤ m := by
  apply val_le_of_coprime hm fresh
  intro s hs line
  have coprime : Nat.Coprime (val t) (val s) :=
    (next_spec (st t) (pos t) (st_positive t)).2.2 _ (earlier_mem hs) line
  exact ((coprime.of_dvd_left dvd).pow_left m).of_dvd_left
    (Nat.dvd_radical_pow_self hm.ne')

/-- A missed positive integer bounds the number of earlier entries carrying
all of its prime factors. -/
theorem card_radical_multiples_of_missing {m N : ℕ} (hm : 0 < m)
    (missing : ∀ t < N, val t ≠ m) :
    ((Finset.range N).filter
      (fun t => UniqueFactorizationMonoid.radical m ∣ val t)).card ≤
        (m - 1) / UniqueFactorizationMonoid.radical m := by
  let d := UniqueFactorizationMonoid.radical m
  let I := (Finset.range N).filter (fun t => d ∣ val t)
  let q (t : ℕ) := val t / d
  have hd : 0 < d :=
    Nat.pos_of_ne_zero (UniqueFactorizationMonoid.squarefree_radical (a := m)).ne_zero
  have inj : Set.InjOn q I := by
    intro s hs t ht eq
    have ds := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have dt := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    apply val_injective
    change val s / d = val t / d at eq
    calc
      val s = val s / d * d := (Nat.div_mul_cancel ds).symm
      _ = val t / d * d := by rw [eq]
      _ = val t := Nat.div_mul_cancel dt
  have subset : I.image q ⊆ Finset.Icc 1 ((m - 1) / d) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htN, dvd⟩ := Finset.mem_filter.mp ht
    have lt := Finset.mem_range.mp htN
    have hle := val_le_of_radical_dvd hm (fun s hs => missing s (hs.trans lt)) dvd
    have hlt := lt_of_le_of_ne hle (missing t lt)
    have hpos : 0 < val t := (next_spec (st t) (pos t) (st_positive t)).1
    exact Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hpos dvd) hd, Nat.div_le_div_right (by omega)⟩
  have bound := Finset.card_le_card subset
  simpa [I, Finset.card_image_of_injOn inj] using bound

/-- Surjectivity onto positive integers is equivalent to cofinal occurrence of
multiples of each positive squarefree integer. -/
theorem positive_surjectivity_iff_squarefree_multiples :
    (∀ m : ℕ, 0 < m → ∃ t, val t = m) ↔
      (∀ d : ℕ, 0 < d → Squarefree d → ∀ N, ∃ t ≥ N, d ∣ val t) := by
  constructor
  · intro surj d hd _ N
    let B := (Finset.range N).sup val
    obtain ⟨t, ht⟩ := surj (d * (B + 1)) (by positivity)
    refine ⟨t, ?_, ht ▸ dvd_mul_right d (B + 1)⟩
    by_contra! h
    have hle : val t ≤ B := Finset.le_sup (f := val) (Finset.mem_range.mpr h)
    have hmul := Nat.le_mul_of_pos_left (B + 1) hd
    omega
  · intro cofinal m hm
    by_contra! missing
    have finite : Set.Finite {t : ℕ | val t ≤ m} :=
      (Set.finite_Iic m).preimage val_injective.injOn
    obtain ⟨N, hN⟩ := finite.bddAbove
    have hrad : 0 < UniqueFactorizationMonoid.radical m :=
      Nat.pos_of_ne_zero (UniqueFactorizationMonoid.squarefree_radical (a := m)).ne_zero
    obtain ⟨t, ht, dvd⟩ := cofinal _ hrad
      (UniqueFactorizationMonoid.squarefree_radical (a := m)) (N + 1)
    have hle := hN (val_le_of_radical_dvd hm (fun s _ => missing s) dvd)
    omega

private theorem val_le_prime {t p : ℕ} (hp : p.Prime)
    (fresh : ∀ s < t, ¬ p ∣ val s) : val t ≤ p := by
  unfold val next
  apply Nat.sInf_le
  change 0 < p ∧ (∀ e ∈ st t, e.2.2 ≠ p) ∧
    ∀ e ∈ st t, onLine (e.1, e.2.1) (pos t) → Nat.Coprime p e.2.2
  refine ⟨hp.pos, ?_, ?_⟩
  · intro e he eq
    obtain ⟨s, hs, rfl⟩ := earlier_entry he
    change val s = p at eq
    exact fresh s hs (by rw [eq])
  · intro e he _
    obtain ⟨s, hs, rfl⟩ := earlier_entry he
    exact hp.coprime_iff_not_dvd.mpr (fresh s hs)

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

private theorem val_le_prime_power {t p e : ℕ} (hp : p.Prime)
    (fresh : ∀ s < t, val s ≠ p^e)
    (clear : ∀ s < t, onLine (pos s) (pos t) → ¬ p ∣ val s) : val t ≤ p^e := by
  apply val_le_of_coprime (pow_pos hp.pos _) fresh
  intro s hs line
  exact (hp.coprime_iff_not_dvd.mpr (clear s hs line)).pow_left e

theorem prime_multiple_bounded_before_power {t p e : ℕ} (hp : p.Prime)
    (fresh : ∀ s < t, val s ≠ p^e) (hdiv : p ∣ val t) : val t ≤ p^e := by
  apply val_le_prime_power hp fresh
  intro s hs line dvd
  exact (Nat.ne_of_lt hs) (prime_unique_on_line hp dvd hdiv line)

private theorem card_blocked_by_label {α : Type*} [DecidableEq α] (I B : Finset ℕ)
    (label : ℕ → α) (injective : Set.InjOn label I) :
    (I.filter fun i => label i ∈ B.image label).card ≤ B.card := by
  classical
  calc
    _ = ((I.filter fun i => label i ∈ B.image label).image label).card :=
      (Finset.card_image_of_injOn (injective.mono fun _ h => (Finset.mem_filter.mp h).1)).symm
    _ ≤ (B.image label).card := Finset.card_le_card (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2)
    _ ≤ B.card := Finset.card_image_le

private def diffLabel (i : ℕ) : ℤ := ((pos i).1 : ℤ) - (pos i).2

/-- If a value is missing, each earlier entry sharing one of its prime
factors can block at most four cells with pairwise distinct line labels. -/
theorem separated_cells_bound_of_missing {m cutoff : ℕ} (hm : 0 < m) (I : Finset ℕ)
    (early : ∀ i ∈ I, i < cutoff)
    (rows : Set.InjOn (fun i => (pos i).1) I) (cols : Set.InjOn (fun i => (pos i).2) I)
    (diags : Set.InjOn diffLabel I) (antis : Set.InjOn (fun i => (pos i).1+(pos i).2) I)
    (missing : ∀ t < cutoff, val t ≠ m) :
    I.card ≤ m - 1 + 4 * ((Finset.range cutoff).filter
      (fun j => ¬ Nat.Coprime m (val j))).card := by
  classical
  let B := (Finset.range cutoff).filter fun j => ¬ Nat.Coprime m (val j)
  let R := I.filter fun i => (pos i).1 ∈ B.image fun j => (pos j).1
  let C := I.filter fun i => (pos i).2 ∈ B.image fun j => (pos j).2
  let D := I.filter fun i => diffLabel i ∈ B.image diffLabel
  let A := I.filter fun i => (pos i).1+(pos i).2 ∈ B.image fun j => (pos j).1+(pos j).2
  let blocked := R ∪ C ∪ D ∪ A
  let F := I \ blocked
  have blocked_card : blocked.card ≤ 4*B.card := by
    have rh : R.card ≤ B.card := card_blocked_by_label I B _ rows
    have ch : C.card ≤ B.card := card_blocked_by_label I B _ cols
    have dh : D.card ≤ B.card := card_blocked_by_label I B _ diags
    have ah : A.card ≤ B.card := card_blocked_by_label I B _ antis
    have rc := Finset.card_union_le R C
    have rcd := Finset.card_union_le (R ∪ C) D
    have rcda := Finset.card_union_le (R ∪ C ∪ D) A
    dsimp [blocked]
    omega
  have clear {i} (hi : i ∈ F) {j} (hj : j ∈ B) : ¬ onLine (pos j) (pos i) := by
    intro line
    have ii : i ∈ I := (Finset.mem_sdiff.mp hi).1
    apply (Finset.mem_sdiff.mp hi).2
    rcases line with row | col | diag | anti
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ii, Finset.mem_image.mpr ⟨j, hj, row⟩⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ii, Finset.mem_image.mpr ⟨j, hj, col⟩⟩)))
    · have eq : diffLabel j = diffLabel i := by unfold diffLabel; omega
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ii, Finset.mem_image.mpr ⟨j, hj, eq⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ii, Finset.mem_image.mpr ⟨j, hj, anti⟩⟩)
  have free_card : F.card ≤ m-1 := by
    let T := (Finset.range (m)).erase 0
    have card : T.card = m-1 := by
      simp [T, hm]
    rw [← card]
    apply Finset.card_le_card_of_injOn val _ val_injective.injOn
    intro i hi
    have ic := early i (Finset.mem_sdiff.mp hi).1
    have le := val_le_of_coprime hm (fun j hj => missing j (hj.trans ic)) (t := i) (by
      intro j hj line
      by_contra hn
      exact clear hi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans ic), hn⟩) line)
    have ne := missing i ic
    have pos : 0 < val i := (next_spec (st i) (pos i) (st_positive i)).1
    simp only [T, Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  have all : I ⊆ F ∪ blocked := by
    intro i hi
    by_cases h : i ∈ blocked
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩)
  have total := (Finset.card_le_card all).trans (Finset.card_union_le F blocked)
  change I.card ≤ m - 1 + 4 * B.card
  omega

/-- Enough cells meeting distinct rows, columns, and both kinds of diagonals force a prime power to occur. -/
private theorem prime_power_of_separated_cells {p e cutoff : ℕ} (hp : p.Prime) (I : Finset ℕ)
    (early : ∀ i ∈ I, i < cutoff)
    (rows : Set.InjOn (fun i => (pos i).1) I) (cols : Set.InjOn (fun i => (pos i).2) I)
    (diags : Set.InjOn diffLabel I) (antis : Set.InjOn (fun i => (pos i).1+(pos i).2) I)
    (many : p^e + 4*((p^e-1)/p) ≤ I.card) : ∃ t < cutoff, val t = p^e := by
  classical
  by_contra! missing
  let B := (Finset.range cutoff).filter fun j => p ∣ val j
  have B_card : B.card ≤ (p^e-1)/p := by
    by_cases he : e = 0
    · subst e
      exfalso
      have bound := separated_cells_bound_of_missing (m := 1) (by decide)
        I early rows cols diags antis (by simpa using missing)
      have hz : I.card ≤ 0 := by simpa using bound
      have hp : 1 ≤ I.card := by simpa using many
      exact (by decide : ¬ 1 ≤ 0) (hp.trans hz)
    · have hrad : UniqueFactorizationMonoid.radical (p ^ e) = p := by
        simpa using UniqueFactorizationMonoid.radical_pow_of_prime hp.prime he
      simpa [B, hrad] using card_radical_multiples_of_missing (pow_pos hp.pos _) missing
  have blockers : ((Finset.range cutoff).filter
      (fun j => ¬ Nat.Coprime (p^e) (val j))).card ≤ B.card := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, hn⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hj, ?_⟩
    by_contra hd
    exact hn ((hp.coprime_iff_not_dvd.mpr hd).pow_left e)
  have bound := separated_cells_bound_of_missing (pow_pos hp.pos _) I early rows cols
    diags antis missing
  have pp : 0 < p^e := pow_pos hp.pos _
  omega

/-- Starting index of the antidiagonal with coordinate sum s + 2. -/
def start : ℕ → ℕ
  | 0 => 0
  | s+1 => start s + (s+1)

private theorem start_monotone : Monotone start := by
  apply monotone_nat_of_le_succ
  intro s
  exact Nat.le_add_right (start s) (s+1)

private theorem pos_at {s k : ℕ} (hk : k ≤ s) :
    pos (start s+k) = (s+1-k,k+1) := by
  induction s generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    rfl
  | succ s ih =>
    have first : pos (start (s+1)) = (s+2,1) := by
      change pos (start s+(s+1)) = _
      rw [show start s+(s+1) = start s+s+1 by omega, pos, ih (Nat.le_refl s), nextPos]
      simp
    induction k with
    | zero => simpa using first
    | succ k step =>
      have prior := step (by omega)
      rw [show start (s+1)+(k+1) = (start (s+1)+k)+1 by omega, pos, prior, nextPos]
      rw [if_pos (by omega)]
      congr 1

private def spaced (j : ℕ) : ℕ := start (3*j+1)+j

private theorem spaced_pos (j : ℕ) : pos (spaced j) = (2*j+2,j+1) := by
  unfold spaced
  rw [pos_at (by omega)]
  congr 1
  omega

private theorem spaced_injective : Function.Injective spaced := by
  intro i j same
  have eq := congrArg (fun t => (pos t).2) same
  simp only [spaced_pos] at eq
  omega

/-- An explicit finite antidiagonal bound for the occurrence of every prime power. -/
theorem prime_power_appears_early {p : ℕ} (hp : p.Prime) (e : ℕ) :
    let m := p^e
    let K := m+4*((m-1)/p)
    ∃ t < start (3*K+2), val t = m := by
  let m := p^e
  let K := m+4*((m-1)/p)
  let I := (Finset.range K).image spaced
  apply prime_power_of_separated_cells hp I
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have jlt := Finset.mem_range.mp hj
    have order : start (3*j+2) ≤ start (3*K+2) := start_monotone (by omega)
    have lt : spaced j < start (3*j+2) := by
      change start (3*j+1)+j < start (3*j+1)+(3*j+2)
      omega
    exact lt_of_lt_of_le lt order
  · intro i hi j hj eq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [spaced_pos] at eq
    exact congrArg spaced (by omega)
  · intro i hi j hj eq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [spaced_pos] at eq
    exact congrArg spaced (by omega)
  · intro i hi j hj eq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [diffLabel, spaced_pos] at eq
    exact congrArg spaced (by omega)
  · intro i hi j hj eq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [spaced_pos] at eq
    exact congrArg spaced (by omega)
  · simp [I, Finset.card_image_of_injective _ spaced_injective, K, m]

#print axioms separated_cells_bound_of_missing
#print axioms card_radical_multiples_of_missing
#print axioms positive_surjectivity_iff_squarefree_multiples
#print axioms prime_unique_on_line
#print axioms prime_power_appears_early
#print axioms prime_power_of_separated_cells
#print axioms prime_appears_early

end A284189Audit
