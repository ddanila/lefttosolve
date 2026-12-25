import FiniteOscillation

/-! Scan nonzero entries and cut immediately before each change of sign. -/
namespace SignChanges263
open SignMask263 FiniteOscillation263 AdaptiveWeighted263

def scan (h : ℕ → ℤ) : ℕ → ℤ × List ℕ
  | 0 => (h 0, [])
  | n+1 =>
    let (a,cs) := scan h n
    let x := h (n+1)
    if x = 0 then (a,cs) else (x,if a*x < 0 then (2*n+1)::cs else cs)

def Valid (h : ℕ → ℤ) (n : ℕ) (a : ℤ) (cs : List ℕ) : Prop :=
  cs.Nodup ∧ (∀ c ∈ cs, c ≤ 2*n ∧ c%2 = 1) ∧
  ∀ j ≤ n, (0 ≤ a → 0 ≤ mask cs j*h j) ∧ (a ≤ 0 → mask cs j*h j ≤ 0)

theorem correct (h : ℕ → ℤ) (n : ℕ) : Valid h n (scan h n).1 (scan h n).2 := by
  induction n with
  | zero => simp [Valid,scan,mask]
  | succ n ih =>
    rw [scan]
    generalize scan h n = u at *
    obtain ⟨a,cs⟩ := u
    obtain ⟨dup,bd,sg⟩ := ih
    have pos (ds : List ℕ) (b : ∀ c ∈ ds, c ≤ 2*(n+1)) :
        0 ≤ mask ds (n+1) := by
      induction ds with
      | nil => simp [mask]
      | cons c ds hds =>
        rw [mask]
        have := b c (by simp)
        exact mul_nonneg (by omega) (hds (fun d hd => b d (by simp [hd])))
    have ext : ∀ c ∈ cs, c ≤ 2*(n+1) ∧ c%2 = 1 := by
      intro c hc
      have := bd c hc
      omega
    dsimp only
    split
    next hx =>
      refine ⟨dup,ext,?_⟩
      intro j l
      rcases Nat.eq_or_lt_of_le l with rfl|lt
      · simp [hx]
      exact sg _ (by omega)
    next hx =>
      split
      next neg =>
        have b : ∀ c ∈ (2*n+1)::cs, c ≤ 2*(n+1) ∧ c%2 = 1 := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl|m
          · omega
          exact ext c m
        refine ⟨List.nodup_cons.mpr ⟨fun m => by have := bd _ m; omega,dup⟩,b,?_⟩
        intro j l
        rcases Nat.eq_or_lt_of_le l with rfl|lt
        · have p := pos _ (fun c m => (b c m).1)
          exact ⟨mul_nonneg p,mul_nonpos_of_nonneg_of_nonpos p⟩
        have v := sg j (by omega)
        dsimp only
        rw [mask,mul_assoc]
        have w : 2*(j:ℤ)-↑(2*n+1:ℕ) ≤ 0 := by omega
        rcases mul_neg_iff.mp neg with ⟨u,t⟩|⟨u,t⟩
        · exact ⟨by omega,fun _ => mul_nonpos_of_nonpos_of_nonneg w (v.1 u.le)⟩
        · exact ⟨fun _ => mul_nonneg_of_nonpos_of_nonpos w (v.2 u.le),by omega⟩
      next nonneg =>
        refine ⟨dup,ext,?_⟩
        intro j l
        rcases Nat.eq_or_lt_of_le l with rfl|lt
        · have p := pos cs (fun c m => (ext c m).1)
          exact ⟨mul_nonneg p,mul_nonpos_of_nonneg_of_nonpos p⟩
        have v := sg j (by omega)
        constructor
        · intro l
          apply v.1
          by_contra! na
          exact nonneg (mul_neg_of_neg_of_pos na (by omega))
        · intro l
          apply v.2
          by_contra! pa
          exact nonneg (mul_neg_of_pos_of_neg pa (by omega))

theorem changes {g : ℕ → ℤ} {n : ℕ} (h : Rich g n) :
    n < 32*(scan (diff g 1 (2*n)) (14*n)).2.length := by
  obtain ⟨dup,b,s⟩ := correct (diff g 1 (2*n)) (14*n)
  refine h.2.2 _ dup (fun m => by have := b _ m; omega)
    (fun c m => by have := b c m; omega) ?_
  rcases le_total 0 (scan (diff g 1 (2*n)) (14*n)).1 with l|l
  · exact Or.inl (fun j u => (s j u).1 l)
  · exact Or.inr (fun j u => (s j u).2 l)

#print axioms correct
#print axioms changes
end SignChanges263
