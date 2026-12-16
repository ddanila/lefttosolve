import Mathlib.Tactic

/- The parity walk for OEIS A326825 cannot stay in five consecutive levels.
   The recurrence below uses the catalog's nextTri and f definitions. -/
namespace TriBarrier

def tri (m : ℕ) := m * (m + 1) / 2

noncomputable def nextTri (k : ℕ) : ℕ :=
  sInf {t : ℕ | k < t ∧ ∃ m : ℕ, t = m * (m + 1) / 2}

noncomputable def f (k : ℕ) : ℕ :=
  if k % 2 = 0 then k / 2 else k + nextTri k

lemma upper {n m : ℕ} (h : n < tri m) : nextTri n ≤ tri m :=
  Nat.sInf_le (s := {t : ℕ | n < t ∧ ∃ j : ℕ, t = j * (j + 1) / 2}) ⟨h,m,rfl⟩

lemma doubleTri (m : ℕ) : 2 * tri m = m * (m+1) := by
  have h : 2 ∣ m*(m+1) := by
    rcases Nat.even_or_odd m with ⟨k,h⟩ | ⟨k,h⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  exact Nat.mul_div_cancel' h

lemma lower (n : ℕ) : n < nextTri n := by
  have h : n < tri (2*n+2) := by have := doubleTri (2*n+2); nlinarith
  exact (Nat.sInf_mem (s := {t : ℕ | n < t ∧ ∃ j : ℕ, t = j * (j + 1) / 2})
    ⟨_,h,2*n+2,rfl⟩).1

lemma crossing {m n : ℕ} (hm : m % 2 = 1) (hn : n < tri (2*m+1))
    (hc : tri (2*m) < nextTri n) : nextTri n % 2 = 0 := by
  have ht := upper hn
  obtain ⟨j,hj⟩ : ∃ j, nextTri n = tri j := by
    have H := Nat.sInf_mem (s := {t : ℕ | n < t ∧ ∃ i : ℕ, t = i * (i+1)/2})
      ⟨_,hn,2*m+1,rfl⟩
    exact H.2
  have mono : Monotone tri := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  have he : nextTri n = tri (2*m+1) := by
    by_cases h : j ≤ 2*m
    · have := mono h
      omega
    · have := mono (show 2*m+1 ≤ j by omega)
      omega
  rw [he, show tri (2*m+1) = (2*m+1)*(m+1) by
    have := doubleTri (2*m+1); nlinarith, Nat.mul_mod]
  simp [show (m+1)%2 = 0 by omega]

lemma aligned (N : ℕ) : ∃ a b : ℕ, N ≤ a ∧ a+4 ≤ b ∧ a%4 = 3 ∧ b%2 = 1 ∧
    tri b = 2*tri a + 1 := by
  induction N with
  | zero => exact ⟨323,457,by decide,by decide,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨a,b,ha,hab,h1,h2,h3⟩ := ih
    refine ⟨577*a+408*b+492,816*a+577*b+696,by omega,by omega,by omega,by omega,?_⟩
    have eq : b*(b+1) = 2*(a*(a+1))+2 := by
      have := doubleTri a
      have := doubleTri b
      omega
    have e1 := doubleTri (577*a+408*b+492)
    have e2 := doubleTri (816*a+577*b+696)
    linarith

lemma jump {m n : ℕ} (hm : m%2 = 1) (hn : n%2 ≠ 0) (ht : n < tri (2*m+1))
    (hl : n ≤ 4*tri m) :
    f n ≤ n + (4*tri m + m + 1) ∧ (8*tri m < f n → f n % 2 = 1) := by
  have E : tri (2*m+1) = 4*tri m + m + 1 := by
    have := doubleTri (2*m+1); have := doubleTri m; linarith
  have F : tri (2*m) ≤ 4*tri m := by
    have := doubleTri (2*m); have := doubleTri m; linarith
  have := upper ht
  rw [f, if_neg hn]
  constructor
  · omega
  · intro h
    have := crossing hm ht (by omega)
    omega

def safe (a h n : ℕ) : Prop :=
  (h = 0 → n ≤ tri a) ∧ (h = 1 → n ≤ 2*tri a) ∧
  (h = 2 → n ≤ 4*tri a) ∧
  (h = 3 → n ≤ 8*tri a+a ∧ (8*tri a < n → n%2 = 1)) ∧
  (h = 4 → n%2 = 1 ∨ n ≤ 16*tri a)

def moves (n h j : ℕ) : Prop :=
  if n%2 = 0 then h = j+1 else j = h+1

lemma stable {a b h j n : ℕ} (hab : a+4 ≤ b) (ha : a%4 = 3) (hb : b%2 = 1)
    (he : tri b = 2*tri a + 1) (hs : safe a h n) (hm : moves n h j)
    (hh : h ≤ 4) (hj : j ≤ 4) : safe a j (f n) := by
  unfold safe at *
  unfold moves at hm
  by_cases hn : n%2 = 0
  · rw [if_pos hn] at hm
    rw [f, if_pos hn]
    omega
  rw [if_neg hn] at hm
  have h0 : tri a % 2 = 0 := by
    have d : 4 ∣ a*(a+1) := dvd_mul_of_dvd_right (by omega) _
    have := doubleTri a
    omega
  have hh' : h ≤ 3 := by omega
  interval_cases h
  · have := upper (show n < tri a by omega)
    rw [f, if_neg hn]
    omega
  · have := upper (show n < tri b by omega)
    rw [f, if_neg hn]
    omega
  · have H : tri (2*a+1) = 4*tri a+a+1 := by
      have := doubleTri (2*a+1); have := doubleTri a; linarith
    have := jump (m := a) (by omega) hn (by omega) (by omega)
    omega
  · have H : tri (2*b+1) = 4*tri b+b+1 := by
      have := doubleTri (2*b+1); have := doubleTri b; linarith
    have E : tri (2*b) = 8*tri a+4-b := by
      have := doubleTri (2*b); have := doubleTri b
      have e : tri (2*b)+b = 4*tri b := by linarith
      omega
    by_cases hc : tri (2*b) < nextTri n
    · have := crossing hb (show n < tri (2*b+1) by omega) hc
      rw [f, if_neg hn]
      omega
    · rw [f, if_neg hn]
      omega

def score (n h : ℕ) := 5 * (2^(4-h) * n) + (4-h)

lemma gains {n h j : ℕ} (hm : moves n h j) (hh : h ≤ 4) (hj : j ≤ 4) :
    score n h < score (f n) j := by
  have := lower n
  unfold moves at hm
  unfold f score
  split at hm
  · rename_i he
    rw [if_pos he, hm]
    have : j ≤ 3 := by omega
    interval_cases j <;> norm_num <;> omega
  · rename_i ho
    rw [if_neg ho, hm]
    have : h ≤ 3 := by omega
    interval_cases h <;> norm_num <;> omega

theorem no_strip (s h : ℕ → ℕ) (step : ∀ i, s (i+1) = f (s i))
    (walk : ∀ i, moves (s i) (h i) (h (i+1))) : ¬ ∀ i, h i ≤ 4 := by
  intro small
  obtain ⟨a,b,ha,hab,h1,h2,he⟩ := aligned (s 0)
  have ht : s 0 ≤ tri a := by
    have := doubleTri a
    nlinarith
  have inv : ∀ i, safe a (h i) (s i) := by
    intro i
    induction i with
    | zero => unfold safe; omega
    | succ i ih =>
      rw [step]
      exact stable hab h1 h2 he ih (walk i) (small i) (small _)
  have growth : ∀ i, i ≤ score (s i) (h i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      rw [step]
      exact lt_of_le_of_lt ih (gains (walk i) (small i) (small _))
  let i := 100 * (tri a + a + 1)
  have hs := inv i
  have hg := growth i
  have hi := small i
  have hj := small (i+1)
  have hm := walk i
  unfold moves at hm
  have ev : h i = 4 → s i % 2 = 0 := by split at hm <;> omega
  unfold safe at hs
  unfold score at hg
  have eq : i = 100 * (tri a + a + 1) := rfl
  generalize h i = j at hs hg ev hi
  interval_cases j <;> norm_num at hg <;> omega

#print axioms no_strip

/-- On every tail the cumulative odd-minus-even count exits each band of width four. -/
theorem leaves_band (s : ℕ → ℕ) (h : ℕ → ℤ)
    (step : ∀ i, s (i+1) = f (s i))
    (walk : ∀ i, h (i+1) = h i + (if s i % 2 = 0 then -1 else 1))
    (N : ℕ) (b : ℤ) : ∃ i ≥ N, h i < b ∨ b+4 < h i := by
  by_contra! bounded
  apply no_strip (fun i => s (N+i)) (fun i => (h (N+i) - b).toNat)
  · intro i
    rw [← Nat.add_assoc, step]
  · intro i
    have := bounded (N+i) (by omega)
    have := bounded (N+i+1) (by omega)
    have hw := walk (N+i)
    unfold moves
    rw [← Nat.add_assoc]
    split <;> split at hw <;> omega
  · intro i
    have := bounded (N+i) (by omega)
    omega

#print axioms leaves_band
end TriBarrier
