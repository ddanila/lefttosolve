import Mathlib

/-! Interval bounds for Sun's shifted sum, in any finite dimension.
The geometric estimate follows our three-prime proof for MO 315770. -/
namespace ShiftedBoxes
open Finset
def R (p a : ℕ) : ℚ := ∑ i ∈ range (a+1), 1 / (p:ℚ)^i

def U (p a : ℕ) (fixed : Bool) : ℚ :=
  if fixed then R p a else (p:ℚ)/(p-1:ℚ)

lemma cap {p i a : ℕ} (hp : 1 < p) (e : Bool) (he : e = false ∨ i = a) :
    R p a ≤ U p i e := by
  cases e
  · have h : (1:ℚ) < p := by exact_mod_cast hp
    have h0 : (0:ℚ) < p := by linarith
    have hh : (p:ℚ)⁻¹ < 1 := (inv_lt_one₀ h0).mpr h
    simp only [U, Bool.false_eq_true, if_false, R, one_div, ← inv_pow]
    rw [geom_sum_eq hh.ne]
    apply (div_le_iff_of_neg (sub_neg.mpr hh)).mpr
    have hp1 : (0:ℚ) < p-1 := by linarith
    rw [show (p:ℚ) / (p-1:ℚ) * ((p:ℚ)⁻¹-1) = -1 by field_simp; ring]
    linarith [pow_pos (inv_pos.mpr h0) (a+1)]
  · simp [U, he.resolve_left (by decide)]

variable {n : ℕ}

def grid (a : Fin n → ℕ) := Fintype.piFinset (fun j => range (a j + 1))

def term (p x : Fin n → ℕ) : ℚ := ∏ j, (p j : ℚ) ^ x j

def shifted (p a : Fin n → ℕ) : ℚ := ∑ x ∈ grid a, 1 / (term p x + 1)

lemma subset {a b : Fin n → ℕ} (h : a ≤ b) : grid a ⊆ grid b := by
  intro x hx
  simp only [grid, Fintype.mem_piFinset, mem_range] at hx ⊢
  exact fun j => (hx j).trans_le (Nat.add_le_add_right (h j) _)

lemma lower {p q a b : Fin n → ℕ} (h : a ≤ b)
    (pq : ∀ j, p j ≤ q j ∨ a j = 0) : shifted q a ≤ shifted p b := by
  unfold shifted
  apply le_trans (b := ∑ x ∈ grid a, 1 / (term p x + 1))
  · apply sum_le_sum
    intro x hx
    apply one_div_le_one_div_of_le
    · unfold term
      positivity
    apply add_le_add_left
    apply prod_le_prod (by intros; positivity)
    intro j _
    rcases pq j with hj|hj
    · gcongr
    · have h0 := mem_range.mp ((Fintype.mem_piFinset.mp hx) j)
      rw [show x j = 0 by omega]
      simp
  · exact sum_le_sum_of_subset_of_nonneg (subset h) (by intros; unfold term; positivity)

lemma unshifted (p a : Fin n → ℕ) :
    (∏ j, R (p j) (a j)) = ∑ x ∈ grid a, 1 / term p x := by
  unfold R grid term
  rw [prod_univ_sum (κ := fun _ : Fin n => ℕ) (fun j => range (a j+1))
    (fun j k => 1 / (p j : ℚ)^k)]
  simp

lemma upper {p a b : Fin n → ℕ} (hp : ∀ j, 1 < p j) (h : a ≤ b)
    (fixed : Fin n → Bool) (hf : ∀ j, fixed j = false ∨ a j = b j) :
    shifted p b ≤ shifted p a + (∏ j, U (p j) (a j) (fixed j)) -
      ∏ j, R (p j) (a j) := by
  have grow : (∏ j, R (p j) (a j)) - shifted p a ≤
      (∏ j, R (p j) (b j)) - shifted p b := by
    unfold shifted
    rw [unshifted, unshifted, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum_of_subset_of_nonneg (subset h)
    intro x _ _
    have pos : 0 < term p x := by
      apply prod_pos
      intro j _
      have h0 : 0 < p j := Nat.zero_lt_of_lt (hp j)
      positivity
    exact sub_nonneg.mpr (one_div_le_one_div_of_le pos (by linarith))
  have bound : (∏ j, R (p j) (b j)) ≤ ∏ j, U (p j) (a j) (fixed j) := by
    apply prod_le_prod
    · intro j _
      exact sum_nonneg (by intros; positivity)
    · exact fun j _ => cap (hp j) _ (hf j)
  linarith only [grow, bound]

/-- At the lower corner drop every axis with no finite prime upper bound.
At the upper corner allow the exponents on unfixed axes to tend to infinity. -/
theorem exclude {p lo hi a m l : Fin n → ℕ} {fixed : Fin n → Bool}
    (hp : ∀ j, 1 < lo j) (hlo : lo ≤ p) (hhi : ∀ j, p j ≤ hi j ∨ l j = 0)
    (hl : l ≤ m) (hm : m ≤ a) (hf : ∀ j, fixed j = false ∨ m j = a j)
    (w : ℤ) (left : (w : ℚ) < shifted hi l)
    (right : shifted lo m + (∏ j, U (lo j) (m j) (fixed j)) -
      (∏ j, R (lo j) (m j)) < (w : ℚ) + 1) :
    ∀ z : ℤ, shifted p a ≠ z := by
  intro z hz
  have low := left.trans_le (lower (hl.trans hm) hhi)
  have high := (lower (le_refl a) (fun j => Or.inl (hlo j))).trans_lt
    ((upper hp hm fixed hf).trans_lt right)
  rw [hz] at low high
  have : w < z := by exact_mod_cast low
  have : z < w + 1 := by exact_mod_cast high
  omega

#print axioms exclude

def value (p a : Fin n → ℕ) := ∏ j, p j ^ a j

variable {p : Fin n → ℕ} (hp : ∀ j, (p j).Prime) (inj : Function.Injective p)
include hp

lemma nz (a : Fin n → ℕ) : value p a ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hp j).ne_zero

lemma outside (a : Fin n → ℕ) (q : ℕ) (h : q ∉ Set.range p) :
    (value p a).factorization q = 0 := by
  unfold value
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  apply sum_eq_zero
  intro j _
  have ne : p j ≠ q := fun e => h ⟨j,e⟩
  simp [Nat.factorization_pow, (hp j).factorization, Ne.symm ne]

include inj

lemma coord (a : Fin n → ℕ) (i : Fin n) : (value p a).factorization (p i) = a i := by
  unfold value
  rw [Nat.factorization_prod_apply (fun j _ => pow_ne_zero _ (hp j).ne_zero),
    sum_eq_single_of_mem i (mem_univ i), Nat.factorization_pow_self (hp i)]
  intro j _ hj
  have ne : p j ≠ p i := fun e => hj (inj e)
  simp [Nat.factorization_pow, (hp j).factorization, Ne.symm ne]

theorem divisors (a : Fin n → ℕ) :
    shifted p a = ∑ d ∈ (value p a).divisors, 1 / ((d : ℚ) + 1) := by
  apply sum_bij (fun x _ => value p x)
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_dvd _ _ ?_, nz hp a⟩
    intro j _
    exact pow_dvd_pow _ (Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hx j)))
  · intro x _ y _ e
    funext j
    rw [← coord hp inj x j, ← coord hp inj y j, e]
  · intro d hd
    have nd : d ≠ 0 := by
      intro e
      have hdvd := (Nat.mem_divisors.mp hd).1
      rw [e, zero_dvd_iff] at hdvd
      exact nz hp a hdvd
    have le := (Nat.factorization_le_iff_dvd nd (nz hp a)).mpr (Nat.mem_divisors.mp hd).1
    let x := fun j => d.factorization (p j)
    refine ⟨x, Fintype.mem_piFinset.mpr ?_, Nat.eq_of_factorization_eq (nz hp x) nd ?_⟩
    · intro j
      exact mem_range.mpr (Nat.lt_succ_of_le ((le (p j)).trans_eq (coord hp inj a j)))
    · intro q
      by_cases h : q ∈ Set.range p
      · obtain ⟨j,rfl⟩ := h
        exact coord hp inj x j
      · rw [outside hp x q h]
        exact (Nat.eq_zero_of_le_zero ((le q).trans_eq (outside hp a q h))).symm
  · intro x _
    simp [value, term]

#print axioms divisors
end ShiftedBoxes

namespace ShiftedBoxes
open Finset

abbrev Four := Fin 4 → ℕ

/-- Kernel evaluation uses four nested loops of natural numbers. -/
def loop (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun i r => r + f (i+1)) n

lemma loop_eq (f : ℕ → ℕ) (n : ℕ) : loop f n = ∑ i ∈ range (n+1), f i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def scaled (s : ℕ) (p a : Four) : ℕ :=
  loop (fun i => loop (fun j => loop (fun k => loop (fun l =>
    s / (p 0 ^ i * p 1 ^ j * p 2 ^ k * p 3 ^ l + 1))
    (a 3)) (a 2)) (a 1)) (a 0)

lemma scaled_eq (s : ℕ) (p a : Four) :
    scaled s p a = ∑ x ∈ grid a, s / (value p x + 1) := by
  simp only [scaled, loop_eq, ← sum_product']
  apply sum_bij' (fun (t : ℕ × ℕ × ℕ × ℕ) _ => ![t.1,t.2.1,t.2.2.1,t.2.2.2])
    (fun (x : Four) _ => (x 0,x 1,x 2,x 3))
  · intro t ht
    simpa [grid, Fintype.mem_piFinset, Fin.forall_fin_succ] using ht
  · intro x hx
    simpa [grid, Fintype.mem_piFinset, Fin.forall_fin_succ] using hx
  · intro t _
    rfl
  · intro x _
    funext j
    fin_cases j <;> rfl
  · intro t _
    simp [value, Fin.prod_univ_four, mul_assoc]

def size (a : Four) := (a 0+1)*(a 1+1)*(a 2+1)*(a 3+1)

lemma size_eq (a : Four) : size a = (grid a).card := by
  simp [size, grid, Fintype.card_piFinset, Fin.prod_univ_four, mul_assoc]

lemma scaled_bounds (s : ℕ) (p a : Four) :
    (scaled s p a : ℚ) ≤ s * shifted p a ∧
    (s : ℚ) * shifted p a ≤ ((scaled s p a + size a : ℕ) : ℚ) := by
  rw [scaled_eq, size_eq, Nat.cast_add, Nat.cast_sum, shifted, mul_sum]
  have eq (x : Four) : (s:ℚ) * (1 / (term p x + 1)) =
      (s:ℚ) / ((value p x : ℚ) + 1) := by simp [term,value,div_eq_mul_inv]
  simp only [eq]
  constructor
  · apply sum_le_sum
    intro x _
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self s (value p x + 1)
  · rw [show ((grid a).card : ℚ) = ∑ _x ∈ grid a, (1 : ℚ) by simp, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < value p x + 1)).mp
      (Nat.lt_succ_self (s / (value p x + 1)))
    exact_mod_cast h.le

def num (p a : ℕ) (f : Bool) := if f then p^(a+1)-1 else p
def den (p a : ℕ) (f : Bool) := if f then p^a*(p-1) else p-1

lemma den_pos {p : ℕ} (hp : 1 < p) (a : ℕ) (f : Bool) : 0 < den p a f := by
  have : 0 < p-1 := by omega
  unfold den
  split <;> positivity

lemma geometric {p : ℕ} (hp : 1 < p) (a : ℕ) (f : Bool) :
    U p a f = (num p a f : ℚ) / (den p a f : ℚ) := by
  have h : (1:ℚ) < p := by exact_mod_cast hp
  have h0 : (0:ℚ) < p := by linarith
  have hm : (0:ℚ) < p-1 := by linarith
  cases f
  · simp [num,den,U,Nat.cast_sub (by omega : 1 ≤ p)]
  · have h1 : 1 ≤ p^(a+1) := Nat.one_le_pow _ _ (by omega)
    simp only [U, if_true, num, den, Nat.cast_mul, Nat.cast_sub h1,
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_pow, Nat.cast_one, R, one_div, ← inv_pow]
    rw [geom_sum_eq (inv_lt_one₀ h0 |>.mpr h).ne, inv_pow, pow_succ]
    have hn : (1:ℚ) - p ≠ 0 := by linarith
    field_simp
    ring

def product4 (f : Four) := f 0 * f 1 * f 2 * f 3

def top (p a : Four) (f : Fin 4 → Bool) := product4 fun j => num (p j) (a j) (f j)
def bot (p a : Four) (f : Fin 4 → Bool) := product4 fun j => den (p j) (a j) (f j)

lemma top_bot {p : Four} (hp : ∀ j, 1 < p j) (a : Four) (f : Fin 4 → Bool) :
    (∏ j, U (p j) (a j) (f j)) = (top p a f : ℚ) / (bot p a f : ℚ) := by
  simp_rw [geometric (hp _)]
  rw [prod_div_distrib]
  simp [Fin.prod_univ_four,top,bot,product4,mul_assoc]

lemma bot_pos {p : Four} (hp : ∀ j, 1 < p j) (a : Four) (f : Fin 4 → Bool) :
    0 < (bot p a f : ℚ) := by
  unfold bot product4
  have h := fun j => den_pos (hp j) (a j) (f j)
  exact_mod_cast mul_pos (mul_pos (mul_pos (h 0) (h 1)) (h 2)) (h 3)

def exactAxes : Fin 4 → Bool := fun _ => true

def check (s : ℕ) (lo hi m l : Four) (f : Fin 4 → Bool) : Bool :=
  let lower := scaled s hi l
  let w := lower / s
  let t := top lo m f
  let b := bot lo m f
  let u := top lo m exactAxes
  let c := bot lo m exactAxes
  decide (w*s < lower) &&
    decide ((scaled s lo m + size m)*b*c + s*t*c < (w+1)*s*b*c + s*u*b)

lemma cross {s r b t c u w : ℕ} (hs : 0 < (s:ℚ)) (hb : 0 < (b:ℚ))
    (hc : 0 < (c:ℚ)) (h : r*b*c + s*t*c < (w+1)*s*b*c + s*u*b) :
    (r:ℚ)/s + (t:ℚ)/b - (u:ℚ)/c < (w:ℚ)+1 := by
  have e : (r:ℚ)*b*c + s*t*c < ((w:ℚ)+1)*s*b*c + s*u*b := by exact_mod_cast h
  field_simp
  linarith only [e]

theorem check_sound {s : ℕ} {p lo hi a m l : Four} {f : Fin 4 → Bool}
    (hs : 0 < s) (hp : ∀ j, 1 < lo j) (hlo : lo ≤ p)
    (hhi : ∀ j, p j ≤ hi j ∨ l j = 0)
    (hl : l ≤ m) (hm : m ≤ a) (hf : ∀ j, f j = false ∨ m j = a j)
    (ok : check s lo hi m l f = true) :
    ∀ z : ℤ, shifted p a ≠ z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  let w := scaled s hi l / s
  have pos : 0 < (s:ℚ) := by exact_mod_cast hs
  apply exclude hp hlo hhi hl hm hf (w : ℤ)
  · rw [Int.cast_natCast]
    apply (mul_lt_mul_iff_right₀ pos).mp
    apply lt_of_lt_of_le _ (scaled_bounds s hi l).1
    rw [mul_comm]
    exact_mod_cast ok.1
  · have c := cross pos (bot_pos hp m f) (bot_pos hp m exactAxes) ok.2
    have e : (∏ j, R (lo j) (m j)) = (top lo m exactAxes : ℚ) / (bot lo m exactAxes : ℚ) := by
      simpa only [U,exactAxes,if_true] using top_bot hp m exactAxes
    rw [top_bot hp m f, e, Int.cast_natCast]
    apply lt_of_le_of_lt _ c
    gcongr
    rw [le_div_iff₀ pos, mul_comm]
    exact (scaled_bounds s lo m).2

#print axioms check_sound
end ShiftedBoxes

namespace ShiftedBoxes

/-- A window needs no primality claims at its endpoints, just four
open intervals avoiding primes. -/
def Window (b : Fin 5 → ℕ) : Prop :=
  ∀ i : Fin 4, ∀ q : ℕ, q.Prime → q ≤ b i.castSucc ∨ b i.succ ≤ q

theorem Window.cut {b : Fin 5 → ℕ} (h : Window b) {p : Four}
    (hp : ∀ i, (p i).Prime) (ord : StrictMono p) (j : Fin 4) :
    (∀ i ≤ j, p i ≤ b i.castSucc) ∨ (∀ i ≥ j, b i.succ ≤ p i) := by
  have g : ∀ i, p i ≤ b (Fin.castSucc i) ∨ b i.succ ≤ p i :=
    fun i => h i _ (hp i)
  have chain (d : ℕ) (u v : Fin 4) (e : u.val + d = v.val) :
      (p v ≤ b v.castSucc → p u ≤ b u.castSucc) ∧
      (b u.succ ≤ p u → b v.succ ≤ p v) := by
    induction d generalizing v with
    | zero =>
      have : u = v := Fin.ext (by omega)
      subst v
      exact ⟨id,id⟩
    | succ d ih =>
      let t : Fin 4 := ⟨u.val+d,by omega⟩
      obtain ⟨back,fwd⟩ := ih t rfl
      have et : t.succ = v.castSucc := Fin.ext (by simp [t]; omega)
      have tv := ord (show t < v by simp [t,Fin.lt_def]; omega)
      have ht := g t
      rw [et] at ht
      constructor
      · intro hv
        apply back
        omega
      · intro hu
        have h0 := fwd hu
        rw [et] at h0
        have := g v
        omega
  have back (i : Fin 4) (hi : p i ≤ b i.castSucc) :
      ∀ k ≤ i, p k ≤ b k.castSucc :=
    fun k hk => (chain (i.val-k.val) k i (by omega)).1 hi
  have forward (i : Fin 4) (hi : b i.succ ≤ p i) :
      ∀ k ≥ i, b k.succ ≤ p k :=
    fun k hk => (chain (k.val-i.val) i k (by omega)).2 hi
  exact (g j).imp (back j) (forward j)

structure Cell where
  lo : Four
  hi : Four
  m : Four
  fixed : Fin 4 → Bool

def Cell.contains (c : Cell) (p a : Four) : Prop :=
  c.lo ≤ p ∧ (∀ i, c.hi i = 0 ∨ p i ≤ c.hi i) ∧ c.m ≤ a ∧
  ∀ i, c.fixed i = false ∨ c.m i = a i

def Cell.left (c : Cell) (j : Fin 4) (b : Fin 5 → ℕ) : Cell :=
  {c with hi := fun i => if i ≤ j then
    if c.hi i = 0 then b i.castSucc else min (c.hi i) (b i.castSucc)
    else c.hi i}

def Cell.right (c : Cell) (j : Fin 4) (b : Fin 5 → ℕ) : Cell :=
  {c with lo := fun i => if j ≤ i then max (c.lo i) (b i.succ) else c.lo i}

theorem split_prime {p a : Four} {c : Cell} {b : Fin 5 → ℕ}
    (h : c.contains p a) (hp : ∀ i, (p i).Prime) (ord : StrictMono p)
    (j : Fin 4) (hb : Window b) :
    (c.left j b).contains p a ∨ (c.right j b).contains p a := by
  obtain ⟨hl,hu,hm,hf⟩ := h
  rcases hb.cut hp ord j with small|large
  · left
    refine ⟨hl,?_,hm,hf⟩
    intro i
    simp only [Cell.left]
    split
    · rename_i h
      have := small i h
      have := hu i
      split <;> omega
    · exact hu i
  · right
    refine ⟨?_,hu,hm,hf⟩
    intro i
    simp only [Cell.right]
    split
    · exact max_le (hl i) (large i (by assumption))
    · exact hl i

def Cell.stop (c : Cell) (j : Fin 4) : Cell :=
  {c with fixed := fun i => if i = j then true else c.fixed i}

def Cell.more (c : Cell) (j : Fin 4) : Cell :=
  {c with m := fun i => if i = j then c.m i + 1 else c.m i}

theorem split_power {p a : Four} {c : Cell} (j : Fin 4) (h : c.contains p a) :
    (c.stop j).contains p a ∨ (c.more j).contains p a := by
  obtain ⟨hl,hu,hm,hf⟩ := h
  by_cases e : c.m j = a j
  · left
    refine ⟨hl,hu,hm,?_⟩
    intro i
    by_cases ij : i = j
    · subst i; exact .inr e
    · simpa only [Cell.stop,if_neg ij] using hf i
  · right
    refine ⟨hl,hu,?_,?_⟩
    · intro i
      by_cases ij : i = j
      · subst i
        simp only [Cell.more,if_true]
        exact (show c.m j + 1 ≤ a j from Nat.lt_of_le_of_ne (hm j) e)
      · simpa only [Cell.more,if_neg ij] using hm i
    · intro i
      by_cases ij : i = j
      · subst i
        exact .inl ((hf j).resolve_right e)
      · simpa only [Cell.more,if_neg ij] using hf i

def Cell.corner (c : Cell) : Four := fun i => if c.hi i = 0 then 0 else c.m i

def Cell.test (c : Cell) : Bool :=
  decide (1 < c.lo 0) && decide (1 < c.lo 1) &&
  decide (1 < c.lo 2) && decide (1 < c.lo 3) &&
  check (10^24) c.lo c.hi c.m c.corner c.fixed

def Cell.safe (c : Cell) : Prop :=
  ∀ p a : Four, (∀ i, (p i).Prime) → StrictMono p → c.contains p a →
    ∀ z : ℤ, shifted p a ≠ z

theorem leaf {c : Cell} (h : c.test = true) : c.safe := by
  simp only [Cell.test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,ok⟩ := h
  intro p a _ _ mem
  obtain ⟨hl,hu,hm,hf⟩ := mem
  apply check_sound (by decide : 0 < 10^24) _ hl _ _ hm hf ok
  · intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro j
    rcases hu j with e|e
    · exact .inr (by simp [Cell.corner,e])
    · exact .inl e
  · intro j
    simp only [Cell.corner]
    split <;> omega

theorem join_prime {c : Cell} {b : Fin 5 → ℕ} (j : Fin 4) (hb : Window b)
    (l : (c.left j b).safe) (r : (c.right j b).safe) : c.safe := by
  intro p a hp ord mem
  rcases split_prime mem hp ord j hb with h|h
  · exact l p a hp ord h
  · exact r p a hp ord h

theorem join_power {c : Cell} (j : Fin 4)
    (l : (c.stop j).safe) (r : (c.more j).safe) : c.safe := by
  intro p a hp ord mem
  rcases split_power j mem with h|h
  · exact l p a hp ord h
  · exact r p a hp ord h

def root : Cell := ⟨![2,3,5,7], fun _ => 0, fun _ => 1, fun _ => false⟩

theorem finish (h : root.safe) (p a : Four) (hp : ∀ i, (p i).Prime)
    (ord : StrictMono p) (pos : ∀ i, 0 < a i) :
    ∀ z : ℤ, (∑ d ∈ (value p a).divisors, 1 / ((d : ℚ)+1)) ≠ z := by
  rw [← divisors hp ord.injective a]
  apply h p a hp ord
  refine ⟨?_,fun _ => .inl rfl,pos,fun _ => .inl rfl⟩
  have h0 := (hp 0).two_le
  have h01 : p 0 < p 1 := ord (by decide)
  have h12 : p 1 < p 2 := ord (by decide)
  have h23 : p 2 < p 3 := ord (by decide)
  have n4 : p 2 ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp 2)
  have n6 : p 3 ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp 3)
  intro j
  fin_cases j
  · exact h0
  · exact (show 3 ≤ p 1 by omega)
  · exact (show 5 ≤ p 2 by omega)
  · exact (show 7 ≤ p 3 by omega)

/-- Each ten-bit digit witnesses a proper divisor, starting at the
rightmost interior point of the gap. -/
def compositeRun (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, code =>
      let d := code % 1024
      decide (1 < d) && decide (d < x+n+1) && decide ((x+n+1)%d = 0) &&
        compositeRun x n (code/1024)

theorem run_sound {x n code : ℕ} (h : compositeRun x n code = true)
    (q : ℕ) (hq : q.Prime) (lo : x < q) : x+n < q := by
  induction n generalizing code with
  | zero => exact lo
  | succ n ih =>
    simp only [compositeRun, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨big,lt⟩,dvd⟩,rest⟩ := h
    have := ih rest
    by_contra! hle
    have e : x+n+1 = q := by omega
    rw [e] at dvd lt
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero dvd) with a|a <;> omega

theorem window_of_runs {b : Fin 5 → ℕ} (codes : Fin 4 → ℕ)
    (ok : ∀ i : Fin 4, compositeRun (b i.castSucc) (b i.succ - b i.castSucc - 1)
      (codes i) = true) : Window b := by
  intro i q hq
  by_cases h : q ≤ b i.castSucc
  · exact .inl h
  · have := run_sound (ok i) q hq (by omega)
    exact .inr (by omega)

#print axioms finish
#print axioms leaf
#print axioms join_prime
#print axioms join_power
#print axioms window_of_runs

inductive Plan where
  | done
  | power (i : Fin 4) (l r : Plan)
  | prime (i : Fin 4) (b : Fin 5 → ℕ) (codes : Four) (l r : Plan)

def testRuns (b : Fin 5 → ℕ) (codes : Four) : Bool :=
  let f := fun i : Fin 4 => compositeRun (b i.castSucc) (b i.succ - b i.castSucc - 1)
    (codes i)
  f 0 && f 1 && f 2 && f 3

theorem testRuns_sound {b : Fin 5 → ℕ} {codes : Four} (h : testRuns b codes = true) :
    Window b := by
  apply window_of_runs codes
  simp only [testRuns, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d

def Plan.checkTree : Plan → Cell → Bool
  | .done, c => c.test
  | .power i l r, c => l.checkTree (c.stop i) && r.checkTree (c.more i)
  | .prime i b codes l r, c =>
      testRuns b codes && l.checkTree (c.left i b) && r.checkTree (c.right i b)

theorem Plan.sound {plan : Plan} {c : Cell} (h : plan.checkTree c = true) : c.safe := by
  induction plan generalizing c with
  | done => exact leaf h
  | power i l r hl hr =>
    simp only [checkTree, Bool.and_eq_true] at h
    exact join_power i (hl h.1) (hr h.2)
  | prime i b codes l r hl hr =>
    simp only [checkTree, Bool.and_eq_true] at h
    exact join_prime i (testRuns_sound h.1.1) (hl h.1.2) (hr h.2)

#print axioms Plan.sound
end ShiftedBoxes
namespace ShiftedBoxes

def Cell.norm (c : Cell) : Cell :=
  ⟨![c.lo 0,c.lo 1,c.lo 2,c.lo 3], ![c.hi 0,c.hi 1,c.hi 2,c.hi 3],
    ![c.m 0,c.m 1,c.m 2,c.m 3], ![c.fixed 0,c.fixed 1,c.fixed 2,c.fixed 3]⟩

theorem normalize {c : Cell} (ok : c.norm.safe) : c.safe := by
  have e : c.norm = c := by
    cases c
    unfold Cell.norm
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  rw [e] at ok
  exact ok

def factor (x : ℕ) :=
  if x%2 = 0 then 2 else if x%3 = 0 then 3 else if x%5 = 0 then 5 else
  if x%7 = 0 then 7 else (x.minFac)

def digits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => factor (x+n+1) + 1024 * digits x n

def unpack (code : ℕ) : Fin 5 → ℕ :=
  let v := code % 1048576
  let w := v + code / 1048576 % 128
  let x := w + code / 134217728 % 128
  let y := x + code / 17179869184 % 128
  let z := y + code / 2199023255552 % 128
  ![v,w,x,y,z]

def autoCodes (b : Fin 5 → ℕ) : Four := fun i =>
  digits (b i.castSucc) (b i.succ - b i.castSucc - 1)

def decode : ℕ → ℕ → Plan
  | 0, _ => .done
  | d+1, t =>
    if t % 2 = 0 then .done else
    let j : Fin 4 := ⟨t / 2 % 4, Nat.mod_lt _ (by decide)⟩
    let bits := t / 16 % 65536
    let data := t / 1048576
    let parts := if t / 8 % 2 = 0 then data else data / 281474976710656
    let l := decode d (parts % 2^bits)
    let r := decode d (parts / 2^bits)
    if t / 8 % 2 = 0 then .power j l r else
      .prime j (unpack data) (autoCodes (unpack data)) l r


theorem powerPair {c : Cell} (j : Fin 4)
    (l : (c.stop j).norm.safe) (r : (c.more j).norm.safe) : c.safe :=
  join_power j (normalize l) (normalize r)

theorem primePair {c : Cell} (j : Fin 4) (v : ℕ)
    (gap : testRuns (unpack v) (autoCodes (unpack v)) = true)
    (l : (c.left j (unpack v)).norm.safe) (r : (c.right j (unpack v)).norm.safe) : c.safe :=
  join_prime j (testRuns_sound gap) (normalize l) (normalize r)

theorem unpacked {c : Cell} (t : ℕ) (h : (decode 80 t).checkTree c = true) :
    c.safe := Plan.sound h

end ShiftedBoxes
