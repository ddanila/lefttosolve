import OMAReductions.R_mo_315770_R1_H2_R3_H2_R1_H2_R1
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
namespace ShiftedBoxes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1 : (Cell.mk ![2,3,5,7] ![2,3,5,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x280002800bb8000280002802998000280003800018208203000298051f8000280001e0004e000060054bc000d400014000140001c00014019cc2080c100013c02e7c0000c2020820001640883c0001470404100019c09e3c0000c5020c10001fc0b43c000142021408002cc0ca3c0000e80003800028608181000238000780379f000330c10302000470017f00003006f5c3020818000f40003c0119420604100010c016bf8000282081810001d800bf86041030001e802df80002840c082000218059f807b980002d0c083060002f0000f004730c18202000290000fc3040410000940003c0000c3060808000a4016bc027942060418000d40547c0000c40608180012411b3c0000c00016081810000e80007801fa840c0830000b80007800028055986041820000980007800018000284041030000f8095fd00033c0000c0000c00a9c0000c0000c0000c01e9420208080002c0297f0000300165041010400007002afc00094202080800014005bf80019800ba8208081000018015f80001d0003700005002b3080810100002003ff (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t2 : (Cell.mk ![2,3,7,11] ![2,3,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x500033c000140000c00a9c0000c000140000c2020808000140247e8001b800b9f00003000030000700003005350000304101020000300a6f0000304101020000301d3d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t3 : (Cell.mk ![2,3,5,7] ![2,3,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8830722244610 (by decide +kernel) t1 t2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t4 : (Cell.mk ![2,3,5,11] ![2,3,5,11] ![3,2,1,1] ![false,false,false,false]).safe := unpacked 0x28001bd000070017300421e0006a002e3c0001c005c40000400004014d6000020000200002007aa0000200002000020000a0142e000020000202de700013000010000700003000010000100003008d500001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t5 : (Cell.mk ![2,3,5,13] ![2,3,5,0] ![3,2,1,1] ![false,false,false,false]).safe := unpacked 0x1420208180007c000ff0000500167002a1a000620000a00002007ee0000200ce740000c0000c0001400fdf800028000280003801f9800028000180001800028000380001808f0c000540000c00004000040000c0001420208080002c0993f80019800b8e00042002cfc000c7800188000380000801f98000080542c0005f800188000080000802a280000800038000080000800028066180000800008000180002820808200003810bf80000f0003100175002b3c0009c0059780002800b9802a8d0003700005000050000700533000050000300007000050000300cb100003000050000108082020000501c3f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t6 : (Cell.mk ![2,3,5,11] ![2,3,5,0] ![3,2,1,1] ![false,false,false,false]).safe := primePair 3 4467036520451 (by decide +kernel) t4 t5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t7 : (Cell.mk ![2,3,5,11] ![2,3,5,0] ![3,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t8 : (Cell.mk ![2,3,5,11] ![2,3,5,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 1 t7 t6
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t9 : (Cell.mk ![2,3,5,11] ![2,3,5,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x5c08304000130000f0040508082060001f0054f08082020000b0000f0410104000070000f0808202000050000f0410102000030000f01ab3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t10 : (Cell.mk ![2,3,5,11] ![2,3,5,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t9 t8
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t11 : (Cell.mk ![2,3,5,7] ![2,3,5,7] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x180013800b0c000040000400a5c000040144c023d680019800bbd000070000500007003f300005009210000300001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t12 : (Cell.mk ![2,3,5,7] ![2,3,5,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 3 8830722244610 (by decide +kernel) t11 t10
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t13 : (Cell.mk ![2,3,11,13] ![2,3,11,0] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x10302140034a0001e1810a04003460001e0850214003320001e08508080031a0001e18206040035e0219e2020818003a602a1e1850604004720329e2870410005f203b1e04386203040c002ea0001e04e8a1010a04001660001f810a04003460001e0080a0850214003320001e08508080031a0001e18206040035e01b9e0000a2020818003a60269e18506040047202f1e2870410005f20379f8704040026e0001e2830e08002720081e3820208002660001e085061c0027a0191e0218a38502080022a0001e203040c002ea02c9e0000b42021408002cc000fc100cc4060818001240003c0000f80002840c0830000b800bf80002d0c101040000d0000f0c08304000130047f00fa308082060001f010ef08082020000b0000f0410104000070000f0808202000050000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t14 : (Cell.mk ![2,3,13,17] ![2,3,0,0] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x7000030418202000110000f005b5830404000220001e0000a00a6618202080001a0001f4304041000034000fc011cc3020c100004c05d7c0000c20208180007c0737c304041000034084770002704103020001d0000fa0006e08206040003a002fe00b660000b80012840c0830000b800b7f000050818106000170017f005b300003c101040000d0000f004030c08304000130054f0000308082060001f0266fc20208080002c000bc20208080002c0bc370404100037c0003c0100c20208300034c0003c000140000f0104040017e0001e0082a00aa630602080018200d3e000062810608001ca0303e38502080022a038be00006203040c002ea043be0000b45020c180029c000fc011cc3040c180025c0003c0000f820208000ce0001e008262810608000fe00abf841018200027800178000184041040002c802d78e0808200033804f7800018a041820003f807b7809d2840428100059814d780001e08181000238000780201840c0820002180007f04103020003b0003f0c082060003d0047f081810400043008bf00cf3017b50818106000350000fa0000e0000bc000d41060c10000ac005fc3020c18000bc021bc00016860c101000148001f840c0830001a8092f80b49880c1030002481a8780001d0c101040000d0003f0c08304000130047f008b308082060001f009ff08082020000b0000f0410104000070000f0410104000070a7ad (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t15 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t13 t14
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t16 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![2,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t17 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![2,1,1,1] ![true,false,false,false]).safe := powerPair 1 t16 t15
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t18 : (Cell.mk ![2,3,13,17] ![2,3,13,0] ![3,1,1,1] ![false,true,false,false]).safe := unpacked 0x2081810008680007840c08300083800078a04103000878041f860418300080800078a0418200072800078e140820008a80a7f880c103000ba80c9f80eba80f5884042810005980007d1408306000a70003f0c10306000970000f14083040007f0000f000050808502000b300e3f01271c10302000470000f0818104000430000f008450818106000350000f00dc110182060004900f0fe0000a18202080004a002fe0000a18304040005200dfe103020c0006a0167e203040c0009201efe02763c20604180005c000fc011d43020c100004c0003c027c420208180007c02cfc20208080002c0003c10404100001c0003e80003800028404101000058015ff000350410104000070017f00ca1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t19 : (Cell.mk ![2,3,17,19] ![2,3,0,0] ![3,1,1,1] ![false,true,false,false]).safe := unpacked 0x8000b800008000280000f0003100175a00062103020c0002e0085e0000200003c000141060808000440003c016c43020c100004c01bfc10608080004406cb41040c080007407dbc0000420604180005c093b4000043060808000a40a9bc3040410000940bab7800188000080000f04183040002b0000f004710c083060002f005bf0000500001860808200012800078022af0c10104000250003f00475005b10c182020002900c8f000010818106000350226f00001101820600049027ef00001a103020c0002e0001e008e200003060808000440003c00fd43040410000340003c025c43020c100004c02afc0000420208180007c05cbc30404100003412336080820003080007801fa8404101000328029f804b884041040002c80007c10182000278000784041040002c80207804208e080820003380c3f80002800008a041820003f80f9f800008404281000598125f80000f000310c10302000470017f0000100001c082060003d0000f004010818104000430054f011b5e0000a18206040008e002fe1030208000860001e0000a016620000381060c0005e0001e0080a00a821830404000520001f81060c0005e0001e0000b8202080004a0001e0080a18304040005200a9e01d82103020c0006a0359e00002203040c00092081de000034000dc1040c0800074005fc00016840c0830000b8001f805b086041820000980007f000350c101040000d0017f0c0830400013005bf009f108082060001f01c1f08082020000b0000f08082020000b0952d00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t20 : (Cell.mk ![2,3,13,17] ![2,3,0,0] ![3,1,1,1] ![false,true,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t18 t19
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t21 : (Cell.mk ![2,3,11,13] ![2,3,11,0] ![3,1,1,1] ![false,true,false,false]).safe := unpacked 0x20e0808001ac0003c3041c10001b40103c0211470404100019c0003c5020c10001fc0373c000142021408002cc04d3ee041830001780007860c101000148000780422840c0830001a804c7880c10300024806ff814d884041030000f800078404101000058000782080820000380007d0c101040000d0003f0c08304000130047f08082060001f008bf08082020000b0000f0410104000070000f015710808202000050000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t22 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![3,1,1,1] ![false,true,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t21 t20
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t23 : (Cell.mk ![2,3,59,449] ![2,3,67,887] ![3,5,1,1] ![true,false,false,false]).safe := unpacked 0x1c0000c005d40000c206101000b8c00ffc0000f0c20206002dd0002f1010308002e700ddf00003c20508002bd0000f0c1840a002c50040f008431010306002d70098f00003c10602002930000f1420304002a10040f00843102840a002b30098f000051c10404002f50315f00003a041010019a8000780209802aa8e082020017a80007f042810c0031d0003f00005080850200329005bf140860a003130000f1828704003010000f1408202003350127f00005a3820808005ea0007e038c6181060c0005e050fb800018000380001800018c041030012f80007800018a1808200132805578000180812e041830011680007860c2830010e800078a0c083001198042780641806e2860c0830012880787d0c283120020b0000f0c185060021d0047f141810600233008bf000050c181060025100e3f012730c083060002f0000db040c080039e0001e20604040039a0001e3020208003920001e0190a2020818003a601b9e02466181060c0005e0001a28312040041202f7e301060c0050e0b11f810104001c90000f00005101040c001d30055f0c083060002f0099d14189020020900ddf1808306002870121f016530818106000350d7dd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t24 : (Cell.mk ![2,3,59,907] ![2,3,67,0] ![3,5,1,1] ![true,false,false,false]).safe := unpacked 0x380001800018015a800018c08082002888029f80001f0818106005030003f00475005b30c08304004ff0000fe1011214009c20007e008ea1820224009d600b7e1810608009fe013fe01c66101040c00a160355e0000743020c1801304000fc60604180131c011fc50c0c0801334022fc033cc112143001354038fc3060830012c40003c0000c0001684241810021280007920c0850020d800078404109002168045f86042810020c80007808998418184001eb80007f00033000030c18208003a10000f000038205080038f0000f004030c1040a003970054f00003850202003710000f1010a04003730040f0084310284040038b0098f1c18304003a9020bf000030830308003d70263f02a750c20306004490426f00003441810c0051b08bef0c083060002f0902d1828602006fb0946f00003081810600035099ed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t25 : (Cell.mk ![2,3,59,449] ![2,3,67,0] ![3,5,1,1] ![true,false,false,false]).safe := primePair 3 44049457218413 (by decide +kernel) t23 t24
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t26 : (Cell.mk ![2,3,59,449] ![2,3,67,0] ![3,4,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t27 : (Cell.mk ![2,3,59,449] ![2,3,67,0] ![3,4,1,1] ![true,false,false,false]).safe := powerPair 1 t26 t25
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t28 : (Cell.mk ![2,3,59,223] ![2,3,67,443] ![3,4,1,1] ![true,false,false,false]).safe := unpacked 0x50003300005000030000700003000038085060014b0000f004030c1010a001510054f00003a0c3820009c800078020982141870009e802af80002880c101000ad80ea780001880c103000ba8116780001d080820006140003c4041018005fc0003c10a1010006340217c032543020c18000bc03777080c10005740003c3061018005840103c00016830e08002720001e085061c0027a0083e010aa2030404002b60133e181060c0005e0001a203040c002ea0373e063c6103020c0006a0665b8001380001800018000180292c04107000928000782083850008d8000780421804c28e080820009980567c1c2810008c8000782083850008d80207800028e0808200099804c7806e1d0208180043c0003c010540154c70a04100045401a7c0000e0c101000718000786080820006f8000780002c1060c000c70000f0830602000c50000f00835080820c000d30097f1408304000e50172f01b6308181060010701caf0818106000350000d0c38202001370559f00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t29 : (Cell.mk ![2,3,59,223] ![2,3,67,0] ![3,4,1,1] ![true,false,false,false]).safe := primePair 3 13263666413999 (by decide +kernel) t28 t27
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t30 : (Cell.mk ![2,3,47,223] ![2,3,53,0] ![3,4,1,1] ![true,false,false,false]).safe := unpacked 0x38001a8c0c28300918800078a0c18100914800078220483008fa80007800028c181850091b807bf8c041820095a809df9004281009c880bffe0230100469c0003cc040410046840003c2061c280460c0003c032543060818045640003c5021478043240003c80c0c0803fec0003c80618080470c06a7c90404180557c0ec3c6021438071cc0fd3c00016900c184007138001fe0c1840036280007860c2050035d8000788140860035680007920c18300366806478a0410c00342800078e082020030f8000780ca2a20c0860028d800078c143010037d80f67836199408082001b680007860c1010001480006c0c143001bf40003c808182801c240107c00014710103001c4c0267c104041001d2c0377c1120c1801db40487c70a042801f840597c40404400232c06a7c502141802a6407b7c000148060c200389c0917e8c041030037880007920c18300366800078a0410c00342800078e082020030f8000780002e06101800f440003c4060c1000f1c0003c7060c1000ea40003c20c0c2000f5c0327c3080c18011240437c0545510604300146c0597c60a180801bec0b43ca04041000db40003c3060808000a4178741894e8001b8a0c3820009c800bf82141870009e802df80002880c101000ad8059f880c103000ba807bfd1c28104001150000f0818106001070000f0c3820200137008bf0c18202000290000d024e30c10302001af0262f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t31 : (Cell.mk ![2,3,47,223] ![2,3,67,0] ![3,4,1,1] ![true,false,false,false]).safe := primePair 2 4501935226923 (by decide +kernel) t30 t29
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t32 : (Cell.mk ![2,3,47,107] ![2,3,67,211] ![3,4,1,1] ![true,false,false,false]).safe := unpacked 0xe085020c0015a0001e1010a0400166008fe0116a30104040017e013fe181060c0005e01c7b83040c0013a0001e0080a181060c0005e0001a182060c0012e0001e281060c0014e01b9e103020c0006a048fa051674083040007f0000f0818106000350000d0c107040006d0000f00c930c1810a0008b00ddf04183040002b0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t33 : (Cell.mk ![2,3,47,107] ![2,3,67,0] ![3,4,1,1] ![true,false,false,false]).safe := primePair 3 26594710126785 (by decide +kernel) t32 t31
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t34 : (Cell.mk ![2,3,71,107] ![2,3,89,211] ![3,4,1,1] ![true,false,false,false]).safe := unpacked 0x280001860c1030004e800bf80001f000350818302000950000f005b3e0000a10306040012a002fe00b66182060c0012e01bde203040c000920323a00006281060c0014e03d3fc0000c1040428002d4005fc0000c00016140830005680007801f9f000030428106000ad0017f00003006f50808502000b300d6f000031808202000bf01b1f00003e0830608001460001e0000a183040c0013a0001e013e6182060c0012e0001e00006281060c0014e0217f6140830005680007801fa8404281000598029f86041030001e804d68c041010005f806f780911f0418304000a30003f004750c182060009d0000f0c082060003d0000d0c10306000970000f012731408306000a7013bf08181040004302b5d0c10302000470651d00003e00006085020c001060001e00b6b0a04180020c0003c00014014cc302140800224035bc0000c406081800124000345020c10001fc0003f820c10700038800078023a880c10300024802de8a041820003f804ff80719f0428106000830000f004750c0850200089005bf14083040007f0000f00e330818104000430000d0c1030200047013bde0000a1070404000d6002fe203040c000920001a013e63820208000ce0001e18206040008e0001a1820e08000da0277f420e0808001ac000fc3020818000f4011f420604100010c022f780002f000350410104000610017f0808202000650072f0818104000430000d1c101040006700faf0c1030200047020dd0c107040006d0251f029530c1810a0008b0854f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t35 : (Cell.mk ![2,3,71,223] ![2,3,89,0] ![3,4,1,1] ![true,false,false,false]).safe := unpacked 0x28001b820c1830007d80007802d98604183000808037f8000180002f0c28106000e90003f004730c18502000ef005bf009f50c1830a000f100b3f0c082060003d01d2d00003830404001c60001e1820208001be0001e01067820208001be0001e0000600a8bc10418300031c0003c20c1808003140003c022cc027d420208300034c02cfc3020818000f4000378418301000628001f80002840410600069802dff0c10104000df0003f00475080820c000d30000f0c082060003d009fd018231408304000e503d0f000030818104000430652d0818106001070696f0c382020013706daf0c1030200047071ed000030c10302001af0776f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t36 : (Cell.mk ![2,3,71,107] ![2,3,89,0] ![3,4,1,1] ![true,false,false,false]).safe := primePair 3 26594710126785 (by decide +kernel) t34 t35
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t37 : (Cell.mk ![2,3,47,107] ![2,3,89,0] ![3,4,1,1] ![true,false,false,false]).safe := primePair 2 4467573391419 (by decide +kernel) t33 t36
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t38 : (Cell.mk ![2,3,47,107] ![2,3,89,0] ![3,3,1,1] ![true,true,false,false]).safe := unpacked 0x380002c10104000610000f003f50808202000650053f1c101040006700aef0c182020002900f2d0c107040006d0136f0c1810a0008b017af04183040002b01bed1830104000c10202f04103020003b0246d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t39 : (Cell.mk ![2,3,47,107] ![2,3,89,0] ![3,3,1,1] ![true,false,false,false]).safe := powerPair 1 t38 t37
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t40 : (Cell.mk ![2,3,47,53] ![2,3,89,103] ![3,3,1,1] ![true,false,false,false]).safe := unpacked 0xa082080c000a60007e10406080009e0001e203040c000920117a203040c000920001e18206040008e0001a18206040008e0001e033660820604000760001b830404000520001bc000143040c080011c0003c3060808000a400034406081800124027fc1060c10000ac048f780002f0003504103020003b0017f0c083060002f0000d08181060003500b6d0818106000350000f04183040002b0000d0c082060003d0182f04103020003b032dd03713 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t41 : (Cell.mk ![2,3,47,53] ![2,3,89,0] ![3,3,1,1] ![true,false,false,false]).safe := primePair 3 8830998020185 (by decide +kernel) t40 t39
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t42 : (Cell.mk ![2,3,97,101] ![2,3,0,0] ![3,3,1,1] ![true,false,false,false]).safe := unpacked 0x1800018000180153800028000184041040002c80336841c10100035805578000186083820003680817d0003308382020006b0000fe0000a1070404000d6002fe00b661820e08000da0195e082080c000a6021da083041c000e20531e000060820208000c205e1a1070404000d60669bc00014202080800194005f42020808001940003c027cc104041000184000378000284041010003280007820820300029802def000350808208000590017d0808208000590000f0410406000530000d04101040006100e3f04101040006101c6d020a31c10104000670315f0000304281060008306e5f0428106000830729d1808202000bf076df041010a000b507b1d00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t43 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![3,3,1,1] ![true,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t41 t42
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t44 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![3,2,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t45 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![3,2,1,1] ![true,false,false,false]).safe := powerPair 1 t44 t43
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t46 : (Cell.mk ![2,3,23,29] ![2,3,43,0] ![3,2,1,1] ![true,false,false,false]).safe := unpacked 0x5c1830a000f10000f0418306000fb0040f0084514082060010f0098f1c101040013300dff0c103060016f0123f04103020001d0167d1818208001eb01abf8206040003a0001b83040c0013a0001e0000b830214001160001e0080a182060c0012e00a9e101040c0003e01d9b01040c0003e0001b43041c10001b40003c20208180007c000345020c10001fc022fc302140800224043fc1040c0800074000345020c180029c0b1fc30a0418003a40d2bc15f4c70404100019c0003c20604180005c000343060808000a40003f020818000f40003c010141040c08000ec0003c3040c080011c0263c1060808000440373470404100019c0483c20604180005c0593684041030000f8001fd08082060001f0000f0c08304000130047d0c101040002500d2f0418202000110000d04103020001d0000f081810600017019ed0c182020002901e2f03ce3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t47 : (Cell.mk ![2,3,23,29] ![2,3,0,0] ![3,2,1,1] ![true,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t46 t45
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t48 : (Cell.mk ![2,3,19,23] ![2,3,19,0] ![3,2,1,1] ![true,false,false,false]).safe := unpacked 0x40c0808007340003c0001603040c003620001e10406080036e0083e010aa3020208003920133e18206040035e0001e2020818003a602ede1850604004720375e2870410005f203fde0000b808202000bf0000f1830104000c10041f1408304000e50085f1c281040011500c9f010d51018206001750121f0808502000b30000f1018206000490000f0443308082060001f0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t49 : (Cell.mk ![2,3,19,23] ![2,3,0,0] ![3,2,1,1] ![true,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t48 t47
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t50 : (Cell.mk ![2,3,17,19] ![2,3,17,0] ![3,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t51 : (Cell.mk ![2,3,17,19] ![2,3,0,0] ![3,2,1,1] ![true,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t50 t49
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t52 : (Cell.mk ![2,3,97,211] ![2,3,139,0] ![5,2,1,1] ![true,true,false,false]).safe := unpacked 0x614385003f6800078c0c287003fb8020782080860040a80427821828100413806478a1c281003f580007800028a041820003f80b26f0c388080071f0003f1c4040c007130000f081871000727008bf18281040075100cff01135202060a007090000f14083040007f016bd20089060077301aff24205020085d039bf2008616009fd03dff080820800d790423fc107040006d0000de0831024033b60007e3010620033da008fe0116a18812180339e0001e186020c033fa01c7e48608240336a0001e38506040345a02d7e78508080328a0001e383040c02f2a0001e0000b808304012b50000f0418202012b30000f1c10602012bf0085f181851e012df00c9f1c1010a0135d010df3020904012790000f019551478406010bb0000f10284040142f01edf0c107040006d0000d3c1820801af304c0f080820800d790000f041820e000710588de0000a082180400d06002fe10c020800cfe0001e281043000d0a013fe601040c00cf20001e0000b018206006070000f004150c10106006410055f14083040007f0000d1818202005cf0000f0c08304004ff0000f041820e000710000d140860a006a302e4f080820e003470000f08382020006b0000d1408508001910000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t53 : (Cell.mk ![2,3,149,211] ![2,3,193,0] ![5,2,1,1] ![true,true,false,false]).safe := unpacked 0x510284040038b0003f0c08502000890047da04041000db40003c01094202083800d7c0003c302140800224026b4214080800dc4037bc7060c1000ea406b7c30604280022c07c7490604280106c08d7c3020c10013fc09e7c2060c08002540af74502182801a8c0c07c3060818002740d1778808206000e980007f101040c001d30003f004750820604001cf0000f0820208001df00e6f0418304000a3012adc10302001af0000f004051408306000a70054da1810a04003460001e281060c0014e0001a10302140034a0117e203040c0036202cfe0830608001460001a30202080039203dfe085020c0015a0743a4810c0c003ee07cbe1010a18004d60853f4502080800cd40003c3021408002240003460a1c1000c040003c30604280022c033f605080c0054a0001e2840a10005560083e0000a2050814005660133f01820c002950000f0c10602002930000f008551808306002870000f1420304002a100ddf0c1810a0008b0000d0c20206002dd0242f0818302000950399de1830a0c004760007e008ea181060c0049600b7e082060c004b2013fe182060c0012e01c7bc30a0c480082c000fc00017120430007f40003c010145062408008240153c30614180087403cfc3040c180025c0003430a0c08008e405efc2060c0800254000349021818007dc0003c2021430009ac0dbbc3060818002741e3f4202083800d1c3103e880c103000ba8001f8404281000598023ed0818308001670000f0808502000b30000d0c18406001610000f0c103060016f00cff08203040017b019ef0428106000ad0000d0c203040015d0000f0c182060009d0000d080820e001250000f14085080019102f2f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t54 : (Cell.mk ![2,3,97,211] ![2,3,193,0] ![5,2,1,1] ![true,true,false,false]).safe := primePair 2 4570119929987 (by decide +kernel) t52 t53
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t55 : (Cell.mk ![2,3,97,101] ![2,3,193,199] ![5,2,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t56 : (Cell.mk ![2,3,97,101] ![2,3,193,0] ![5,2,1,1] ![true,true,false,false]).safe := primePair 3 26423177773247 (by decide +kernel) t55 t54
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t57 : (Cell.mk ![2,3,197,199] ![2,3,0,0] ![5,2,1,1] ![true,true,false,false]).safe := unpacked 0x143080c1000574000fc6020808002fc011f78001a8608085000a8800078c041010005f80006880c101000ad804ff860c203000b080b778c180820006080d96e0c041000304000347040410004cc0003c20214180052c0217c20c1808003140aff430a0418003a40c0f780002860c28100077800be860c18500078802df86140830007480006860c28100077800078604183000808093f860c1850007880b5ef000050818106001070017f0418202000e30000d14082060010f009ff80820c000d30000d041060c000c70000d14082060010f0000f0c10104000df00c8d0c08306001010000f0830602000c50000d1408304000e50277d1408304000e50000f1c281040011504aef0838502001190839d08203040017b087df08203040017b08c1d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t58 : (Cell.mk ![2,3,97,101] ![2,3,0,0] ![5,2,1,1] ![true,true,false,false]).safe := primePair 2 4467044909237 (by decide +kernel) t56 t57
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t59 : (Cell.mk ![2,3,97,101] ![2,3,0,0] ![6,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t60 : (Cell.mk ![2,3,97,101] ![2,3,0,0] ![5,2,1,1] ![false,true,false,false]).safe := powerPair 0 t58 t59
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t61 : (Cell.mk ![2,3,47,53] ![2,3,89,0] ![5,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t62 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![5,2,1,1] ![false,true,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t61 t60
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t63 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![4,2,1,1] ![true,true,false,false]).safe := unpacked 0x38208082000308001f8000286041030001e802de840410100032804ff840c082000218071e8e08082000338093f86081810002380b5e86083820003680d7f860c0850004580f9f8c1808200060811bff000050808208001c10000f0820304001b70000f1810104001c9009ff101040c001d300e3f00005141890200209013bf180830600287017ff28101040036d01c3f0c18202000290207db82060c002de0001e183080c002c20001e2030404002b60001e0190a203040c002ea01b9e18704040026e0001e18304040005202cfa18206040035e0357e0830608000560875b4302140800224000fc3020c18000bc011f7820c107000388001f8023a860418300017800068a041820003f804ff840c0830001a80b76f0404100019c0003c2060418000d4000343041c10001b40217c30604280022c09efe8c041010005f800078a041830005380007860c1010001480006860c0850004580007820c182000158089e8c1808200060820b782081810001d846c6d0410406000530003f0c082060003d0000d08203040004f0000f08181040004300cfd1018206000490000f0c10302000470157d0c10302000470000f04103020003b0000d0808208000590223f08203040004f0dfed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t64 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![4,2,1,1] ![false,true,false,false]).safe := powerPair 0 t63 t62
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t65 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![4,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t66 : (Cell.mk ![2,3,47,53] ![2,3,0,0] ![4,2,1,1] ![false,false,false,false]).safe := powerPair 1 t64 t65
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t67 : (Cell.mk ![2,3,23,29] ![2,3,43,0] ![4,2,1,1] ![false,false,false,false]).safe := unpacked 0x51418406018b30003f1018306018a70000f0418506018c1008bf0c6040a018eb00cff0410908019790113f00005282810a01a7d016bf200850c01c8d01affb408304016e10000f0830308016b50000f2818802016f70085f00c9510482140176300ddf3c18104016690000f30101040146b0000f18283020187d01acf3c08508020b103e3f3048104010390000f0000580820e005810000f1c289080055d0000f10183220052f0000f10182020059300c8f1810104005110000f08203040060d0150f0194514082020082101a8f08082060001f0000d141810a003fd0000f04103020001d0000d1818208001eb0000f0c28106000e90000f1c10104000670000f0818106000170000d084710c18202000290000f089f3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t68 : (Cell.mk ![2,3,23,29] ![2,3,0,0] ![4,2,1,1] ![false,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t67 t66
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t69 : (Cell.mk ![2,3,19,23] ![2,3,19,0] ![4,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t70 : (Cell.mk ![2,3,19,23] ![2,3,0,0] ![4,2,1,1] ![false,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t69 t68
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t71 : (Cell.mk ![2,3,17,19] ![2,3,17,0] ![4,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t72 : (Cell.mk ![2,3,17,19] ![2,3,0,0] ![4,2,1,1] ![false,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t71 t70
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t73 : (Cell.mk ![2,3,17,19] ![2,3,0,0] ![3,2,1,1] ![false,false,false,false]).safe := powerPair 0 t51 t72
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t74 : (Cell.mk ![2,3,13,17] ![2,3,13,0] ![3,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t75 : (Cell.mk ![2,3,13,17] ![2,3,0,0] ![3,2,1,1] ![false,false,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t74 t73
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t76 : (Cell.mk ![2,3,11,13] ![2,3,11,0] ![3,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t77 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![3,2,1,1] ![false,false,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t76 t75
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t78 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 1 t22 t77
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t79 : (Cell.mk ![2,3,11,13] ![2,3,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t17 t78
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t80 : (Cell.mk ![2,3,7,11] ![2,3,7,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x5020c180029c0003c3040c180025c0003c5020c10001fc0003c2021408002cc0327c043544060818001240003c20208180007c0003c20208080002c0003c10404100001c0003c08c442020808000140003c10404080000c0003c0b34f8001a800028404101000058015fd0410104000070003f0808202000050000f0410102000030000f013e301521 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t81 : (Cell.mk ![2,3,7,11] ![2,3,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 4467036520451 (by decide +kernel) t80 t79
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t82 : (Cell.mk ![2,3,5,7] ![2,3,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 8830722244610 (by decide +kernel) t12 t81
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t83 : (Cell.mk ![2,3,5,7] ![2,3,0,0] ![1,1,1,1] ![false,false,false,false]).safe := powerPair 0 t3 t82
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t84 : (Cell.mk ![2,11,71,107] ![2,11,89,211] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x28c041010005f8000780001880c1030002480006f0418304000a30000f004750c182060009d0000f0c10306000970000f00e331018206000490000d1408306000a7013bf0c10302000470000d0c1810a0008b0000f00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t85 : (Cell.mk ![2,11,71,223] ![2,11,89,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0xc283120020b0000f0c185060021d0040f000031418106002330098f000050c181060025100f0f0c082060003d0134da0000e1890218003fa002fe00b664810c0c003ee0001fc000cc20808200077c0003c30410100079c016fc0000c6060820007ac02cfc9021818007dc03dfc04ed43020818000f4080b68001b800018208203000dd8015f8404104000e08037f80001e10406080036e0005e0000a3020208003920243f040c080039e0001e20604040039a0001e010863020208003920001e01b8a181040c0007a01e1a2020818003a60533e2831204004120a47e00006301060c0050e0de7e1030208000860e6fa5020208006da0ef7e18206040008e0f7fb4000dc005cc30a0418003a40003f0c28106000e90002f004650c18502000ef00c9f0c1830a000f1010df000031018206000490165dc406081800124000b45020c1000394011bc20604180041c08cfc30e0808004dc09dfe810a10003220001e0000608502140033200abe0132b420208001850000f0041310104060017f0000f0099504284040018d00adf0c082060003d0000d1018206001750000fa181040c0007a0007b418704001390000f042830e0013d0041f000050c082060003d0000d10182020015b00ddf1018206001750168f01ac308181040004303e6da0000a002e60056e1070a04002320001e000060820e1400236012fe0000a38202080026601dff8a041030008780007802328e140820008a802d780001d1c10104001330000f0c082060003d0000d1c28104001150000f00cf308181040004300e3dc28106000e90000f000050c18502000ef0054f0c1830a000f10098f00dc31408304000e50000f0818104000430000d0818106001070178f0c382020013704c8f0c10302000470936d0c10302001af0c35f00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t86 : (Cell.mk ![2,11,71,107] ![2,11,89,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 3 26594710126785 (by decide +kernel) t84 t85
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t87 : (Cell.mk ![2,11,47,107] ![2,11,67,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x14000cc506042800ff40003c502141801024016fc302140800fec0003c0000c30214080106403dfe0306080078e0001e008263830608007520001e1060610007ae0133e0000a184060c008920459e883021800a3604e1e000063050c0400df60591f8518240207e0001e0000b8202200201e0001e38304040203e0081e0108a6090208020720131e2810a04020f20261e2810a3c0219202e9e406060401ff60001e4030c040238603f9e482020c02abe0481e0000a3010a1c038e60531f716044001e340003cb02200801e2c0003c4062c0801e740213c1120c1801db40003c70a042801f840433c40404400232c0543c06514502141802a6406a3c8060c200389c07bfc3020c18000bc00034154cc60a180801bec0003c2060418000d416af70000708385020033b0000f00003041070a0033d006ef1c28104003370000f1c101040035500f6f00003e0860a1c0060a0007e2810c1400626008fe3050e08006020001e019e628104040066a01c7e04eaa3820808005ea0001e00007850604004720001e1830a0c004760081e283020c004660001e0000a183020c004a201b9fc10c0c10007cc000fc6060820007ac0003c9021818007dc022fc033d440410300074c0003c506240800824049fc0a2cc6020c1800a1c0a7fc2060418000d400034a04041000db41823c3040c08006bc0003c1060c10000ac00036830e08002720001e085061c0027a0083e2030404002b6010be0000a203040c002ea01bbf470a0410004540003c20604180041c0003c30e0808004dc022fc3060808000a407c343040c08006bc08d3c1060c10000ac09e340af0e0c1070003880007800028604183000178029e8a041820003f804bf840c0830001a806dec10104000610000f000050808202000650053f1c10104000670097f8382020006b0000f000050c083060002f0000d1c10104000670000f08181060003500dcd0c107040006d01fbf0c1810a0008b035efc182060009d0000f004050c10306000970000f1408306000a70098f0c18202000290000d0c1810a0008b0000f04183040002b0164d054a31830104000c1055ef (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t88 : (Cell.mk ![2,11,47,107] ![2,11,89,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 4467573391419 (by decide +kernel) t87 t86
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t89 : (Cell.mk ![2,11,47,53] ![2,11,89,103] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x7000350c082060003d0017d08203040004f005bf081810400043009fd818104000430000d1018206000490040f0c10302000470167d0c10302000470000f01ef304103020003b0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t90 : (Cell.mk ![2,11,47,53] ![2,11,89,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 3 8830998020185 (by decide +kernel) t89 t88
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t91 : (Cell.mk ![2,11,97,101] ![2,11,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x1060c100028c0003c0000c000145020c180029c019fc10410180014c02af40000c104041000184040f780001800ba8404101000328015e8604281000448037f8e08082000338059e80001860c085000458085fe0004e000060000bc000cc005d42060c080025400afc20208200016402b743040c180025c03c7c10410180014c000340000e860428100044800078208203000298023e80459860c08500045804ff82080820003081386860c1030004e8201f841c1010003582c76f000330017514083040007f002bfe000060000a1010404000ca0001a2810608000fe0001e3820208000ce0167a00007c00014202080800194005f470404100019c016f78001a841c10100035800bf8e080820003380006860838200036804ff80c11820c1070003880cb7f000050808208000590017d14083040007f0000f0410406000530000d00e33041820e000710000f041010400061013bd08382020006b04d3d1c10104000670000f042810600083055bf0428106000830b71d000031808202000bf0bc9f041010a000b50c0dd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t92 : (Cell.mk ![2,11,47,53] ![2,11,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t90 t91
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t93 : (Cell.mk ![2,11,23,29] ![2,11,43,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x28a042830020480007920c0850020d8023f880c182002228045f8a102810023f8067f8c08082002888089f84101820030680abf800028a041010041080d7fc0c206004c7800078610303004c4800078c0c107004bb800078e0c186004af800079a08184004cd808678e0c103004928000784104010050f80ca79a200850061280ec798240820081c810e7813028a04101004108000784041030000f815c6dc10602002930000f1420508002ab0040f008450c1010a002770000f1c10404002f500dcf08082060001f0000d141810a003fd0167f04103020001d0000d1818208001eb0000f0c28106000e90000f076631c10104000670000f0818106000170000d0c18202000290000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t94 : (Cell.mk ![2,11,23,29] ![2,11,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t93 t92
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t95 : (Cell.mk ![2,11,19,23] ![2,11,19,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t96 : (Cell.mk ![2,11,19,23] ![2,11,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t95 t94
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t97 : (Cell.mk ![2,11,17,19] ![2,11,17,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t98 : (Cell.mk ![2,11,17,19] ![2,11,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t97 t96
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t99 : (Cell.mk ![2,11,13,17] ![2,11,13,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t100 : (Cell.mk ![2,11,13,17] ![2,11,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t99 t98
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t101 : (Cell.mk ![2,13,23,29] ![2,13,43,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0xa1030610002ce0007e00007c000d4005cc30610180058400afc3080c10005740003c3040428005440003c0000c000178502080022a0001e0000600aab830a04001de0001e1830614001e20081e083060c001f60109e0190601b8a281040c0021e01e1e382020800266033be182060c002de06b7e08206040003a073fa3030410003d607c7e00007040c0800074000368000180003860c085000458015f800018000286081830004b804bfe0c1030004e800078020180002e0c085000458000780201802a286081830004b8034784041030000f808a6e0000a101040c0003e0001b800128608382000368000784041030000f800068a041820003f804f7860428100044809e782081810000e800068a041830005381fbf8000186140830007482477f0000508082060001f0017d101820600049005bf041040600053009ffbc2020820001640003c011d4104041000184016fc10410180014c0003c1040c0800074039b40834e840c082000218001f84041030000f8000686041030001e8000782081810000e8000682081810001d8000780ab986081810002380b5f8e080820003381e87f0000508385020033b0017f041070a0033d005bf1c1010400355009ff0000504107040035b00f7f808502003290000f1408202003350040f00845140860a003130000f1c281040033700dcf1010a0400373025bf1c10404002f50000f00005141810a003fd02f7f0c0830400013033bde0006a38502080022a002fe281040c0021e0001e0000a3820208002660167e182060c002de01eff408508001910000f0c08502001a30041f04284040018d0000f1018206001b100c9f010d50c103060016f0000f0c08304000130165d1818208001eb02e4f06a73830602000c50000f041060c000c70040f0c10104000df0084f00c851830104000c10000f0c08304000130000d1408306000a70000f01a830c28106000e901bcf0418202000110000d1c10104000670000f0818106000170943d0c18202000290000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t102 : (Cell.mk ![2,13,47,53] ![2,13,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0xe0006bc00014005ce080820003080007801fa802998404101000328033f8e08082000338076f860c101000148098e86083820003680baf860c0850004580dcf80001820c182000158108e8c1808200060812af82081810001d814cee0000e0000a00006181060c0005e007da1030208000860105e18206040008e018de103020c0006a0215a203040c00092029de00007830404000520001b80013800b2f00005001730c10302000470000f0c18202000290000d10182060004900ddf0000304183040002b0175de0000bc000d41040c08000ec005fc01c8c3020c18000bc000342060418000d4032b42060418000d40003c0000f8001a840c0830001a800bf860c10100014802def0000504183040002b0017f0c18202000290000d0c18202000290000f0c083060002f00e3f01c6304183040002b01dad0c082060003d0384f04103020003b0727d080820800059076bf08203040004f0a8cd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t103 : (Cell.mk ![2,13,23,29] ![2,13,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t101 t102
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t104 : (Cell.mk ![2,13,19,23] ![2,13,19,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t105 : (Cell.mk ![2,13,19,23] ![2,13,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t104 t103
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t106 : (Cell.mk ![2,13,17,19] ![2,13,17,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t107 : (Cell.mk ![2,13,17,19] ![2,13,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t106 t105
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t108 : (Cell.mk ![2,17,19,23] ![2,17,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x60004e0830404001c60001e0000a2810608001ca00dde00007010418001a60001e0000b060c040018a0001e0080a0820c180018e00a9e01d861820208001be0201e3060208001820001e0000a000070306040012a0001e000061830214001160001e182060c0012e0131e01b8a1810a04001120001fc0001420e0808001ac0003c3041c10001b4016fc5020c10001fc027fc0001430214080022403dfc04ecc5020c180029c0a0fc30a0418003a414f7c1060808000441607686041030001e8001f8604182000098023e80001c0c0830001a8000780202860418200009802a6e0000e0830608000560001e00b4a1810608000260001a181060c0005e0165f060c10000ac0003c000143020c100004c014f43020c18000bc025fc036cc1040c08000ec09f7c3040c080011c0d83e020820001640003c1040410001840103c0211410410180014c0003c0370c3040c080011c0003c10608080004404d3470404100019c1473c20604180005c2c977000070000508082060001f002af00003c0001c0059420208180007c0003f8000282081810000e800bf84041030000f802df804f982081810000e8090e86080820001280f3ff000050c08304000130000d005b30c10104000250000f0418202000110000d04103020001d0000f081810600017013bd0c182020002903aaf0c10104000250f57dc1840a002c50000f0c20508002bd0000f1420508002ab0000f0818308002cf00c8f101820c002950000f0c28302002390000f1438208002f90194f01d8501ec31018206001750000f0808502000b30000f1018206000490000f08082060001f0000f0c101040000d0310d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t109 : (Cell.mk ![2,19,23,29] ![2,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x38001a800b98604182000098015f840c0830000b8037f840c0830000b8059e860418200009807bd84041030000f809df82081810000e80bfd86041830001780e1f820c182000158103e860c101000148125de0004a0000e0000610406080009e007de203040c000920001e0000a082080c000a601b5e00007030208000860001e181040c0007a0001e0108b81040c0007a0001e0000a00a87c2060418000d4000fc011d4016cc3020c18000bc0003c1040c08000ec02cfc3040c080011c07dfc1060808000440db7470404100019c0ec7c20604180005c0fd760208180007c0003c3020c100004c000378001a84041030000f800bf860418200009802de804f9860808200012809bf820c1010000880006f000050c08304000130000d0818106000170000f009f30c08304000130000f0418202000110000d04103020001d013bf081810600017033ed0c18202000290382f0c101040002507ffd0418202000110843b (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t110 : (Cell.mk ![2,17,19,23] ![2,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 1 13263131639821 (by decide +kernel) t108 t109
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t111 : (Cell.mk ![2,13,17,19] ![2,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 1 8830991728651 (by decide +kernel) t107 t110
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t112 : (Cell.mk ![2,11,13,17] ![2,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 1 4467038617607 (by decide +kernel) t100 t111
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t113 : (Cell.mk ![2,7,11,13] ![2,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t114 : (Cell.mk ![2,7,11,13] ![2,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 1 8830991728645 (by decide +kernel) t113 t112
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t115 : (Cell.mk ![2,5,7,11] ![2,5,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t116 : (Cell.mk ![2,5,7,11] ![2,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 1 4467036520451 (by decide +kernel) t115 t114
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t117 : (Cell.mk ![2,5,7,97] ![2,5,7,193] ![6,1,2,1] ![false,true,false,false]).safe := unpacked 0x1060c100028c0003c00fc4000043060818002740003c000045020c180029c02ffc00007021408002240003c30604280022c0103c021043040c180025c0263c00004081d7021408002240003c0001430604280022c0153c3040c180025c0263c0001403c07041c10001b40003c010040151470404100019c0003ef0410104000610003f0808202000650047f0808208000590000f00cf51c101040006700e3f012a114083040007f01eaf00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t118 : (Cell.mk ![2,5,7,197] ![2,5,7,0] ![6,1,2,1] ![false,true,false,false]).safe := unpacked 0x1400014005c400adf80018c000040001c0000400f54000042080c10005ec02efc000040001400004000044041018005fc053fc0000410a101000634069fc000143040c08006bc07ffc0000440410300074c095fc0000430a0c08008e40abfc0000450e082000be40c1fc00014000060000e000020000200002182060c002de0001e012ab40001c000143040c18005bc0003c00014020c42060c200059c0003e8001b80002860c203000b08000780002840c184000b38041f8063880000d10182020015b0003f0c1010a001510000f008b10c203040015d009ff0000500001c38202001370000f00401000011418704001390068f0000180820e001250000f041070a0011b0000f008411c10104001330098f019c5c38202001370000f000051418704001390054f1c10104001330000f0000500f01042830e0013d02b4f0000100001a0410300087800078020a802a886041830008080007c103020010d0000f003f50818106001070000f14082060010f0097f00005c28106000e90000f0c18502000ef0040f008450c08306001010098f01cb11408304000e50000fa0006e0000a1060c040018a0057e1010418001a600dfe0000b808202000bf0000f004151830104000c10055f1408304000e50160f01a411c28104001150488f00005000011018206001750b92f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t119 : (Cell.mk ![2,5,7,97] ![2,5,7,0] ![6,1,2,1] ![false,true,false,false]).safe := primePair 3 8831797035187 (by decide +kernel) t117 t118
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t120 : (Cell.mk ![2,5,7,97] ![2,5,7,0] ![5,1,2,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t121 : (Cell.mk ![2,5,7,97] ![2,5,7,0] ![5,1,2,1] ![false,true,false,false]).safe := powerPair 0 t120 t119
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t122 : (Cell.mk ![2,5,7,97] ![2,5,7,0] ![5,1,1,1] ![false,true,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t123 : (Cell.mk ![2,5,7,97] ![2,5,7,0] ![5,1,1,1] ![false,true,false,false]).safe := powerPair 2 t122 t121
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t124 : (Cell.mk ![2,5,7,47] ![2,5,7,89] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x3020818000f40003c20604100010c0103c02114026042060418000d40003f8001a86080820001280007f0c10104000250003f004750c182020002900b6f08181060003500faf013e100005 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t125 : (Cell.mk ![2,5,7,47] ![2,5,7,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 17695808421961 (by decide +kernel) t124 t123
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t126 : (Cell.mk ![2,5,7,47] ![2,5,7,0] ![4,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t127 : (Cell.mk ![2,5,7,47] ![2,5,7,0] ![4,1,1,1] ![false,true,false,false]).safe := powerPair 0 t126 t125
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t128 : (Cell.mk ![2,5,7,47] ![2,5,7,0] ![4,2,1,1] ![false,false,false,false]).safe := unpacked 0x1818606023f30000f0c2810c022670000f2c1811001f390000f18083040259300c9f183030203215010df3020506018e50000f181030c00c610000f1c104040061f0000f021d31438208002f90000f1018206001750000f00003c08502000890000f0c1810a0008b0040f0c10306000970084f14083040007f0000f010c30808502000b30120f04311044551018206000490000fc083060022d0000f1418106002330040f00005a0c48100104800078020a860c2830010e802af8624086000fe8000780002c04104000e0800078410182000db800078c08082000e480427806428608181000d7800078808206000e98090786141810011c8176f8a1c1040017c8198f80002e0c0410003040003c5020c10003940107c70a0410004540217c032544060818005d40377c12a8c2021408002cc0003c000170c083060002f0000f0c18202000290000f00003081810600035009ef00e2510182060004900f6f06501 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t129 : (Cell.mk ![2,5,7,47] ![2,5,7,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 1 t127 t128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t130 : (Cell.mk ![2,5,7,23] ![2,5,7,43] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x20000e00003c000c41040c0800074005fc0000420604180005c0003f840c0830000b8001f802388000080000e08082000068000780200860418200009802a780fbaf0418202000110003f000050c101040000d0000f0c0830400013009ff0000500f7103163 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t131 : (Cell.mk ![2,5,7,23] ![2,5,7,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 8830995922975 (by decide +kernel) t130 t129
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t132 : (Cell.mk ![2,5,7,19] ![2,5,7,19] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x50003100173 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t133 : (Cell.mk ![2,5,7,19] ![2,5,7,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 8830991728651 (by decide +kernel) t132 t131
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t134 : (Cell.mk ![2,5,7,17] ![2,5,7,17] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t135 : (Cell.mk ![2,5,7,17] ![2,5,7,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 4467038617607 (by decide +kernel) t134 t133
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t136 : (Cell.mk ![2,5,7,17] ![2,5,7,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x280003800b980002840c0830000b801ff80001d000370418202000110017f00005006f30c101040000d0000f0c083040001300c7f000050000308082060001f01cafc000940000c20208080002c00abf0410104000070002f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t137 : (Cell.mk ![2,5,7,17] ![2,5,7,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t136 t135
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t138 : (Cell.mk ![2,5,7,13] ![2,5,7,13] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x50003300171 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t139 : (Cell.mk ![2,5,7,13] ![2,5,7,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 8830991728645 (by decide +kernel) t138 t137
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t140 : (Cell.mk ![2,5,7,11] ![2,5,7,11] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x70003500173002b1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t141 : (Cell.mk ![2,5,7,11] ![2,5,7,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 4467036520451 (by decide +kernel) t140 t139
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t142 : (Cell.mk ![2,5,7,11] ![2,5,7,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x500037001730000500003000070000500003041010200003008ff (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t143 : (Cell.mk ![2,5,7,11] ![2,5,7,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t142 t141
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t144 : (Cell.mk ![2,5,11,23] ![2,5,11,43] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0xc000940000c00a9c000141040c0800074014bc0000c20604180005c0003c03b868001880003800028000082081810000e8029f80000f0003500171081810600017002bf000010000101423c0000c0001c0000c00f840000c000040001c000041040c0800074028bc0000c0000780018800b9e0004e0000600542103020c0002e00d3e00002000020000603eea0000340001c1060808000440003c016c401bcf0000700003e00066083040400022002fe010a3c000c40000400004000040001c0000780018820c10100008800bf8000080000807f180d5a86080820000680007e0000e0000600006007ca0000e000074000dc005cc10608080004400afc0000c00017000250c101040000d0016f016b10c08304000130405f0000100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t145 : (Cell.mk ![2,5,11,47] ![2,5,11,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x180012800b080000801f3d000310000100007003f3a00066000060000a0000e0000600ce3c000cc005c41060c10000ac00aff80019800b8e00042000020000200006000020000200f4e000060000208306080005601c3e024abc000cc0000c00ad40001c0000c1060c10000ac019fc0001402fc40000c000043020c18000bc0f0fc0000780018800bad0003700005002b1006a3c0001c005940000c00f843040410000940003f0002700165000030c1010400025003ef008210c182020002901aaf0000100003000050818106000350645f00001101820600049069df0000100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t146 : (Cell.mk ![2,5,11,23] ![2,5,11,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 8830995922975 (by decide +kernel) t144 t145
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t147 : (Cell.mk ![2,5,11,19] ![2,5,11,19] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x3000050016100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t148 : (Cell.mk ![2,5,11,19] ![2,5,11,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 8830991728651 (by decide +kernel) t147 t146
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t149 : (Cell.mk ![2,5,11,17] ![2,5,11,17] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0xa0006e002e780001800b380001801f2803e8f000010000100005000010000100673 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t150 : (Cell.mk ![2,5,11,17] ![2,5,11,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 4467038617607 (by decide +kernel) t149 t148
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t151 : (Cell.mk ![2,5,11,17] ![2,5,11,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t152 : (Cell.mk ![2,5,11,17] ![2,5,11,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t151 t150
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t153 : (Cell.mk ![2,5,11,13] ![2,5,11,13] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x380018800baf000050017100001006a300001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t154 : (Cell.mk ![2,5,11,13] ![2,5,11,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 8830991728645 (by decide +kernel) t153 t152
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t155 : (Cell.mk ![2,5,13,17] ![2,5,0,0] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x4000040001400004000040000400004000140000400004000040324c0000403c5f80019800b880000800018000080003803dad0003700005002b3000030000700005007b1000010000300001000010000308082020000b0287f08082020000b02cbd00001c0009400587000050016100547e00062000020056b4000c4000040001c01f8f000050000700003003e1e00066002e20830404000220057fc000cc0000c00ad40001c0000c106080800044019fc02ac400014000040000e80018f000310000500001003f30c101040000d006af000010c08304000130378f000010000308082060001f03e4fe0006a002e20056780003800b280001801f08000080001840410100005805cfd000330017100001000030410104000070053f0000104101040000705d0d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t156 : (Cell.mk ![2,5,11,13] ![2,5,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t154 t155
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t157 : (Cell.mk ![2,5,11,13] ![2,5,0,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t158 : (Cell.mk ![2,5,11,13] ![2,5,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t157 t156
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t159 : (Cell.mk ![2,5,7,11] ![2,5,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 4467036520451 (by decide +kernel) t143 t158
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t160 : (Cell.mk ![2,7,11,13] ![2,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x50003100173c00014005840000c00f9f00007001610000500001000010000300001000070000100005000010000300001000010808202000050197f08082020000501dbd000010808202000050233b (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t161 : (Cell.mk ![2,5,7,11] ![2,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 1 4467036520451 (by decide +kernel) t159 t160
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t162 : (Cell.mk ![2,5,7,11] ![2,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := powerPair 0 t116 t161
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t163 : (Cell.mk ![2,3,5,7] ![2,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 1 8830722244610 (by decide +kernel) t83 t162
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t164 : (Cell.mk ![3,5,13,17] ![3,5,13,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t165 : (Cell.mk ![3,5,17,19] ![3,5,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0xc18406001610000f000050c103060016f0054f08203040017b0098f04104060005300dcda3820208002660007e1010410000b2008fa2830e08002720117f0182020015b0000f004150c1010a001510000f1418704001390000f04104060005300ddd0c203040015d01f0f0410104000610354da1830614001e20007f060c18003ec0003c00fd43060c28003c40003c202080800194025f43020c1800404048bc70404100019c059b450208180043c06abf841c2810008c8001f8000284041040002c800068e140820008a80007820820300029800068a04103000878000782080820003080b5ed1408304000e50003f1c10104000670000d0c10104000df0000f0410104000610000d0c18502000ef0113f080820e0012504f4f08382020006b08d0d1408508001910914f0428106000830958de0000a1810a04001120001a1810a04001120001e183021400116013fe183040c0013a01c7f010a04001660001e1820e08000da0081a281060c0014e0001e083041c000e20191bc000145020c10001fc000343040c180025c0003c1060838001c40003430604280022c0003c306081800274049fc20e0808001ac0003410a04180020c0003c10a04180020c0bff46020808002fc11abc1040428002d4392b78001a842418100212800bf920c0850020d80007840410900216804ff86042810020c8000780002c10284001c7800078608205001cb802078814202001c5800078e0c182001d480647808628418184001eb80907861018300224814ffa20c0860028d8171f880c103000248193e8c143010037d81b5fc06081800124000368a0c083001198001f860c083001288023fd2408606001f70000f101040c001d30000f141890200209008bf1018206000490000d180830600287019ef28101040036d0223fa0006e1040618018ee002fe2030c08018e60001e0000a202080c019060167e10116100192a01efe18302380198e0277e503100401a7a02ffe3020618018c20001e0000b600860a008290000f0c088020083f0042f1828104008230000f24205020085d00caf1c2810a007e10000f015251010110008cb0166f140850600a9901adf201830800e27040cf1828602006fb0000f0818104000430000d28101040036d0000f0c1030200047051cd0c10302001af0000f1830104000c10000f04103020003b0000d0808208000590000f08203040004f0c86d1b5830c10104000250000d0c101040000d0000d08082020000b0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t166 : (Cell.mk ![3,5,13,17] ![3,5,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t164 t165
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t167 : (Cell.mk ![3,5,11,13] ![3,5,11,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t168 : (Cell.mk ![3,5,11,13] ![3,5,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t167 t166
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t169 : (Cell.mk ![3,5,11,13] ![3,5,0,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t170 : (Cell.mk ![3,5,11,13] ![3,5,0,0] ![1,1,1,1] ![false,false,false,false]).safe := powerPair 0 t168 t169
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t171 : (Cell.mk ![3,5,7,11] ![3,5,7,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t172 : (Cell.mk ![3,5,7,11] ![3,5,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 2 4467036520451 (by decide +kernel) t171 t170
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t173 : (Cell.mk ![3,7,23,59] ![3,7,43,0] ![1,1,1,1] ![true,true,false,false]).safe := unpacked 0x1c000d420e0808001ac005fc3041c10001b4016fc5020c10001fc027fc0001430214080022403dfc5020c180029c04efc30a0418003a405ffc106080800044070f7820c182000158001f80002860418200009802de860418300017804ff82081810001d8071f8608181000238093ff0808208000590003f0410104000610047f008b50410406000530000f0c10302000470000f0418202000110127d1c101040006702d6f0818106000170521d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t174 : (Cell.mk ![3,7,23,59] ![3,7,43,0] ![1,2,1,1] ![true,false,false,false]).safe := unpacked 0xc0001c005940000c3020c180040400fbc20604180041c020bf0c1830a000f10000f0418306000fb0046f000030000514082060010f0178f1c101040013301bcf0c103060016f0200f0000304103020001d0258d1818208001eb029cfa0418200072800078020986080820006f80007f000030830602000c50000f041060c000c7005bf000030c10104000df00b3f00f75c6020808002fc0003c0119460c041000304016bc0000c1040c0800074095b780019860c08500045800bf800018000286081830004b8041f84041030000f8063ed000070428106000830017f005b30000508082060001f0083de1070404000d60007e008e60000a1820e08000da00dffc1060838001c4000fc011cc016d43041c10001b40003c20208180007c02cf45020c10001fc06abc3021408002240ad7c0000f8214083000418000780002e083820003680007802028a041820003f802a78604281000448079f809b982081810000e80a5e8a041830005382d3f8614083000748442fd0410104000610003f08082060001f0047d8082060001f0000d1018206000490000f0410406000530084f0153304103020001d0000d0c10302000470000f1c101040006701effa2840608005420001e1820c04005260001e2840a10005560117e1820214004ee0001e3820808005ea0227e0000a2830214007fa02d7f0410040143e0001e68802140184a0081e6090208020720109e2810404010420001e0218a2830214007fa0001e18106080002602c9a06ae7420208001850000f10104060017f0000f04284040018d0085f1018206001b100c9f010d50c103060016f0000f0c08304000130000d01a931818208001eb01bdf0c28106000e90000f0418202000110000d1c10104000670000f0818106000170638d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t175 : (Cell.mk ![3,7,23,59] ![3,7,43,0] ![1,1,1,1] ![true,false,false,false]).safe := powerPair 1 t173 t174
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t176 : (Cell.mk ![3,7,23,29] ![3,7,43,53] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x70000504103020001d0017f08082060001f005bf04103020001d009fd0c101040002500e3fc08304000130000d0c10104000250000f0418202000110000d04103020001d0000f081810600017010cd02773 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t177 : (Cell.mk ![3,7,23,29] ![3,7,43,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 3 13297757716521 (by decide +kernel) t176 t175
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t178 : (Cell.mk ![3,7,47,53] ![3,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x28001b820820300029800bf802d9f0410406000530003f00003005b5e00066002ea10406080009e0057e183040400052029ba0000740000f8001a800b9840c082000218015f86081810002380437860c1010001480006d0818104000430003f0c10302000470047f0c1820200029008bd00cf310182060004901f1f04183040002b03dade0000a00006000060000e0000bc000d41040c08000ec005fc0000c3020c18000bc035b42060418000d4046b6800198604183000178000686041830001780007840c0830001a804ff80001f000050818106000350017f0c18202000290000d009f30c083060002f0000f04183040002b00f7d0c082060003d0390f04103020003b07f2d0808208000590836f0000308203040004f088ed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t179 : (Cell.mk ![3,7,23,29] ![3,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t177 t178
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t180 : (Cell.mk ![3,7,19,23] ![3,7,19,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x101820c002950000f0c28302002390000f1438208002f90085f00c951018206001750000f0808502000b30000f016531018206000490000f08082060001f0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t181 : (Cell.mk ![3,7,19,23] ![3,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t180 t179
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t182 : (Cell.mk ![3,7,17,19] ![3,7,17,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t183 : (Cell.mk ![3,7,17,19] ![3,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t182 t181
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t184 : (Cell.mk ![3,7,13,17] ![3,7,13,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t185 : (Cell.mk ![3,7,13,17] ![3,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t184 t183
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t186 : (Cell.mk ![3,7,11,13] ![3,7,11,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t187 : (Cell.mk ![3,7,11,13] ![3,7,0,0] ![1,1,1,1] ![true,false,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t186 t185
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t188 : (Cell.mk ![3,7,11,13] ![3,7,0,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t189 : (Cell.mk ![3,7,11,13] ![3,7,0,0] ![1,1,1,1] ![false,false,false,false]).safe := powerPair 0 t187 t188
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t190 : (Cell.mk ![3,11,107,1733] ![3,11,113,0] ![2,2,1,1] ![true,true,false,false]).safe := unpacked 0x145140c100301c0003ca06083002fec0003c20c0c3002fa40003c802145003044033fcb08082003224044fc000168e08205005dc8001f84041010003280d96e060838025dc0003c7060c300257c0003cd040c200266c0217c30208180250c0003c0435420208080019404876810a0c00fb60001e385021400fc20083e085061000fa60001e101040c00f860001e2870a0400fd6021be0000b02810c006ad0000f0c20502006b90041f0c18308006c50085f0c48306006d300c9f202060a00709010df015152008906007730165f0808202000650000d24205020085d0352f2008616009fd04fbf1c10104000670735d080820800d790779f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t191 : (Cell.mk ![3,11,107,1733] ![3,11,113,0] ![2,3,1,1] ![true,false,false,false]).safe := unpacked 0x380019f0000300175080822c03d430042f00003140820203d73009af182810403d7500def1c1830c03d850122f0000300005d60410100f4cc0003c0000c0001410458100f4fc01bbd20610180f6ec0903c10404100fae40a13c0000cd060c10101740b73e40860a03cc70000f0042381438801e4b80007802098a1c40701e44800078a1028701e53804cf920430501e63806ef80001809aae0e18280f07c0003c40418380f0d40107ca060c280f16c0217c0324c037547101c100f21403c7c70c14200f05c0003c3061c300ece40003c0000ed020e0c06e920001e0084a5870a2806ec200ade90a040406e020001e382022406fbe01c3e024a6203060c0732a0273e3050c0c079e209dbe4840a100876a10a3e21402240a26a112be0000610302180d90611dbe0000bd000370c1820c01d890017f0c1060201d870000f00005a3010a0403af60007e182080c03ac60001e281060803a6a0001e301060c03b320305e60902200394a0001e6021e0403c9a0415e203100c04382049de052467041618050ea054df880c30200daa80007861018300d9d800078e0830400db58045780001882c08300de880717982408800e5280937980878100f2680b57880c403010e080d77800019c105860143a8103781252920808201b1882a57e020e140346a0001e40118080349a0085e10a0a040350e010de0194638506040345a0001e78508080328a0001e383040c02f2a0001e00006037cb048206012730000f2410302012710000f2430606012410000f0c083040121f0000f0460202011a50000f3020904012790151f0195301a951478406010bb0000f10284040142f0201f3c1820801af30417f1c10104000670000d080820800d790000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t192 : (Cell.mk ![3,11,107,1733] ![3,11,113,0] ![2,2,1,1] ![true,false,false,false]).safe := powerPair 1 t190 t191
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t193 : (Cell.mk ![3,11,107,863] ![3,11,113,1723] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x1c10104000670000dc1820c004b10000f0830406004a30000f1818106004c70084f00005c20306004490000f0c18202004430000f2c18308004550084f00c850c185080048b00dcf241810a0041b0000f1c10104000670000d0c08304004ff0284f03093 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t194 : (Cell.mk ![3,11,107,863] ![3,11,113,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 3 22026213394083 (by decide +kernel) t193 t192
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t195 : (Cell.mk ![3,11,97,863] ![3,11,103,0] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x1878514049970000f3808202049df0041f2c1870c04a030085f3c28a24049730000f3050c060489b0000f0818306047230000f441810604a810195f2420508043b50000f10a011205135021df081810c06c830261f02a552410104036310000f0808208000590000d3c1820801af30000f080820800d790000f0410406000530000d040d3140860a006a30000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t196 : (Cell.mk ![3,11,97,863] ![3,11,113,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 2 4467038617697 (by decide +kernel) t195 t194
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t197 : (Cell.mk ![3,11,97,431] ![3,11,113,859] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t198 : (Cell.mk ![3,11,97,431] ![3,11,113,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 3 8831004312391 (by decide +kernel) t197 t196
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t199 : (Cell.mk ![3,11,127,431] ![3,11,139,0] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x140000f28101040036d0000f080820e0035f0000f008a5a04041000db40003c202083800d7c0003c000140268c214080800dc40533c7060c1000ea4069fc3041c10001b407af490604280106c08bfc3020c10013fc09cfc1060838001c40adf40000c502182801a8c0c3fe8e082020017a8001f800018c1438200180802dff041070a0033d0003f08385020033b0000f1c28104003370000f00cf500e331408202003350000f1828704003010000f0c107040006d017fd8081830016b80007840c18400167800078042af1010306002d70003f0818308002cf0000f00005009f3a1028400155800078020a802a98814205001598034f8a1018200150800078608382000368000686101030016e8140f820c107000388293e80001e301040c004be0005e0000a2860208004ca00b5e000062810608000fe0165b7820c1850012080007f041830a002410003f004730c185060023b0000f00e650c083060024b00fafc185060023b0000f000050c083060024b0054f0098314083040007f01edd0410306002590231fa283020c004660007e000077860418300116800078023a8a0c08300119802df805118a041820003f805b6e14189001058000780002802a1e24086000fe8000780202802a18a0c48100104803478a041820003f80006860c2830010e80ac786141810011c8178f820c1070003880006e14189001058000780002d1418902002090003f0c185060021d009bf0c107040006d00dfd0c28302002390123f041820e000710167d01ab3808206000e98000780002f1030202001cd0003f004750820604001cf005bf0820208001df00f4f0c107040006d0000d1810104001c90000f041820e0007101c0d020432408606001f70218f080850c0026b0afff080820e0034710c2f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t200 : (Cell.mk ![3,11,97,431] ![3,11,139,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 2 9037150158955 (by decide +kernel) t198 t199
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t201 : (Cell.mk ![3,11,97,211] ![3,11,139,421] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x514083040007f0003d808203000bf80007800028a041820003f800068a10104000c2804cff000351018206001750000f14083040007f0000d0c103060016f0000f08203040017b00e3f041820e000710000d028f30c203040015d0000f080820e001250000f08382020006b0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t202 : (Cell.mk ![3,11,97,211] ![3,11,139,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 3 22025942860177 (by decide +kernel) t201 t200
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t203 : (Cell.mk ![3,11,149,211] ![3,11,193,313] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x60000e002ca281060c0014e0001b45020c180029c000f4011cc70a0410004540327f82083850008d8000780002841c2810008c80007804f98e140820008a80007820c18200051807be82140830005681246e0004e0000b80013800b2820c1830007d80157840428100059804c680001f000050808502000b30000d005b30c1830a000f1006ff0c083060010101a3f0428106000ad0000d14082060010f022bf00003e08206040021a0001e0000a103020c0020e0001e182060c0012e013fbc1060c18003ec000fc011d43060c28003c40003c3040c180025c000343020c1800404038fc50208180043c082bf8502080022a0001e1830214001160001a281040c0021e0001e10306040012a0193a06b66183040c0013a06dfbc0001430a0418003a40003c1060c100028c016f780002820c10100071800078a041830005380006820c18200051800068a04182000728071f82140830005680e3681051f000050808502000b30000d0830602000c5005bf041060c000c7009ff1830104000c10000f0428106000ad0000d016b30c10104000df017ff0c182060009d0000d0c18502000ef0425f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t204 : (Cell.mk ![3,11,149,317] ![3,11,193,421] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x140000c7040410004cc005fc1060c100028c016f45061c10004e4027fc10a0418002b4038f40000c3080c100057404efe880c103000ba8001f80001f0818308001670000f00005005b30c18406001610000f0c103060016f00b3f08203040017b0152fa000661810a04001120001a28404100030a0001e1040608002f60001e18302140011601c7a10306040012a057ba000078001380002880c101000ad801578000186081830004b80416f042830e0013d0003f0047508085060014b005bf009f30c103060009700b3d0c1010a0015100f7fc0009c0059430e0808004dc0003e861c1010009b8001f8023986081830004b800068e0808200099800078a0c3820009c80a8f840c1810004a80006d0c38202001370000f0c08502000890047d1c10104001330000f0c1810a0008b00cfd1418704001390113f0818302000950157d019b30c203040015d0589f0c182060009d08e2d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t205 : (Cell.mk ![3,11,149,211] ![3,11,193,421] ![2,2,1,1] ![true,false,false,false]).safe := primePair 3 8831004311845 (by decide +kernel) t203 t204
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t206 : (Cell.mk ![3,11,149,431] ![3,11,193,0] ![2,2,1,1] ![true,false,false,false]).safe := unpacked 0x608181000d780007802028000186042810004480346e04281000d1800078000280001c2810a001990000f0c08502001a3003ff00835009730c085020008900abd081810a001a50157f1018206001b10247f0c1810a0008b028bd1810104001c902cff0818302000950313d000032408606001f7036bf080850c0026b03aff0c182060009d03f3d080820e003470437f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t207 : (Cell.mk ![3,11,149,211] ![3,11,193,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 3 22025942860177 (by decide +kernel) t205 t206
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t208 : (Cell.mk ![3,11,97,211] ![3,11,193,0] ![2,2,1,1] ![true,false,false,false]).safe := primePair 2 4570119929987 (by decide +kernel) t202 t207
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t209 : (Cell.mk ![3,11,97,211] ![3,11,193,0] ![2,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t210 : (Cell.mk ![3,11,97,211] ![3,11,193,0] ![2,1,1,1] ![true,false,false,false]).safe := powerPair 1 t209 t208
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t211 : (Cell.mk ![3,11,97,101] ![3,11,193,199] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x7000050808202000650017d08382020006b005bf1c1010400067009fd0c107040006d00e3f041820e000710127fa041820003f800078208203000298020ef000050808208000590017d0c107040006d0000f0410406000530000d041820e0007100e3f04101040006101acd08382020006b035bd1c10104000670000f04281060008303e3f0428106000830427d046b3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t212 : (Cell.mk ![3,11,97,101] ![3,11,193,0] ![2,1,1,1] ![true,false,false,false]).safe := primePair 3 26423177773247 (by decide +kernel) t211 t210
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t213 : (Cell.mk ![3,11,197,199] ![3,11,0,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0xe0000a30104040017e0001a00007c000d46020808002fc00034016cc30a0418003a401bfc3061408003bc048bc60c041000304059b43020c180040406abc0000c20c180800314080b45020c1000394091b70000300167000050418202000e3003ef000030c10104000df0000f080820c000d30000f1830104000c10000d000031830104000c10000f0830602000c501bad1408304000e501fef1c281040011504ccf0838502001190510d08203040017b0554f08203040017b0598d00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t214 : (Cell.mk ![3,11,97,101] ![3,11,0,0] ![2,1,1,1] ![true,false,false,false]).safe := primePair 2 4467044909237 (by decide +kernel) t212 t213
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t215 : (Cell.mk ![3,11,47,53] ![3,11,89,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x147040410004cc000fc3020818000f4011f681040c0021e0001e0000a181040c0007a0001a38502080022a0133e10302080008602d1bc1060c18003ec0003c3020c1800404011fc022d43060c28003c40003c3020818000f4000345020c10003940003c20604100010c05af420604180041c06bfc30e0808004dc0e7fc3040c080011c0f8f43040c08006bc109fc11ace8404281000598001f8c041010005f8023f880c103000248045ed0818302000950000f0c10306000970047f1018206000490000d1408306000a700cff0c10302000470000d0c1810a0008b0000f026a31830104000c1027efa301060801e9e0007e30b140801ece008ff40820e00ef90000f00415140890600ed50000f140831600e9b0000f101070a00f0d00ddf203030200ffb01acf2018602011c301f0f24101060155f0234f180850e01c730278f00005e4040c1400e120001e388081800e26008fe082020800e960117e089060c00eda019fe385021400fc20227e20202200119602afe2810a0c015320337e03bea403061001c4e03e7e181060c0005e0a0fb43020c18013040003c60604180131c011fc50c0c0801334022fc112143001354033fc3060830012c40003c000178a1010a001bb800078808502001b9800078814202001c58045f8e0c182001d48067f8418184001eb8089f80aba86101830022480b5fa20c0860028d818d7860418300017800068c143010037d81d17840c0830001a8498ec0c0830001a800069408082001b680207c0c085000d2800078604281000d1800078214085000cc8000780002f08203040017b0000f10104060017f0047f008b504284040018d009ff1018206001750000f0818106000350000d0c38202001370000f0c10302001af028bf04183040002b0000d0d0c31830104000c10000f04103020003b0d64d0808208000590000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t216 : (Cell.mk ![3,11,47,53] ![3,11,0,0] ![2,1,1,1] ![true,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t215 t214
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t217 : (Cell.mk ![3,11,47,53] ![3,11,0,0] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t218 : (Cell.mk ![3,11,47,53] ![3,11,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t216 t217
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t219 : (Cell.mk ![3,11,23,29] ![3,11,43,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t220 : (Cell.mk ![3,11,23,29] ![3,11,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t219 t218
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t221 : (Cell.mk ![3,11,19,23] ![3,11,19,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t222 : (Cell.mk ![3,11,19,23] ![3,11,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t221 t220
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t223 : (Cell.mk ![3,11,17,19] ![3,11,17,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t224 : (Cell.mk ![3,11,17,19] ![3,11,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t223 t222
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t225 : (Cell.mk ![3,11,13,17] ![3,11,13,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t226 : (Cell.mk ![3,11,13,17] ![3,11,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t225 t224
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t227 : (Cell.mk ![3,13,47,107] ![3,13,67,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0xe00006106020c0051a0001fc000cc0000c0001c0000c20c041800a34014fc025d40000c304180800a4c046bc5080c1000a84057bc40a102800acc068bc704101000bd4079bc000140000f820c182001418000780002860c1010014080007804f986080850013b800078a180820013280007860c08300128800078000280001f000330c10404001e70000f1818208001eb005bf2408606001f7009ff101040c001d30000f01275c0c104000f5800079204303000fb8020f8808206000e98000780002806e98a0c48100104811678c0418300143820bf9408082001b68356f860c101000148378ed00037000030c28106000e90000f0c18502000ef006ff000050c1830a000f100c7f00003c10104000df0000f080820c000d30000f0084580820c000d30000f00005005431408304000e50100f0818106001070263f0c382020013702a7fe28404100030a0001e202080c002fe0001e08508080031a0117e019ea01c66203040c002ea0001e18704040026e0001e18304040005202ffa18206040035e095de000060830608000561877b86041830001780016e0004e10306040012a002de00b4a00006181060c0005e0105a182060c0012e018de281060c0014e02a1e103020c0006a0329bc00014005cc0001c00017000070428106000830000f005a50c0850200089006ef00003a1810a04001120001e008e6181060c0005e00b7a2810608000fe0001e103020c0006a03f9b8001380002841c1010003580157800018e080820003380007840c0830001a8000686083820003680857860c0850004581c7780001f08382020006b0003f004751c10104000670000f0c1820200029009fd0c107040006d00e3f0c1810a0008b0127f016b304183040002b017fd1830104000c10781f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t228 : (Cell.mk ![3,13,71,107] ![3,13,89,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x60000e002ca181040c0007a0055a00007040410001840003c00fd43020818000f40003782080820003080007f0410104000610003f004750c082060003d00a2d00e630808202000650191f0818104000430257d1c1010400067029bf0c103020004702dfd0c107040006d0323f0c1810a0008b0367f000031830104000c103bff (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t229 : (Cell.mk ![3,13,47,107] ![3,13,89,0] ![2,1,1,1] ![true,false,false,false]).safe := primePair 2 4467573391419 (by decide +kernel) t227 t228
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t230 : (Cell.mk ![3,13,47,53] ![3,13,89,103] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x1c00014005cc40608180012400aff8001a800018410182000278015ff000350410406000530000f0c082060003d0000d009f308203040004f0000f08181040004300f7d1018206000490000f0c103020004701eed0c10302000470000f00003e0006a181060c0005e002fbc000d43020c18000bc0003420604100010c016fc3040c080011c03ebc2060418000d404fb4406081800124060bc0718e8001b820820300029800bf8000284101820002780007860c1010001480006880c1030002480007809d9820c1820001580a7ef0003504103020003b0017f0818106000350000d0818106000350000f00e3304183040002b0000d0c082060003d013bf04103020003b04ecd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t231 : (Cell.mk ![3,13,47,53] ![3,13,89,0] ![2,1,1,1] ![true,false,false,false]).safe := primePair 3 8830998020185 (by decide +kernel) t230 t229
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t232 : (Cell.mk ![3,13,97,101] ![3,13,0,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t233 : (Cell.mk ![3,13,47,53] ![3,13,0,0] ![2,1,1,1] ![true,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t231 t232
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t234 : (Cell.mk ![3,13,251,1619] ![3,13,293,3229] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x614385003f6800078a1c281003f5800078e14085003f080007800028c0c287003fb806e79004305004148090782081810008680b2690101820044d80d478e140820008a80f66e1c4040038f800078e20206003898000780002f103050c006fd0003f00475202060a00709005bf14082060010f0137d081871000727017bf241830c0076101bff808082003e4800078208184003dd800078042a862c088003c680007920c186003b0800078208181000868090ee241830036980007840c4830036c802078c041030037880427800028a041030008780006e102810035c80007860c2050035d8020780422881408600356800078a041030008780006920c18300366809078c140820034e80007820818100086800068c143010037d818678e140820008a835c68a0c202003e7837e78e0c186004af84b87d0e1810028e40003c40404280295c0107c2020818029d40217c00014502141802a640377c3020c180040404876f0c08304009eb0000f0c1040a009d90000f2c18106009ef008bf00cf51858302009f500e3f0c0830600101012adc20606009890000f181820e009770000f0000534103080099b0098f0c08306001010000d102891a009ad0120f1c3020800a3102d2f083880200af1047bf0418306000fb0000d0c1830a000f10000d818104009490000f18182060094f0040f0084508187060092f0000f0c08306001010000d2c08604008f50000f20203040089b0000f0418306000fb0000d1418404007cf0000f0c1830a000f10000d1c1830c0095f0274f08181060010707ffd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t235 : (Cell.mk ![3,13,251,3251] ![3,13,293,0] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x14206047008c2c000fc802081808ca4011fc302380808c240003c506043008d14033fc30e081808e9c044fcb060410091e4055fc000168c14202011708001fc0410300f5d80007840c38600f50800078e1830300f4780007920808200f60806478c0c18c00f3880007861030300f6e80a878e0818700f0b8000780ec28a1808500e4080007980c18500fd2811878c044830130782357860c281000778257686086010196782797860c18500078829b6d03100401a7a0001e188022001a5a0001e4010a0401a3e0001e0000bc104045803274000fc2022c20032540003c6020808032cc022fce0c0410032d4033fc044d46020c10033dc049fc8140c40034fc0927c8060c200389c0a37c806045803eec0b47c1060c18003ec0c57430a3c3804b440d67f8001a861c30300983800bf8a0c38600986802df8e181850097e800078c141870098c8071f8e08085009ae8093f800028424206009d780bff820c30c00a3a80e1f861c28100b0c8103f860c2810007780006dc30118011ab0000f1808c04011a70000f3010104011a10000f2018602011c300c8f010c50c283060122b0120f24183040115f0000f0c18502000ef0000d201811600fbb0000f0c28f0e012d10233f0c1830a000f10506d3c284040194508e7f0818106001070ea5d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t236 : (Cell.mk ![3,13,251,1619] ![3,13,293,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 3 48516495838345 (by decide +kernel) t234 t235
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t237 : (Cell.mk ![3,13,251,809] ![3,13,293,1613] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x51018202005930000f1818104005a70047f1830304005d1008bf1c28104001150000d1c289080055d0000f0818106001070000d18203060049d0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t238 : (Cell.mk ![3,13,251,809] ![3,13,293,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 3 13263133738561 (by decide +kernel) t237 t236
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t239 : (Cell.mk ![3,13,197,809] ![3,13,241,0] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t240 : (Cell.mk ![3,13,197,809] ![3,13,293,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 2 13366212952297 (by decide +kernel) t239 t238
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t241 : (Cell.mk ![3,13,197,401] ![3,13,293,797] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t242 : (Cell.mk ![3,13,197,401] ![3,13,293,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 3 26561961001729 (by decide +kernel) t241 t240
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t243 : (Cell.mk ![3,13,307,401] ![3,13,389,0] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x5140860a003130003f0c1010a001510047d080850200329008bf1c281040033700cff10182020015b0113d28101040036d0157f0c1840600161019bd1818406003d101dff18203060049d0223f80c182002228000780002861018300224802af960c1840022a804cf8e0808200099806ee8a04583002318090fc060c280124c0003c000168a102810023f800078614205002408023f82083850008d80706e0c20300227800078020286101830022480007960c1840022a804c782083850008d800068a04583002318090784041070009281446e042810020c8000780002920c0850020d802a7e080820021f800078020284041090021680007920c0850020d800078e0808200099806e68a04283002048000784041070009280006860c1010022181207861c1010009b835aed10284040038b0003f08205080038f0047f1420214003770000f14187040013900cfd0c18208003a10113f042830e0013d0157da2810c14006260001e1010a0400652008fe38502080066e0117fc202083800d7c0003c000160e080800d640003c010141041c1000d6c0153c704041000d540003c5061c10004e40003470a041000cdc0003c10a0c38004f406ff4a04041000db40b4bc30e0808004dc00034606101800f4413d7c6080c180127430cbc20214180052c31db43040418019043c87e05080c0054a0001e2840a10005560083e1030610002ce010ba2050814005660193e182060c002de021ba202060c005ae02a3f030808005c60001e0080a184040c005ba0001e2020610005ce0131e1840608002ba01b9a3820808005ea0241f438208002f90000f0c1010a001510000d1c10404002f50000f10182020015b00c9da1840a100057a0007e18308140058a008fe1840608002ba0001a2050814005660001e2030404002b60001a202060c005ae02afe183080c002c20819b420c041800a34000fc304180800a4c011fc4060818005d4022f78001a86080850013b80007860c10100140802df880c103000ba800068c04183001438071ff00035101820c002950017f0c10602002930000f0818308001670000d1808306002870000f0c103060016f0127d080850c0026b0000f0c18406001610000d1420304002a103e9f08085060014b0000d041830a002410000f1828704003010a9af (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t244 : (Cell.mk ![3,13,197,401] ![3,13,389,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 2 9037955465497 (by decide +kernel) t242 t243
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t245 : (Cell.mk ![3,13,197,199] ![3,13,389,397] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t246 : (Cell.mk ![3,13,197,199] ![3,13,389,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 3 8934341476731 (by decide +kernel) t245 t244
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t247 : (Cell.mk ![3,13,397,401] ![3,13,0,0] ![3,1,1,1] ![true,true,false,false]).safe := unpacked 0x6041830012580007860c08300128802078214202000c6804268c041030012f80647c041018005fc0003450c0410009940107c60208180097c0003c508082000614032742021430009ac0867c502142000644097745080c1000a840a87c4060818006c40b97420808200077c0ca77030410003d60001fc000d410c0c10007cc0003c2080c10006dc000346060820007ac0003c1041018006ec038f49021818007dc05a3c40c08080073406b3450624080082407c3f0a0c480082c0003c206042800694010343061418008740213e14085000cc80006f000050c283120020b0000f042810a001990000d0c185060021d009ff0c08502001a30122d141810600233022ef8508080031a0001a283020c004660001e28404100030a0001a2810a1000322018fb890218003fa0001e18206040035e0001a10302140034a0001a1810a04003460001a4810c0c003ee0001e2810a10003220001a2831204004120329e203040c003620aaba1040410003be0f9bb01040c001d30000f0820604001cf0041d1030202001cd0000d1018206001b10000d1018206001b10000f0820208001df0151f041830a0024109a6f0c185060023b0d57d1828704003010d9bf1828704003010ddfd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t248 : (Cell.mk ![3,13,197,199] ![3,13,0,0] ![3,1,1,1] ![true,true,false,false]).safe := primePair 2 8934341476731 (by decide +kernel) t246 t247
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t249 : (Cell.mk ![3,13,197,199] ![3,13,0,0] ![3,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t250 : (Cell.mk ![3,13,197,199] ![3,13,0,0] ![3,1,1,1] ![true,false,false,false]).safe := powerPair 1 t248 t249
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t251 : (Cell.mk ![3,13,97,101] ![3,13,193,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t252 : (Cell.mk ![3,13,97,101] ![3,13,0,0] ![3,1,1,1] ![true,false,false,false]).safe := primePair 2 4467044909237 (by decide +kernel) t251 t250
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t253 : (Cell.mk ![3,13,97,101] ![3,13,0,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t254 : (Cell.mk ![3,13,97,101] ![3,13,0,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t252 t253
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t255 : (Cell.mk ![3,13,47,53] ![3,13,89,0] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t256 : (Cell.mk ![3,13,47,53] ![3,13,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t255 t254
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t257 : (Cell.mk ![3,13,47,53] ![3,13,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t233 t256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t258 : (Cell.mk ![3,13,23,29] ![3,13,43,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x61870c38093ce0001e3861c04093ca0001e000065830e1809406013de48706240948a01c5e601120c095aa024de000061830a0c097e202fde3030a0409bf20385f878514049970000f3c28a24049730000f008532890304049690000f0818710049450000f1460a18048a10000f0000385020808cf60001e281040408cf20001e4010a0408cfe0107e206100408d16018fe70c020c08c7a0001e185020808d9e029fe03266302121008f86034fe2890c1808b5e0001e7010404093be0751e70404040a4320be5ea0406080c5360c6de000066100608106ca0d1dfe0614380b1a40003c60c0c280b1dc0107c30a1c400b1640003c8022c200b0e40003c70c18180b2040437c60c10180b0240003ca1814180abac0003ce022c200b3fc0767c0874c80c04300a3dc0003c90604280c4e409d7c6020c30106ac0aefcf021420082c40003c0000f3048104010390002f0a6f5b02200801e2c0003c40c143001bf40003c0218c2080c10018340003c0379450208080208403cbc20208180007c00034506042800ff40003c1040c0800074000346060820007ac0003f86141810011c80007f0c28302002390003f004750c185060023b00a2f0c083060024b00e6f041030600259012af1418106002330000f0c1010a0027701b2f000051c10404002f5020af141810a003fd024ef04103020001d0292da10104000c2800078808203000bf800078214202000c68042f880c103000d88064f8086a8608183000b78000782081810000e80b2e8c0c104000f580d4f82619c0410600069800078208306000638000786080820006f804278000284041030000f806e6e020808002fc0003c0105420208180007c0157460c0410003040267c1040c080007400036f0818302000950000f0c1810a0008b0000f008b50c1030600097009ff08082060001f0000d0c08502000890000f04103020001d0000d1408306000a701b2f043730c28106000e9044bf1c10104000670000f0818106000170000d0c18202000290000f16fb1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t259 : (Cell.mk ![3,13,23,29] ![3,13,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t258 t257
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t260 : (Cell.mk ![3,13,19,23] ![3,13,19,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t261 : (Cell.mk ![3,13,19,23] ![3,13,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t260 t259
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t262 : (Cell.mk ![3,13,17,19] ![3,13,17,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t263 : (Cell.mk ![3,13,17,19] ![3,13,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t262 t261
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t264 : (Cell.mk ![3,17,47,107] ![3,17,67,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x1800128c0428700e3980007900c1840071380007860418300017800068c143010037d80007840c0830001a80936d080820e0035f0000f00003e0006a1070404006b2002fe00b660820e08006b600dfe3820208006aa0001e28104040066a0001e000060000bc000d4308081800b74005fc4040c2000b9c016fc4040c1800b5c0003c40a102800acc0003c049ce060c2000b3c0003c0000c306102800b140003c4040c1800b5c0263c40a102800acc0003c0000c04d14704101000bd40a0fe021430009ac0003c3040428009dc0103c50c0410009940003c0320c037143060418009440003c5062408008240003c6020c1800a1c05e3c2060418000d400034a04041000db41a17c0000f040c18005bc0003c3061018005840003c000178404283000a58001f8608085000a88023f82141870009e800078067a880c101000ad8071f86041830001780dfe880c103000ba8101f840c0830001a8123ef040410004cc0003c0001470a0410004540003c3020c18000bc0003420604180041c0003c2060418000d40487430e0808004dc0597c10d0c3040c08006bc1123e8404101002e4800078c0c101002e78023f8c10306002ed8045f8a18181002d5800078e082020030f8089f80002e0c107001dc800078608383001d980007880c182001e3804278e0c182001d4800078418184001eb8086786101830022480a8780ca2a20c0860028d80d478c143010037d81abf9408082001b680007860c1010001480006821198608181000d780007820c18200015823ded1808202000bf0000f1408306000a70000f0818106000350000d00cf30c1810a0008b0000f04183040002b0000d1830104000c1016bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t265 : (Cell.mk ![3,17,71,107] ![3,17,89,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x30002500007000030c10404001e70000f1818208001eb0082f2408606001f700c6f00005000030c082060003d0132de00006000060000e082080c003760001e00006101041000382012fe10406080036e0001e302020800392023fe02c6bc1041018006ec000fc202082000704011fc2080c10006dc0003c604041000724033fc00014049cc3020818000f40acb440410300074c0bdbc50624080082412c3c6020c1800a1c13d3c20604100010c14e34a04041000db415f3c3040c080011c170340000f820c101000718000786080820006f800078045ae080820006f8000780002802a184041060006980007880c1030002480a5e8a041820007280c7f840c0830008380e9f861c1010009b810bfd021420006440003c10a0428006640107c000140000e800018214202000c6800bfd021420006440003c10a0428006640107c021540264c10a1010006340003c3020818000f403c768001986041030001e80006880c101000ad80007880c103000ba804ff840c0820002181906e0004e08206040021a002de281040c0021e00b5e013ca0000638502080022a018de1030208000860001b4000cc3060c28003c40003c5020c10003940003c20604100010c0003420604180041c038fc30e0808004dc09d7c3040c080011c187740000c3040c08006bc2343f82080850005a8000780002802d9840428100059800078c041010005f8059f880c10300024800068a04183000538000786081810002380006d0c182060009d0000f0c082060003d0047d818302000950000f004050c082060003d0000d0c10306000970098f1408306000a70167f08181040004301abd0c103020004701efd02333a041820003f80007840c08200021800068608181000238042ef0003508382020006b0000f101820600049005bd1c10104000670000f0c10302000470000d0c107040006d0127f023430c1810a0008b0248f1830104000c10696f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t266 : (Cell.mk ![3,17,47,107] ![3,17,89,0] ![3,1,1,1] ![true,false,false,false]).safe := primePair 2 4467573391419 (by decide +kernel) t264 t265
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t267 : (Cell.mk ![3,17,47,107] ![3,17,89,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x14406085013e440003c304282813e1c0003c2080c1013e94022fc514082013ebc033fcc04048813f6c044fca0a041013e040003c0001480c0c781414c06bfcb0604701489c07cfec1860804d510000f1408b0604d650042f2c1840a04d830086f0c3041004d410000f142031604db3010ef01525140850604ce10000f181860604b0d0000f180820e04ea101eef20082060477d0000f1c40906055b104adf10185120725504f1f00005a3830404072460007f420206016330000f101030e016250000f1c28104016150000f4028404015c10000f28185080163d010df1c302140170f0151f3020506018e50195f01d9524101060155f0000f180850e01c730231f201830800e270000f1018206000490000d1828602006fb0000f28101040036d0000f0c10302000470000d09593096d10c10302001af0000f1830104000c10000f04103020003b0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t268 : (Cell.mk ![3,17,47,107] ![3,17,89,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t266 t267
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t269 : (Cell.mk ![3,17,47,53] ![3,17,89,103] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t270 : (Cell.mk ![3,17,47,53] ![3,17,89,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 8830998020185 (by decide +kernel) t269 t268
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t271 : (Cell.mk ![3,17,127,3467] ![3,17,131,6917] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x60430200abf8000780202800019a0818100ac780347840c18d00acd80567f0448202015650000f0808904015670047f008b5009f324101060155f0000f2c181040153d0000f18101120156b013bf00003c3080c180542c000bc8201420057140b27c706081805e540c37c000168a1010700a1080007841c18e009ff800079c0c183009f6800078c0c109009e180007808998e08085009ae8000798104820093c8000780002e6090208020720005e481041c020560001e2810614020d20115e00007d8a041801eb60001e5020c0401eb20001e010c6182021801f2a0135e406060401ff601c1e484041c01e2e0001e0494a28f080c0217604bde20508080285e08cbe000074410180806b540003c6020c1806b240003c214140806a1c0003c70a0c08068b40003cf0a1010065140003c706081805e540003c00017c3820c012c10000f1c10602012bf0000f181851e012df0086f1c1010a0135d00caf3020904012790000f015251478406010bb0000f10284040142f01aaf039d30c107040006d03b1d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t272 : (Cell.mk ![3,17,127,6947] ![3,17,131,0] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x192084892b0538001792081812b0708023792240852b04d80007800019e0c5062b07f80717e02860255f6d0000f18c050c55f6f0043f103080855fc10087f00cb3143010c55f610000f20189085602d0123f0c68c0455e730000f543820c561e502d1f00003c1060c1956d04000bc33614195a27c0dbfea243062a65a8000792042812a5fc800078a187812a515800079e0c1842a3658000780879863878729ff3800078a1c4852993780007882008b2a6c980d5f92181862c1f582d17800018a1c1132f83782fd7f12020889d860001e18e240489d8e0085e901041089d760001ed850e2089c1e0001e4860c1c89a9a0001e382022089e2e02a5e30538088a48e032de28404248974a0001e40914188b23a043de21816048e87604c5eb03060895582054de05d462060a1887c1a0001e3030628a2e9e0685e7040608d93a61389e609101c6c96a0001e00007830304107a10000f1030606107a50041f0c10404107950000f1c101061075d0000f1828308107c3010df0880910106c90000f3c1830e1052f0000f1c10106108a701d9f1090502101bd0000f1c2831a0f42b0000f500820210f7302a5f141810a145bd02e9f032d31418a041b2530341f0c385200d8fb0000f0e295081810c06c830000f2410104036310000f000030c107040006d0ed9d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t273 : (Cell.mk ![3,17,127,3467] ![3,17,131,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 66074322148083 (by decide +kernel) t271 t272
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t274 : (Cell.mk ![3,17,127,1733] ![3,17,131,3463] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x61820e08000da0001b6020202008bd0000f20203040089b0000f0c20202008db0086f00ca50c082060094300def24205020085d0000f016930c107040006d0000d2008616009fd01c1f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t275 : (Cell.mk ![3,17,127,1733] ![3,17,131,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 8830998023545 (by decide +kernel) t274 t273
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t276 : (Cell.mk ![3,17,137,1733] ![3,17,139,0] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x7000050c30502007550017f0c1860a00757005bf241830c00761009ff00e331828104007510000f000059060c1801b340003c0000f0c18308006c50002f0c48306006d3009cf00e05202060a0070900f4f14083040007f0287d20089060077302cbf24205020085d030ff000032008616009fd0367f080820800d7903abf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t277 : (Cell.mk ![3,17,127,1733] ![3,17,139,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 2 4501677277297 (by decide +kernel) t275 t276
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t278 : (Cell.mk ![3,17,127,863] ![3,17,139,1723] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x14000dc005cc2020c10018f40003c3041c10018ac0003c0000c70410100187c0003c40608180181c0003c00014304041801904058fc5020c10001fc00037800198208085002df800078404286002d9800078404101002e4804ff80001e0604100169c0003c0104c50c0c08016ac0157c2080c10016540003c075149080c18015440003c5020c10001fc0003460608080173c09c3f840c083002818001f8208181002848023f8c08082002888045fa20c0860028d8067f8089a9210183002a88093f8a041820003f80b5e8c0c101002e780d7f80f99c182030025180007800028c0c08300263802a78a041820003f80006d2c18308004550000f14083040007f0000d0c185080048b008bf01ab3241810a0041b0000f0c08304004ff0203f041820e000710000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t279 : (Cell.mk ![3,17,127,863] ![3,17,139,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 22026213394083 (by decide +kernel) t278 t277
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t280 : (Cell.mk ![3,17,127,431] ![3,17,139,859] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t281 : (Cell.mk ![3,17,127,431] ![3,17,139,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 8831004312391 (by decide +kernel) t280 t279
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t282 : (Cell.mk ![3,17,97,431] ![3,17,113,0] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t283 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 2 9037150158955 (by decide +kernel) t282 t281
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t284 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![4,1,1,1] ![true,true,false,false]).safe := unpacked 0x5020c1000fc40003c506042800ff40107c304181800f7c0003c00016840428006ee0001e2050808007160083e010aa10a0404006e20001e38306080075201bbe48302140083603fde1810608009fe0485e082080c000a6050da2810c1400d460595e0820208000c2061db818208001eb0000f000050808202000650055d808206000e9800078410302000e7800078042a840410100032804ce8410104000ef806eff0820304001b70003f0410406001bb0047f008b50808202000650000d1018206001b10000f1810104001c90127f1c10104000670325d2408606001f70369f080850c0026b03adf81420500159800078000284041040002c802aef08301060028d0000f0c10602002930047f008b51808306002870000f08082080005900e3d1420304002a10127f0c20206002dd0204f0410406000530000da18082001328000780002c1830a002410000f0c185060023b0000f0c083060024b0083f00c7504103060025900dbf0808208000590000d0c28302002390000f0410406000530000d2408606001f70000f080850c0026b0284f0410104000610554d080820e003470989f08382020006b0d1fd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t285 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![4,1,1,1] ![true,false,false,false]).safe := powerPair 1 t284 t283
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t286 : (Cell.mk ![3,17,137,6947] ![3,17,139,0] ![7,1,1,1] ![true,true,false,false]).safe := unpacked 0x5c1891213e0d0000f541851413d330000f182830e13b950000f00005181821213ef100dffa0490609a2880007aa1409209a2e8020fa41828909a1a80007841c407099ec8000786284070998080007982810409a5b80a8f80caa9a14086098b180007980880209c0f80f6f8a105890954380007a804101087b9800078a0c0850a2de81ee78a0c5020d92982107861c29006c7d8000780002c840614076e20001e20502140775a0085e3860a100782e010de1830e18076720001e203060c0732a0001e3050c0c079e202a5e4840a100876a032de21402240a26a03b5e043ca10302180d9060465e2810608000fe0e65b408085010a78000780002d0808506021490003f10311060210d0000f14502020215900e1f0c3820c020ef0000f2818202020270000f3010f0201e4d0000f1018806021c101f1f000053820b0c028750249f14083040007f0000d24101040363102d1f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t287 : (Cell.mk ![3,17,137,6947] ![3,17,139,0] ![8,1,1,1] ![false,true,false,false]).safe := unpacked 0xa4870a0c1fb320007e7090e141fb3e008fe50202201fbe60117e38506041fb2e0001e784101c1f94e0001e0000a5030c0c1fcc602d7f490214303de940003c90410883ebb4011fc4241408406f408ebc70a0c683d0ac0003d402080843dcc0b0bc5060428516f40c1bc50628106c94c0d2bc30e1480363ec0003c0f4864010a181dd920001f4304160eeab0000f200850c0eec90041f0085100001544010a0eed500f2fe21106101dce60007e584220c1dcf6008fe0116288308181dcce0001e30416101dd4601c7e000030418083b78c0003c20208303b79400ffc70404103b7c4020fc30e08083b7d4031fd40814183b824042fc20c04283b7640003c064c4a0650203b864069fc00004b0818a83bbc411c3c3080c283c36412d3c000060385140ebc10000f1c4070a0ebd50042f48203100ec0b0086f18c86060ec6900caf010e114505060ebb10000f2c211080e9e70000f0000114487060ed6501bef000018080830730a80007860821d072e78000790101010730d8042f8c1810a0731f8064fba54088072c9800079a2428107274800078608203071a88000780ec8900470706fe380007800008610185073568122f8e1418d07a1584d5f80000a804101087b98501f8a0c0850a2de8523f800008a0c5020d929854ffc89043c1ac1e0001e385082c1ad0e0085e78410281aeae010de60308081ab6a0001e50208241a48e0001e02a42503122c196e20001e000035060c382c5940003ca060c282c6a4010fc70c20482c47c0003c90e14082c84c032fc5022c182cf14043fc71218302dc74054fc50224582c14c0003c076c460c04602f7bc07bfc000078c2440103a9d8001f8c1848803a9e8023f922008b03a9280007921830903aa68067f8a0c30403ae88089f863030a03a7380007981808b03b4f80cdf9e0c10d0399e80007860820303d0a8111f8814209043c78133f81558a00c3050515d815ff861c29006c7d83847800008921af082050203a130000f0c1040a03a150047f102811003a030000f341820803a1f00cff044040c039ef0000f1c3030403a630157f0c1870c03b39019bf1018306039950000f182860603cf10223f2420508043b50267f10a01120513502abf02ef103035081810c06c830317f14083040007f0000d2410104036310000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t288 : (Cell.mk ![3,17,137,6947] ![3,17,139,0] ![7,1,1,1] ![false,true,false,false]).safe := powerPair 0 t286 t287
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t289 : (Cell.mk ![3,17,137,3467] ![3,17,139,6917] ![7,1,1,1] ![false,true,false,false]).safe := unpacked 0x850310016f90000f1810a06017090040f2818802016f70000f2008502016eb0000f1c302140170f010cf0c10606016bd0000f2080508015c50000f1c182060179501d8f021c514083040007f0000d10284040142f0000f02b81 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t290 : (Cell.mk ![3,17,137,3467] ![3,17,139,0] ![7,1,1,1] ![false,true,false,false]).safe := primePair 3 66074322148083 (by decide +kernel) t289 t288
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t291 : (Cell.mk ![3,17,137,3467] ![3,17,139,0] ![6,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t292 : (Cell.mk ![3,17,137,3467] ![3,17,139,0] ![6,1,1,1] ![false,true,false,false]).safe := powerPair 0 t291 t290
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t293 : (Cell.mk ![3,17,137,1733] ![3,17,139,3463] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x1a20085006128000786180820062d80217900428a00608800079610104006448065780002f0c1010400a7b0000f080820600a750000f0c1840400a630000f143860400a390000f101820200a7f0113f200820600ae70157f019b51c1040a00bb901aff14083040007f0315de0c1030049280007862c0860047c8000786101010046d80007800028604103004a1806ef8a041820003f80006f1828104008230000f041010c008150000f043050200827008bf1438502007eb0000f0113514083040007f0000d2008906007730000f24205020085d01aff2008616009fd0358f06f51 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t294 : (Cell.mk ![3,17,137,1733] ![3,17,139,0] ![6,1,1,1] ![false,true,false,false]).safe := primePair 3 8830998023545 (by decide +kernel) t293 t292
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t295 : (Cell.mk ![3,17,127,1733] ![3,17,131,0] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x5c3061005cdd0000f300820805d0b0040f184030605cd10000f141810605c6f0000f0c1840605d41010cf1c3080e05b790000f5008212058150000f1890f0405eb701d8f10a0112051350000f02605081810c06c830274f2410104036310000f0c107040006d0000d3c1820801af30000f03871080820800d790000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t296 : (Cell.mk ![3,17,127,1733] ![3,17,139,0] ![6,1,1,1] ![false,true,false,false]).safe := primePair 2 4501677277297 (by decide +kernel) t295 t294
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t297 : (Cell.mk ![3,17,127,863] ![3,17,139,1723] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t298 : (Cell.mk ![3,17,127,863] ![3,17,139,0] ![6,1,1,1] ![false,true,false,false]).safe := primePair 3 22026213394083 (by decide +kernel) t297 t296
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t299 : (Cell.mk ![3,17,127,863] ![3,17,139,0] ![5,1,1,1] ![true,true,false,false]).safe := unpacked 0x306060800ba20001e3040c1800bb60083e203040c00c0e010be0000a182020c00c8201bbf49080c18015440003c60608080173c011fc3041c10001b406b360306080088a0001e184060c008920083e1830404008860001e0000a5830610008aa01bbe1830a10009160243e1820e08000da0001b41810a003fd0000f004150c10606003df0000f1c18304003a90000f0c107040006d0000d241810a0041b0121f0c08304004ff030ef041820e000710542d140860a006a30586f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t300 : (Cell.mk ![3,17,127,863] ![3,17,139,0] ![5,1,1,1] ![false,true,false,false]).safe := powerPair 0 t299 t298
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t301 : (Cell.mk ![3,17,127,431] ![3,17,139,859] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x7043050e003050000f140860a003130047f00005140820200335009ff14083040007f00e3da3820808005ea0001e2810608000fe008fa3050e08006020117f010306002d70000f0818308002cf0000f00005102840a002b30000f14083040007f0000d1420304002a10000f0c20206002dd0165f041820e000710000d080850c0026b0000f04271 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t302 : (Cell.mk ![3,17,127,431] ![3,17,139,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 8831004312391 (by decide +kernel) t301 t300
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t303 : (Cell.mk ![3,17,97,431] ![3,17,113,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t304 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 2 9037150158955 (by decide +kernel) t303 t302
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t305 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t306 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t304 t305
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t307 : (Cell.mk ![3,17,97,431] ![3,17,139,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t285 t306
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t308 : (Cell.mk ![3,17,97,211] ![3,17,139,421] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0xa0006e0000a38502080022a0057e1820e08000da00dfb820e08000da0001b060c18003ec0003c00fd43060c28003c40003c3041c10001b4000343020c1800404036fc50208180043c057fc1060838001c4095b780002861408300074800bf8a041820003f802de8a041820007280007820c107000388000686080820006f80007860c2810007780b5f8404107000928224fd1420208001850003f08203040017b0000f1c10104000670000d0c203040015d0000f0410104000610000d080820e001250000f08382020006b019bd066c306801 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t309 : (Cell.mk ![3,17,97,211] ![3,17,139,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 22025942860177 (by decide +kernel) t308 t307
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t310 : (Cell.mk ![3,17,149,431] ![3,17,193,859] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0xc40410300074c000bc000168818101000e6800078410302000e78023f8410104000ef8072f80001820c18200051809eef000030c10302001af0000fe0000618206040035e002fe00b6a281060c0014e0195bc10a042800664000fc0000c016d430214080068c01bfc5020c180029c0003420604280069403dfc4060818006c40927c0000f040c08006bc0003c000142060428006940003c4060818006c40263c0370c1060c100028c03c346040410007240f57c10a0418002b4166b49021818007dc177bc2021430009ac188bf1c28104003370002f00005c0001c10c143800c140003c0000c502182800c4c01bbc02c94502080800cd4031bc3021408002240003460a1c1000c040003e020610005ce0001e0000a3820808005ea00abe1810a04001120133a3050e080060201bbe024261830214001160643b880c1060014a8000786083010014980007c18083001468000780001860830100149802a7804c28c041830014380007800018a101820015080c77c0c184001678000780202860428100044802a6d08142000aac0003c000143021408002240003440a102800acc0267c05d4c5080c1000a840003c30604280022c07374308081800b740f8fc2060c08002541e3370c185060023b0002f000050c083060024b005af041030600259009ef0c103060009700e2d00003c3120430007f40003c00014506240800824016bc306141800874027be8a0c0830011980007860c2830010e8000786081830004b8045e8000186141810011c80e2ff0c18106002510003f00005e1830a0c004760007e008ea181060c0049600b7e082060c004b201f5e027c61850604004720001e1830214001160001a10306040012a03b5bc10c0c10007cc000fc011d46060820007ac0003c3040c180025c027f6020818003a60001e0000b030202001cd0000f004150820604001cf0055f0c10306000970000d0820208001df0132f025931810104001c90000f0818302000950000d2408606001f702f5f080850c0026b089af0c182060009d10aed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t311 : (Cell.mk ![3,17,149,863] ![3,17,193,0] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x280019800bb800019408082001b68000780002f000331c10104003550017f005b5080820e0035f006ff0c0850200089014ad085020200371018ef000031c18304003a901e6f0c1810a0008b022ad241810a0041b026ef0c08304004ff02b2f08183020009502f6d140860a006a3033af0c182060009d037ed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t312 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 8831004312391 (by decide +kernel) t310 t311
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t313 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![4,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t314 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![4,1,1,1] ![true,false,false,false]).safe := powerPair 1 t313 t312
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t315 : (Cell.mk ![3,17,173,431] ![3,17,193,523] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x4000540000400004000040001c0000410c0c10007cc01e7c0000400014000042021408002cc03e761820808003ce0003e0000a00003c000c430410100079c0003c016d70410100079c0003c00014015042021408002cc035f46060820007ac0623c0000780000800008015a8808206000e980007d101040c001d30003f004710808502000b30000de0006a20604040039a0001e00b621010a04001660001a1040c080039e0167f440c080800734000fc2021408002cc011f420818100073c022fc033c420808200077c0bf3e020820007040003c010141041018006ec0003c2021408002cc00034037044060818006c40003c60404100072404d3c000068808206000e98001f8a04183000538023ed1030202001cd0000f1408306000a70047d0820604001cf008bf0820208001df015af0418304000a30000d1810104001c90000f022610428106000ad023ad (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t316 : (Cell.mk ![3,17,173,541] ![3,17,193,643] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x2301040c004be0001f18082060025f0001f004550000114301040026500b2f1408306000a700f6d8000380000840c1810012b8014f80000d00007001710c1810600251002bf0000500001e1030604004ae0001e183020c004a20001e0000a013e2281060c0014e0167b0000100157041830a002410000f830614004820001e007e2000021830a0c004760001e0230b830a0c004760001e0000a00a82281060c0014e0001a181060c0049603b1e082060c004b20857e00003450c0410009940003c1040c18009640003c022c41060c100028c027f6800188a0c08300119800078a041830005380006860c2830010e80007c1830a002230000f0c083060022d003ff008351418106002330097f1408306000a700dbdc283120020b0000f000051408306000a70000d1418902002090000f0c185060021d00dcf023f10418304000a30000d0c2830200239037afc4810c001fd0000f000051418902002090054f0c185060021d0098f0418304000a300dcd0c28302002390120f016410428106000ad0bd6d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t317 : (Cell.mk ![3,17,173,431] ![3,17,193,643] ![6,1,1,1] ![false,true,false,false]).safe := primePair 3 39618395242999 (by decide +kernel) t315 t316
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t318 : (Cell.mk ![3,17,173,647] ![3,17,193,859] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x100015a0006200002000020000e000021840a100057a00f9e0000218308140058a01a9e0000a10306100059e0259e0000300005800038000088142030015280007f1028406002a50003f0047100c851420508002ab00dcfe205080c0054a0007e0000a2840a100055600b7e013e220508140056603d1e0000301820c002950000f004150c10602002930000f009911808306002870000fc18202002810000f000051808306002870054f009811420304002a1019df0418304000a305a5d0c20206002dd05e9f000010428106000ad0641d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t319 : (Cell.mk ![3,17,173,431] ![3,17,193,859] ![6,1,1,1] ![false,true,false,false]).safe := primePair 3 8831807521387 (by decide +kernel) t317 t318
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t320 : (Cell.mk ![3,17,173,431] ![3,17,193,859] ![5,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t321 : (Cell.mk ![3,17,173,431] ![3,17,193,859] ![5,1,1,1] ![false,true,false,false]).safe := powerPair 0 t320 t319
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t322 : (Cell.mk ![3,17,149,431] ![3,17,167,859] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x841c2810019d8000f800008e140820019b800078000280000f00031041010a0032b0000f000010808502003290000f00001140860a003130000f010b5a04305001898000780002802a88a041010019a80c4786081830004b80006f0a041000cdc0003c0001602140800ca40003c502182800c4c0003c02114502080800cd40263c3040c180025c04c7405d478a1c1040017c800078023a802d88e082020017a8000786081830004b80006f0818404002e30003f1010308002e70047f000051c10404002f5009ff0c10306000970000d012711828704003010232fb8308140058a0001e0080a10306100059e00a9e2050814005660001e182060c0012e0001a024622840608005420001e184040c005ba02f7f06020c0051a0001e0000a1820c040052600a9fc1060c1000a0c000fc306080800a040003c022d46020c1800a1c027fc3040c180025c05ef45080c1000a8406ffc308081800b74080fc091c68e082020017a800078c14382001808023f860c085000458000686101030016e8000780898840c1810004a8093ec0c1810012b80007860c083001288000780002f041830a002410000f0c185060023b0000f008b50c083060024b009ff041030600259017bf0c10306000970000d0c28302002390000f024710818302000950000d2408606001f70000f080850c0026b02e3fa2831204004120007e1810a0400112008fa1830a0c0043a0117e185060400472019fe1830214001160227a10306040012a02afb46060820007ac0003c3021408002240003420808200077c0003c30604280022c033f78404104000e08001f80002d0410406001bb0003f1018206001b10000f0c1810a0008b0000d1810104001c9012af0818302000950281d2408606001f702c5f080850c0026b04a4f04e81 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t323 : (Cell.mk ![3,17,149,431] ![3,17,193,859] ![5,1,1,1] ![false,true,false,false]).safe := primePair 2 13297761910941 (by decide +kernel) t322 t321
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t324 : (Cell.mk ![3,17,149,863] ![3,17,157,1723] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x10c140801a840003c00fc460a041001a740003f05020800d3a0001e00822281043000d0a0001e00002601040c00cf20001e0310b408218006850000f3008206006790000f0000500991e082020030f80007880c10300303800078042a804c88608083003208056f86042810004480006d000370410314006650000f0818a0a0065b0000f2828302006530000f30082060067900e3f00005e182061800bf60007e1030c1000be60001e3040c1800bb60001e203040c00c0e019fe0226a182020c00c82024fe1810a0400112054da05d4381041000b3e0001e303020800b4e0081e286060400b560109e0000b42080c1001654000fc3021408002240003786441810029380007860c883002948023f8045aa20c0860028d80007860428100044800069210183002a88093f816908c0c101002e781737860c0850004584d3680000c90a18180133c0007c0001400006030614009260001e00822304060c0093a00abe00002106080c00946015be01e2b40001c4060c280124c005fc6080c1801274016fc20c10180128c027fc0001403dc460604180131c0843f0a1028012040003c5081408011fc0003c0210440a0458011a40003c0371680018960c1840022a80007860c2840024580a5f80000860c0850004580006d00037042810a0040f0000f0c0850200419005bf1408506004090000f00005e0830418007ca0007e2810608007e2008fe0116a2830214007fa013fe1820c0c007be0001e043c23830608007520001e1830214001160001a4830214008360575f830404008860001e0000a5830610008aa00a9e1810a04001120131a1830a100091601b9e1830214001160241b408506004090000f00415141810a003fd0000f0c08502000890099dc0c203001e88000780002d1018304003c70003f0c08502000890000d0c10606003df00e0f1c18304003a90000f0c1810a0008b0245d241810a0041b0289f043110c08304004ff0bebf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t325 : (Cell.mk ![3,17,163,863] ![3,17,167,1723] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x700031000010c1820e003b9002bf0c10706003b30000f00001000051018304003c700dbf000010c10606003df0133f0c10306000970177d000018205080038f0000f00401000010c1040a003970068f00ac5e000622840428006ee0001e00b6a20508080071600dff440a101000e2c000fc011c68101040036d0000f0042500561080820e0035f0000f08502020037100aef0c103060009702c0d000011c18304003a90318f241810a0041b052bf000010c08304004ff0583f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t326 : (Cell.mk ![3,17,149,863] ![3,17,167,1723] ![6,1,1,1] ![false,true,false,false]).safe := primePair 2 8899979640981 (by decide +kernel) t324 t325
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t327 : (Cell.mk ![3,17,149,1733] ![3,17,167,0] ![6,1,1,1] ![false,true,false,false]).safe := unpacked 0x380000800ba82202030044f80007d04404060089f0003f004710808808008a500caf000011010110008ad0122f000012020202008bd017af00001e0000a203043001106002fe1821824010e20001e013e26090814010be0001e000024040608011360217e1840404011b60643e0000a00002181040c01286071be1810a040011207a3a00003028104008590000f1408206008530000f0818110008410000f00c910430502008270000f000058a04283003ed8000f800008e14085003f0802cfc308080801f340003c10a0c2001f4c0117c00006c088020078b0000f0c581100078d0042f008610808206007c3009af021851438502007eb022cfa202020800f920001e184040400f9a008fe085061000fa60117e101040c00f860001e0000a2870a0400fd6024fe02d621810a04001120a49bc00014005c430e202001c7c0003f0e202001c7c0003c0100400004710103001c4c0003c2061c4001c9c046fc0000460a041001d4405cfc00014000068001b8c143010037d800bf8a180820037b80007804f8862418300369800078000280000901030500384808ffd00031202060a007090000f0c0850200089005bd20089060077303e1f0000124205020085d09a1f2008616009fd0e0ef0c1810a0008b0e52d00001080820800d790eaaf0818302000950eeed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t328 : (Cell.mk ![3,17,149,863] ![3,17,167,0] ![6,1,1,1] ![false,true,false,false]).safe := primePair 3 22026213394083 (by decide +kernel) t326 t327
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t329 : (Cell.mk ![3,17,149,863] ![3,17,167,0] ![5,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t330 : (Cell.mk ![3,17,149,863] ![3,17,167,0] ![5,1,1,1] ![false,true,false,false]).safe := powerPair 0 t329 t328
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t331 : (Cell.mk ![3,17,173,863] ![3,17,193,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t332 : (Cell.mk ![3,17,149,863] ![3,17,193,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 2 13297761910941 (by decide +kernel) t330 t331
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t333 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 8831004312391 (by decide +kernel) t323 t332
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t334 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x14e0c04281b70c000fc9041c401b4fc0003d80a10281b8a4022fc90604101bfc4033fcf0608681ccf4044fc30410181e854055fc40a104821e3c066fd006182828aec077fc0001430e1480363ec08dfc2021408002cc09ef6e0849201ee780007860c30101f07802078c2c38201f1780427a40c20301edd80007820808201f5c808679a0c1820202e80a878c1430301e78800079210284021da80ec7810e288500890289a81187840428100059813be840c08603641815dff00035243010402b690017f144860202b6d005bf180821402b550000f281010a02b9900e3f180850202b310000f0c1850602a4f0000f182030c02bfd01aff1018c0602f5101f3f000050808502000b30000db028a040215b0000f20205140215f0041f1c28110021850085f1450202021590000f0c3820c020ef0000f2818202020270000f019553010f0201e4d0000f1018806021c101edf0808502000b30000d3820b0c028750278f241010403631054bf0b4d33c1820801af30000f080820800d790000f0428106000ad0000d140860a006a30000f0c7110c182060009d0000d080820e003470000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t335 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t333 t334
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t336 : (Cell.mk ![3,17,149,431] ![3,17,193,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t314 t335
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t337 : (Cell.mk ![3,17,149,211] ![3,17,193,421] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x214202000c680007800028404281000598029ed10104060017f0000f0808502000b30000d142020800185008bf08203040017b0000f01aa10428106000ad0000d0c203040015d0000fe0006a2030404002b6002fe1820214002a20001e083060800146013fb430e0808004dc000fe861c1010009b800078a04183000538023e8e080820009980007820c18200051800068a0c3820009c80ad78214083000568140e8610182000ae8162f81848d080820006140003c3040c180025c01076880c103000ba8001f86081830004b800068608183000b7800078410182000bd8067f840c1810004a800068610182000ae8000781100860c1030004e811a6f0a0410004540003c10a0418002b40003450208180043c0003c03244306081800274000343061408003bc0003c2020838004940597c2610f000050818308001670016fc000942060c200059c0003c2021408002cc016b43061018005840003c3040c18005bc04f3c0000c2080c10005ec0653f800028808203000bf800bfd10104060017f0000f1408306000a70047d14202080018500e6f012a30418304000a30000da203040c002ea0001e281060c0014e0001a182060c002de0001e019e60830608001460001a1040608002f6024fe085020c0015a05dbb42021408002cc000f440608080056c011ff80002f042830e0013d0000f0047508085060014b005bf0808502000b30000d0c1010a0015100faf01c931418704001390000f0428106000ad0000d0c203040015d0265f0c182060009d0000d080820e001250000fc1810a0008b0000d1830104000c10040f0818302000950084d0c10104000df00c8f0c182060009d010cd0c18502000ef0150f080820e001250194f01d830a261 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t338 : (Cell.mk ![3,17,149,211] ![3,17,193,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 22025942860177 (by decide +kernel) t337 t336
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t339 : (Cell.mk ![3,17,97,211] ![3,17,193,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 4570119929987 (by decide +kernel) t309 t338
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t340 : (Cell.mk ![3,17,97,101] ![3,17,193,199] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x2820c1820005180007820c182000518023e8a04183000538045f8214083000568067ef000350428106000ad0000f0c1030600097005bd0808502000b3009ff1408306000a70000f0818302000950000d0c182060009d016bd0c182060009d0000f03063031a10428106000830000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t341 : (Cell.mk ![3,17,97,101] ![3,17,193,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 26423177773247 (by decide +kernel) t340 t339
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t342 : (Cell.mk ![3,17,197,307] ![3,17,241,397] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x8000b80000800028610182000ae80007f000050c203040015d0017f005b1041060c000c700f0de00062002ea1010418001a60057a1820214002a20001f010418001a60001a1820214002a20081e010820820c180018e0001a2030404002b6031ff4304042800544000fc10418300031c011f440608080056c022fc033c43061018005840fabc30404100037c10bb4000060000e085061c0027a0001fc10a0c38004f4000fc011c6000020000e085061c0027a0053e000020102a000020830404001c602bba00003000051408304000e50000de0000a2810608001ca002fa00b6218704040026e0191e0830404001c60001bc0001430e0808004dc005fc10608080038c016f4027c45061c10004e4080fe083060006380006801f8f00035080820c000d30000d0c38202001370000f041060c000c70000d00e3114187040013900f7f0c10104000df018eda0418200072800068404107000928000782083850008d80007820c10100071800068086886080820006f800068e080820009980b2ff00005080820c000d30017da1010418001a60001a1070a0400232008fe0820e140023601cdfc000d42020838004940003c1041c280046c0003c10418300031c027f430404100037c083747040410004cc0947c0a54420214180052c2883f80002880c103000ba800bf8608183000b780007804f8860c203000b0800078c180820006080006e020808002fc000344060818005d40107e840c184000b3800078c041010005f800068608183000b78045f860c203000b0800078c180820006080cc680ee0c2830e0013d0000f000051418704001390000f1830104000c10000d1c10104001330000f011f108085060014b0133f0830602000c504a2d00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t343 : (Cell.mk ![3,17,251,307] ![3,17,293,397] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x38001af0000500171080820e001250042f000010c18502000ef009ad838502001190000f004010c18502000ef0054d041070a0011b0098f000010c1830a000f101ced1c10104001330212f00001081810600107026ad08085060014b02aef00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t344 : (Cell.mk ![3,17,197,307] ![3,17,293,397] ![5,1,1,1] ![false,true,false,false]).safe := primePair 2 13366212952297 (by decide +kernel) t342 t343
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t345 : (Cell.mk ![3,17,197,199] ![3,17,283,293] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x380002800b8820c1830007d8015ef000350c08306001010000d005b10418306000fb0000d14082060010f00b3f83060c001f60001a281040c0021e007fe01062103020c0020e03fbb0001780003800aa8000080000840c083000838000680000f000350818106001070017f0418306000fb0000d009f10c08306001010000f0c083060010100f7d04103020010d01f9f00001c18502000ef0000d0040114082060010f0000f0c28106000e90000da0410300087800078614083000748020e80428e0c2810007780006860c185000788000786140830007480006860c28100077800078086086041830008080907860c18500078816ce80000c18202000e30000d14082060010f0000f0c10104000df0000d00c710c08306001010000f0830602000c50000de08206040021a0001e008ea30104040017e0001a103020c0020e0001e281040c0021e01c7e306020800182024fbc000143060c28003c4005fc3061408003bc0003c60c041000304000343020c1800404038fc20c1808003140a4b40b5845020c1000394113778001a820c10100071800bff000350418202000e30000f080820c000d3005bd041060c000c70000d0c10104000df0000f0c10104000df0182d0830602000c50000d020a11408304000e5021ef (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t346 : (Cell.mk ![3,17,197,199] ![3,17,293,397] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 30958396899605 (by decide +kernel) t345 t344
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t347 : (Cell.mk ![3,17,307,311] ![3,17,389,397] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t348 : (Cell.mk ![3,17,197,199] ![3,17,389,397] ![5,1,1,1] ![false,true,false,false]).safe := primePair 2 9037955465497 (by decide +kernel) t346 t347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t349 : (Cell.mk ![3,17,197,199] ![3,17,389,397] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0xe0006a002e6203040c002ea0001a203040c002ea0001e182060c002de0001a182060c002de0001f030610002ce0001a182060c002de0081e01087018206001750000f0c203040015d0000d0c103060016f0000f10182020015b0000d010d30c18406001610000f0c18406001610165d08085060014b0000d0c1010a001510000f040410838502001190000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t350 : (Cell.mk ![3,17,197,199] ![3,17,389,397] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t348 t349
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t351 : (Cell.mk ![3,17,197,199] ![3,17,389,397] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0xe000060000a1820214002a20001e30104040017e0001a2030404002b60167e00006183080c002c20217e306020800182029fbc000d46020808002fc005f78001a8c041010005f80006861c1010009b802df8a0c3820009c807d7809f18c180820006080a96e3060208001820001a382020800266008de1010a0c002960441e1060c040018a07efa185020c001d20877bc000d41060c18003ec0003c3060c28003c40003c0000c30a0418003a402cf78001a86140830007480007861408300074802de804f9860c281000778059f86041830008080f77860c1850007881196e0004e0000b80013800b282081810008680157840c0830008380007820c10100071806e68a04103000878090780001f0000300005080820c000d3002bd041060c000c70000d14082060010f0000fe0000a1010418001a6002fa103020c0020e00b7fc000178001a820818100086800bf840c0830008380007820830600063805b68a041030008780ccf80ee986080820006f81746c18202000e30000d0c1830a000f1003ff008330c18502000ef0000f0c10104000df0000d0c0830600101011ff0830602000c50000d1408304000e5064bd1408304000e50000f1c28104001150949f0838502001190e0cd00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t352 : (Cell.mk ![3,17,197,199] ![3,17,389,397] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t351 t350
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t353 : (Cell.mk ![3,17,251,401] ![3,17,293,599] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0xa000661830a0c004760001e283020c004660001e38502080022a0001b43061418008ec0003c1040c0800434011f7020c18008b40003c50208180043c000343061418008740003c1040c0800434000345060418008cc0433c70a041000454076f4087ce408606001f70000f1c28104001150000d00863141890200209009af0818106001070000d0820208001df0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t354 : (Cell.mk ![3,17,251,601] ![3,17,293,797] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x60000a20304180052a002df06020c0051a0001e0080600a8a1820c040052600d1e08206040021a020db800028a0410300087800b6f00033e00006002ea1820214004ee0085fc000cc005d43040428009dc0003c50208180043c01bf4306080800a0404e7c1040c0800434000346020c1800a1c086fc70a0410004540ea740000f0000700165000030c083060024b003ef0c18106002510082f18082060025f00c6f850c04004d20001e007e600a6a281040c0021e0001a2860208004ca0001e08206040021a0001a301040c004be0001e38502080022a02efb43020c180092c000fc306041800944011fc1040c0800434022f460208180097c033fc70a041000454044f4055cc2021430009ac10c3c5080c1000a8421d7f000051438208002f90016f1c10404002f50000f0418306000fb009ed818308002cf0000f00003000050c08306001010068dc0001c308142000af4005bc0000c0001708142000af40003c0100c015143020c180040401a34306102800b1404bbf000030016700003003e50c08306001010000d1420508002ab0000f102840a002b300daf0418306000fb0000d1010306002d70380f00003a2020610005ce0001e3820808005ea008fe1830a04001de0117b4508142000aac0003c40a102800acc011fc3061408003bc000344040c1800b5c033fc0788c3060c28003c407db60c041800a340003c01014304180800a4c0153c6020c1800a1c0003c1060c18003ec037340480e8604183000808001ed0c08306001010000d1430104002650047f18082060025f0000f0418306000fb0000d015a3080850c0026b016ef0c1830a000f10000d1420304002a1032af0818106001070a62d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t355 : (Cell.mk ![3,17,251,401] ![3,17,293,797] ![5,2,1,1] ![true,false,false,false]).safe := primePair 3 4501941518913 (by decide +kernel) t353 t354
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t356 : (Cell.mk ![3,17,251,401] ![3,17,293,797] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t357 : (Cell.mk ![3,17,251,401] ![3,17,293,797] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t355 t356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t358 : (Cell.mk ![3,17,197,401] ![3,17,241,797] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t359 : (Cell.mk ![3,17,197,401] ![3,17,293,797] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 13366212952297 (by decide +kernel) t358 t357
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t360 : (Cell.mk ![3,17,223,809] ![3,17,241,1201] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x30c20306004490000f80c182002228000780001861018300224802af804ca960c1840022a8079f8a0418200072809be8a045830023180bdf820c1010007180006e0000e082120c0084e002de10906040084a0001e0000610104240085a0165e0000bc3040410010fc000fc011cc2020848010b40003c027d45020c100039402cf7000251408304000e50000d241810a0041b005af1408506004090000f0418202000e30000d0c18202004430327fa2810608007e20007e2810a0c00812008fe0830404001c60117a183040400886019fe022674b060c20011540003c20208300034c011f45022c180118c022fc10418300031c00036920c0850020d80007840410600069800068a04283002048000782083060006380006860c101002218089f8135186080820006f813f6d1408304000e50003d1420214003770047f0c18208003a1008bf0418202000e30000d01133838202003590000f04107040035b0040f008451408304000e50000d1c10104003550000f1c28104003370000f0418202000e30000d01a8328101040036d01bcf0c10104000df0000d1818406003d1036bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t361 : (Cell.mk ![3,17,223,1213] ![3,17,241,1613] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x7000030418202004fd0000f0c10112004eb0000f000030c08304004ff00b3f00005c60604180131c0003c011943020c18013040003c90a18180133c027bc60404100144407b7c10608080038c08c740000c70a2420015740a27f800198c0c101002e78000780001c04286002d9800078a18181002d580007804218404101002e4804c78000284041060006980afed0003700003041070a005770000f0838512005650000f080820e0058100b3f00003101820200593010bf00005c40608080164c0003c0119420208300034c016b460604100169c0807c60c0c10017440fa3c10418300031c000340000e89080c00aae0001e008260000b83220c00a520001e203064400a5e0081e010860130a484060c00aa20159e1010418001a60001a191060400a4e0001e302020800a220001e0820c180018e0001b818106004c70000f004150c08306004c10000f2428606004cf0099f18101040051100ddf041060c000c70121d016531c289080055d03e2f0c10104000df08aad (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t362 : (Cell.mk ![3,17,223,809] ![3,17,241,1613] ![5,2,1,1] ![true,false,false,false]).safe := primePair 3 26526529619101 (by decide +kernel) t360 t361
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t363 : (Cell.mk ![3,17,197,809] ![3,17,211,1613] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t364 : (Cell.mk ![3,17,197,809] ![3,17,241,1613] ![5,2,1,1] ![true,false,false,false]).safe := primePair 2 9003864162501 (by decide +kernel) t363 t362
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t365 : (Cell.mk ![3,17,197,13043] ![3,17,199,26083] ![5,3,1,1] ![true,false,false,false]).safe := unpacked 0xc30610181730c000bc000146100c1817344016bf840458f02e448000780239963c08502e3e8000780002e181063c0b8a20001e008ca7810a0c0b8ee00b5e182022c0b94e02a3e60104100ba160467e000063030e0c0bbae0517f4e02184816cac000ff8202180b5de0001e28704040b5f60083e010aa1010c140b5ca0001e483060c0b63201bbe40712380b69602d1e0358660906040b5420001e78202080b88e0409e68212040bec60a2fe00007a40c10a02c818001780002f28103080480b0003f1850206048130047f008b51c286140481d009ff0818404048070000f3c301100485b0127f1c30610047890000f202030c0492b01aff2428302046010000f023730000581810301cf28000780209901030201cf5802af8c0818401cee8000780001f101c300e5040003c3080c100e5e40107c0214c20808200e69c0267c40a04400e80c073bc30418200eb34084bca060c280f16c095bc0000f1c3020e0392f0002f02f45247030e03f7d0308f181850204c5505abf1808202000bf0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t366 : (Cell.mk ![3,17,197,26099] ![3,17,199,0] ![5,3,1,1] ![true,false,false,false]).safe := unpacked 0x39112049c2aa0001e4820e449c2d20083e0000b4083304e1130000f04281064e1430041f00855601850e4e0f50000f444810a4e14b00ddf3c182084e1af01baf34103024e28d01fef3808b064e4150242f1c302084e74f0286f24182024edb502caf0c287044e0f10000f0000568190104fa3b0366f402841052d6b03aaf0818a125936f03eef8810c1495e820001e5830e0c95d9a0001e484121495f2a010fe883080c962860197e60d0608968c6021fe786280c9755602a7e032ea30a040495c1a0001e7010430929060001e28404288c31a0001e4060e087f72a0001e484161098ef60577e50b0618cbebe0e63e7840c3865eee0001e0f7264830a0432f7a0001f8e141840735e80017861c28307362802378a0c2030735b8000780001d0310101cc420001e30604281cc7e0085e010c658302141cd060135e40404041cc360001e482060c1cdc60409e48d04181d0d20491e00006505060c1d7560541e1810c0c1e41205c9fd0624083761c0003ca0a0c48376240107c9021438375bc0003c3062828376840327c9101c40377ec0437c5080868374e40003c1041c2836ebc0003c0764c6041c3037b5c07b7c80238303619c0003c80c0c18394fc09dfc91a14503fa7c178fc90624484c684189fc0000c906140865ef419ffc1b0d7c106020871d0000f1808322086f50000f241820c0871f0084f4418312086d70000f2428412086630000f2008912087350150f1418118088d30194f2c38202085a30000f242830c08c0b021cf02603140831007f4b0000f2418706098c902b8f02fe518181040cbd10312f1808202000bf123ed (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t367 : (Cell.mk ![3,17,197,13043] ![3,17,199,0] ![5,3,1,1] ![true,false,false,false]).safe := primePair 3 35701391386029 (by decide +kernel) t365 t366
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t368 : (Cell.mk ![3,17,197,6521] ![3,17,199,13037] ![5,3,1,1] ![true,false,false,false]).safe := unpacked 0x70428606031270003f0c0850c0312d0047f1430306031210000f1818308031190000f1040306030fd0000f1418406030d10000f1820208030710000f241810a0313901dff202032202f830000f02673027b5181850e02c690000f1808202000bf0000d18089060260f0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t369 : (Cell.mk ![3,17,197,6521] ![3,17,199,0] ![5,3,1,1] ![true,false,false,false]).safe := primePair 3 13266082345679 (by decide +kernel) t368 t367
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t370 : (Cell.mk ![3,17,197,6521] ![3,17,199,0] ![5,2,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t371 : (Cell.mk ![3,17,197,6521] ![3,17,199,0] ![5,2,1,1] ![true,false,false,false]).safe := powerPair 1 t370 t369
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t372 : (Cell.mk ![3,17,197,3251] ![3,17,199,6491] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x3818306013ed0000f142020e014210042f084840c013af0000f0000504186180147500def0c38502016190122f1808202000bf0166dc040410046840003c80618080470c010bc30a0c18048ac021bc032949060c100457c0003c6020808002fc048b6f0c3820200e570003f1c1010c00e4b0000f081870400e59008bf2c1830800e8700cff01135140820e00ef90127f1808202000bf0000d201830800e270000f201811600fbb01f6f0c28f0e012d103a0f058e3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t373 : (Cell.mk ![3,17,197,3251] ![3,17,199,0] ![5,2,1,1] ![true,false,false,false]).safe := primePair 3 66143574300997 (by decide +kernel) t372 t371
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t374 : (Cell.mk ![3,17,211,3251] ![3,17,211,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t375 : (Cell.mk ![3,17,197,3251] ![3,17,211,0] ![5,2,1,1] ![true,false,false,false]).safe := primePair 2 26594710126785 (by decide +kernel) t373 t374
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t376 : (Cell.mk ![3,17,197,1619] ![3,17,211,3229] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x18808382005e5800078c10107005e7802378418186005f48045780001900428a006088071780002f0c142002d740003c20e182802d940107ce020c1802e340217c0324c60a101802d5c0003f0c2030400b110000f101820e00b030000f081840600b15008af104820600b2300cef00003182840600b570126f016a51c1040a00bb9029ffe0820500555800078c143820055e8020f80429804ca8a042830054c800078e181040051880007841c40100578809af80001f4082020074f0000f1828104007510041f00005a1030e2000e4e0007e483061800ec201c1f430104006f70000f1808206006f10000f008552418306006cd0000f18281040069d0000f1828602006fb0121f028931418404007cf029df1c1830c0095f02e3f1830104000c10000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t377 : (Cell.mk ![3,17,197,1619] ![3,17,211,0] ![5,2,1,1] ![true,false,false,false]).safe := primePair 3 48516495838345 (by decide +kernel) t376 t375
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t378 : (Cell.mk ![3,17,223,1619] ![3,17,241,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x6601040c00cf20001e0000b8a0a0c00caa0001e000074181060064d0000f004132828302006530055f00ed50818a0a0065b0101f18281040069d019ff041060c000c701e3d1828602006fb0227f000031418404007cf027ff1c1830c0095f02c3f0c10104000df0307d2c2020800c89034bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t379 : (Cell.mk ![3,17,197,1619] ![3,17,241,0] ![5,2,1,1] ![true,false,false,false]).safe := primePair 2 9003864162501 (by decide +kernel) t377 t378
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t380 : (Cell.mk ![3,17,197,809] ![3,17,241,0] ![5,2,1,1] ![true,false,false,false]).safe := primePair 3 13263133738561 (by decide +kernel) t364 t379
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t381 : (Cell.mk ![3,17,241,52201] ![3,17,241,104399] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x1810c12116170000f3048a04115ff0000f3008208116510085f00005a184060822bce0007e602060c22d660249f80850e114c50000f1828602114dd0041f1c10302114b90000f00c952060608114350000f2c304161136b0000f181810c115190165f2008802111e90000f1c1850210b890000f2050b06118210399f24685140fe9f0000f2418912131a10421f0465300005 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t382 : (Cell.mk ![3,17,241,104417] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x14443133b2468000780001840428a3b270802b780002b0084843b2828057786184833b2bb8079780001a430f073b2fa80a5786182063b3f380c77d808e02764690000f004033808508764570000f009854c1011c7646b00acf1420b067643b0000f2c30c02763cd0000f000038385093b138800078a1070a3b1418020f80002c88082cec4860001e5091010ec4b20085e010ca70a1220ec4c20135e6050838ec52e02efe4041630ec4560001e03fe6583060cec61e0427e4830814ec2fa0001e8862608ec9120855e2860220ed6260c81e000065840a10eefae0d31e0000bd87360ce7ec20001e0000ad831214e7e8a0001e20b0e6ce7ece0135e4850808e7e720001e9850808e80160245e391140ce830602cde286061ce7ce20001e18c1018e70020001e0464618a0c0ce8996048de0000a6090230ebc720541e6050610f22ae13a9f21818f392b18000780001a024303392c0802b7e7821e18e4a6a0001e7860624e4a3a0001e3031e08e4abe0115e2860c24e4b8a02d1e00006403080ce4d4e0381e790062ce50220409fa20c38f391a3800078a0c389390e38000792180943927380457922060338f468000780001c284033814e800078a0410a3815980207942018c3814280007900c6073813b800078e0c10a3812c800079e140823816380a87ae18383381cb80ca78c10587380fc80007920c71537f538000790182023829b81307815219828109388ec815c783352b21408937c2b800078e0c281362b7800078c04704395a883837800019e081863fba688bb7861c7864c79688dd78c14a8365f7c88ff7f51083c1160c54000fc308442160cdc011ffc10704583030000f004251c10104582fd0000f107820e58307009af30c0902582830000f140820e581ff0000f48283065838701f1f4c28f025803d0000f1430710586b10279f00005a50b0208af3ee0007f03180a55f7b0000f602860255f6d0000f143010c55f610000f184040c55fb500c9f2c3881455ee30000f5830c0c55d3f0000f1c1860455a2f0000f4c3060a553ab0000f021d5240830c5470d0000f14083045608f0275f402841052d6b0000f061530818a125936f0629f2420b084c77b0000f285830c65f5f06b3f3c2061c32f770000f0000300005 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t383 : (Cell.mk ![3,17,241,52201] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := primePair 3 39686842193853 (by decide +kernel) t381 t382
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t384 : (Cell.mk ![3,17,239,52201] ![3,17,239,0] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t385 : (Cell.mk ![3,17,239,52201] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := primePair 2 22025401794789 (by decide +kernel) t384 t383
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t386 : (Cell.mk ![3,17,239,26099] ![3,17,241,52189] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x30e1408329cc0003c0100c5061c28329d40153cb02141832a340263c70a0428329a40003c0000c316042832a4c04d3c90e080832c0c05e3e4701060ca010000f004232c202060c9d90000f10186040c9790000f0c289020ca3700def30586020c8930000f00003e1408b061a780007960c09106192800079004107061b88042f8e080850618380007860c401061e88086f8a0c0860611f8000780ca99e04182062b580d4fa82418605f7380007840c20905924800078000182dfaf82840a07cdb0000f142050607cd50000f644040a07c810000f241860a07ced00c9f282860207dbd010df2418b0207c190000f3c18316078e50000f20203060728f0000f021d3140831007f4b0231f027752418706098c9028bf1408304000e50000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t387 : (Cell.mk ![3,17,239,26099] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := primePair 3 26491630963665 (by decide +kernel) t386 t385
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t388 : (Cell.mk ![3,17,239,13043] ![3,17,241,26083] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t389 : (Cell.mk ![3,17,239,13043] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := primePair 3 35701391386029 (by decide +kernel) t388 t387
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t390 : (Cell.mk ![3,17,233,13043] ![3,17,233,0] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t391 : (Cell.mk ![3,17,233,13043] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := primePair 2 4501664694499 (by decide +kernel) t390 t389
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t392 : (Cell.mk ![3,17,233,6521] ![3,17,241,13037] ![6,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t393 : (Cell.mk ![3,17,233,6521] ![3,17,241,0] ![6,3,1,1] ![true,false,false,false]).safe := primePair 3 13266082345679 (by decide +kernel) t392 t391
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t394 : (Cell.mk ![3,17,233,6521] ![3,17,241,0] ![6,2,1,1] ![true,true,false,false]).safe := unpacked 0x28e0c18601ec28001fe0a04100f5d40003c0105450208080f5cc0003c30c14080f5e40267c3060c100f6ac0493d60410100f4cc0003c6020c100f81406b3ca060c280f16c0003c70c08380e4bc0003c0001491c0c380fdf40a33c6061408131540b43c81e1830196b40c53c10608080038c0d63602032202f830000f00425181850e02c690000f18089060260f0000f0418202000e300ded0c10c02032cf0122f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t395 : (Cell.mk ![3,17,233,6521] ![3,17,241,0] ![6,2,1,1] ![true,false,false,false]).safe := powerPair 1 t394 t393
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t396 : (Cell.mk ![3,17,233,3251] ![3,17,241,6491] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x41820c016c30000f000050c08304016cf0053f0c10606016bd0000f0818106016d300dbf1818406016af0000f1010f060166f0000f2008502016eb01a7f000050428306017b301fff1408304000e50243dc188020149f0000f200830c0148d0000f1c18310014a10084f3c1070a014cb00c8f080831601549010cf015050418618014750000f1408304000e501a8d0c385020161901ecf0418202000e30000de0006a28f0e080259a002fe7870418025820001e3820c040257e0001e6041208024f20001e0000b408906011690000f1c281120116f0041f3010104011a10085f2018602011c300c9f010d50c283060122b0121f1408304000e50000d24183040115f0000f201811600fbb0000f0418202000e30000d0c28f0e012d103b0f08ef3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t397 : (Cell.mk ![3,17,233,3251] ![3,17,241,0] ![6,2,1,1] ![true,false,false,false]).safe := primePair 3 66143574300997 (by decide +kernel) t396 t395
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t398 : (Cell.mk ![3,17,223,3251] ![3,17,229,0] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x2848c0c201b30000f2828a12201d70042f3c0860a202210086f2460606201ad0000f0c309022027f010ef4810308200e70000f1c60206204070196f189050620a5501daf60783022171f021ef20385082309f0262f30183081fda50000f242020c263a102eaf3c2061c32f77032ef037252418502197bd0000f18181040cbd10000f080820c000d30000d207860c065ad0000f041060c000c70000d0c10c02032cf0000f051e33c28404019450000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t399 : (Cell.mk ![3,17,223,3251] ![3,17,241,0] ![6,2,1,1] ![true,false,false,false]).safe := primePair 2 13263131640031 (by decide +kernel) t398 t397
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t400 : (Cell.mk ![3,17,223,3251] ![3,17,241,0] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t401 : (Cell.mk ![3,17,223,3251] ![3,17,241,0] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t399 t400
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t402 : (Cell.mk ![3,17,223,1619] ![3,17,241,3229] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t403 : (Cell.mk ![3,17,223,1619] ![3,17,241,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 48516495838345 (by decide +kernel) t402 t401
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t404 : (Cell.mk ![3,17,197,1619] ![3,17,211,0] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t405 : (Cell.mk ![3,17,197,1619] ![3,17,241,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 9003864162501 (by decide +kernel) t404 t403
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t406 : (Cell.mk ![3,17,197,809] ![3,17,241,1613] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t407 : (Cell.mk ![3,17,197,809] ![3,17,241,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 13263133738561 (by decide +kernel) t406 t405
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t408 : (Cell.mk ![3,17,197,809] ![3,17,241,0] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t380 t407
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t409 : (Cell.mk ![3,17,251,1619] ![3,17,271,3229] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x9040c2002c6c0003c206101802c540003c412081802c8c021bc0000c0001460a101802d5c03cbc704102802ee404dbe8704100156a0001e3820814015560001e3050e080157a010be0192780013841028100554800078000188140850054f800078e0820500555805978c143820055e807b78000180a72c0404280295c0003c2020818029d40107c0214c02654502141802a6402b7c70c0820028c40003c20e200802bc40dd3c1060c18003ec14cb40000f040410029ec0003c4060808029fc0103c104101802a140213c2020818029d40003c00014502141802a640483f0b0604013ea0001e0082a20512340135a0001e3860410014620133e1830a04001de0483a1071004015e2050be059261830614001e205bbb810306008e90000f0818308008e10000f0000300005808088004568000790101010045e8020f80429800028808088004658056f86041830008080cf696043020047a80f17e0000a4840a04010ba002df8001292102810042e80007860418300080802d6e0a04100208c0003c5020808020840003c0000c02656870a0400fd60001e385021400fc20001e010a60132a3030a1c00fee015be181060c002020001a4010c140105203c5e404060801136063de083060c001f60001a00007430104006f70000f1808206006f10000f000052418306006cd0000f18281040069d0000f0418306000fb0121d1828602006fb0165f01a931418404007cf01bdf8140820042c800078a0410300429800078000292102810042e804cff041010c008150000f08086060080f0000f140820200821008bf00cf5181850e007f70000f200860a008290127f20203040089b0248f0c18502000ef0000d02d031418404007cf0000f0c1830a000f10328d1c1830c0095f0b4df (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t410 : (Cell.mk ![3,17,251,1619] ![3,17,271,3229] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x1c502380802e640003c40a047002e6c011fce020c1802e340003c00016841208016520001e1830a100167e0083e209040c016460001e0192a305080c016ae01bbe181060c002020409a3820814017720491f82870400abd0000f00005c1840400a630000f101010a00a570000f080820600a750084f00c85140850600a9900dcf0c08306001010000d1c3020800a310000f083880200af101fdf0418306000fb0000d05111052530c1830a000f10000d1c1830c0095f0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t411 : (Cell.mk ![3,17,251,1619] ![3,17,271,3229] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t409 t410
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t412 : (Cell.mk ![3,17,277,2437] ![3,17,283,2833] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x208140802aa40003c0000440a042802a7c0003c00004704102802aac02b3c0000460a1c1002af40413c0001400006080c1002a040003c4060808029fc0003c104101802a140213c032042020818029d40003f8001882143860051e80007800008404287005248037f80000f00031143860400a390017f00001101010a00a570136f080820600a75017af01be500001140850600a990306f802081802b9c0003c0108460a1c1002af40003c0269600820600ae70000f182870400abd0000f00005009a1e1810410015160001e283020801526008fe082080c0150a0001e101040c014ea0001e0226a024e22810a0c015320277e281040c0021e05b7a00003c20820080287c0003c604104002884011fc022c441004300284c0003c038d46160c08027d40003f020820014420001e2080218014260001e0000b820814013b20001e583020c013de0081e0108a30b0604013ea0131e02ea2281040c0021e0001a20512340135a0001f60c083004f780007800028c2c181004fa802b78a0410300087804d6d34103080099b0000f14082060010f0047d102891a009ad008bf01ad11c3020800a31050df04103020010d0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t413 : (Cell.mk ![3,17,277,2837] ![3,17,283,3229] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x100005000010000700001000010c1070c00b6f0065f0c1820e00b7b00a9f000018e18284005ae80007f0c142002d740003c0104420e182802d94026bc00004e020c1802e3407cfc000140000706142002cfc0003c01004412081802c8c0003e203041c016060003e103080c0162a008be00002209040c01646013be01c2a00002305080c016ae0343e281040c0021e0889a3820814017720911e00003a20085006128000786180820062d8021780432804d0900428a00608800078e08205005dc80007e08386005b780007860c107005bd80207841c305005b2800079c04183005c68064780002f0c2030400b110003f101820e00b030000f081840600b15008bf104820600b2300cff01135182840600b570127f1c1040a00bb9028bf02cf104103020010d0419d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t414 : (Cell.mk ![3,17,277,2437] ![3,17,283,3229] ![8,2,1,1] ![false,true,false,false]).safe := primePair 3 9038760774385 (by decide +kernel) t412 t413
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t415 : (Cell.mk ![3,17,277,2437] ![3,17,283,3229] ![7,2,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t416 : (Cell.mk ![3,17,277,2437] ![3,17,283,3229] ![7,2,1,1] ![false,true,false,false]).safe := powerPair 0 t415 t414
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t417 : (Cell.mk ![3,17,293,2437] ![3,17,293,3229] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t418 : (Cell.mk ![3,17,277,2437] ![3,17,293,3229] ![7,2,1,1] ![false,true,false,false]).safe := primePair 2 30958396899605 (by decide +kernel) t416 t417
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t419 : (Cell.mk ![3,17,277,2437] ![3,17,293,3229] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x50003300171a281820060380007940c106005fd800078418186005f4800078064a806e980788900428a006088082f8e08205005dc80007c10281005db8000780001881408e005cd800079c04183005c6800078000280001e20306140168e0001e284060c016a2008de1830a100167e0001e209040c016460001e0224b01830a00b470000f142030600b510041f0c1850800b3f0000f104820600b230000f0000501213182840600b57025bf1c1040a00bb903a3f03e71e200820057680007900410300573800078042a8c143820055e80007806e98a042830054c80007809a88e181040051880007841c4010057880c6f80000e0004a0000e000063020618018c20001e186040c018da0105e1860208018b60001e000060000b820c0c017ea0001e5030418017f60081e1060618017d20001e0190780013800018c0c304005f0800078c10107005e7800078418186005f4805978000180852900428a0060880fd7e18103006368000786180820062d8000780421804c2900428a00608800078a041030008780786c1830400b890000f0c1820e00b7b0000f083860a00b650000f380830600b8d00c7f010b3011f5182840600b570000f14082060010f0000d1c1040a00bb901bbf04103020010d0000d083880200af10000f072b11c2810400115073fd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t420 : (Cell.mk ![3,17,277,2437] ![3,17,293,3229] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t418 t419
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t421 : (Cell.mk ![3,17,277,1619] ![3,17,293,2423] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0xe086040c011de0001e00006302060c011d20001e1030610011c20001e0000a00007010110008ad0000f2020202008bd0041f00855808088004568000790101010045e8020f80002804c988080880046580a3796043020047a814afe090814010be0001e0084a00ac64840a04010ba0001e4010c14010520001e40406080113601e5e081e238502080022a0001b850e1400fda0001e000022870a0400fd60001e00002385021400fc20001e0000a000023030a1c00fee0231e4010c140105202b9e000024040608011360369e00003860608012aa0001e1830c0c012b20081e303040c0129e0001e0000b81062c0120e0001e1820604012460081e0108a1030e0c0125e0131e281040c0021e0001a5810c08011ea0001e0480208206040021a0001a4040608011360001f440404400232c000fcb021810023d4011fc1040c0800434022f6810a0c00fb60001e385021400fc20083e0000a3030a1c00fee0133e281040c0021e01bba4010c14010520243f821824010e20001e6090814010be0001e0108a4840a04010ba0001e4010c14010520001e08206040021a0241a4040608011360593e07b8238502080022a0d99a1238700017000010c20202007cd0000f000011010104007c90000f00001818406007b50000f0c203160079f0000f008410410308007bb0098f01b55e103080c00f6a0001e184062c00f3e0001e082061000f760117e0000a01c63c110044801de40003c802241801dcc0003cb02200801e2c022fc033d4038c4316044001e3403dfc00006c0c143001bf40003c01054808182801c240157c2061c4001c9c0273c038049060c3001d8403d3c60a180801bec0003c00006008906007730000f2c088020078b0042f000050c581100078d009afe203160400f3a0001e184062c00f3e008fe082061000f760117e019ea18b022000f1a0001e281040c0021e024fb828104007510000f0041514082060010f0000d0818710007270000f241830c0076100ddf04103020010d0000d1828602006fb0000f03f211c28104001150406d09e931418404007cf09fdf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t422 : (Cell.mk ![3,17,277,1619] ![3,17,293,3229] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 30890222684511 (by decide +kernel) t421 t420
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t423 : (Cell.mk ![3,17,277,1619] ![3,17,293,3229] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0xe00066388081800e26002fe000079010305003848001780002840c388003938064f920c186003b08086f82081810008680a8ee0000a601040c00cf2002de281040c0021e00b5b820c1010032380017860418200324802378a0c08300326804578000180002941418100329807b7e0000bc10608080191c0003c3020c1001924011fc506041801934022fc033cc038d4a0a0c080194c03dfc50208180043c0547420628280196c0b3fc60a041001a740ec7e86020800dee0001e301040c00de20001e010a7430104006f70000f1808206006f10000f00003009952418306006cd0000f18281040069d0000f04103020010d01ced1828602006fb0607f1c281040011507e0d000031418404007cf0838f1c1830c0095f087cf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t424 : (Cell.mk ![3,17,277,1619] ![3,17,293,3229] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t423 t422
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t425 : (Cell.mk ![3,17,251,1619] ![3,17,293,3229] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8899446964487 (by decide +kernel) t411 t424
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t426 : (Cell.mk ![3,17,263,3251] ![3,17,271,4871] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x4180830095c80007802008c041820095a80007820c1010095980007c302090093e80007840410c0094b80207820c1010095980427806408e083010095f80dc780000e0c0c28048dc0003c90c1818049040107c02144c082410049e40267c00014000078208187008c6800078404103008cd8023f80458840c385008c18000780000f1408906011690000f004711c281120116f005bf3010104011a10196f000012018602011c301eef02325000010c283060122b025af8241030093980007920818100938800079218303009208000798104820093c8064f8086a809088614183009158000786041830008080bcee0c0c48044540003c010445061028043cc0003c0265680018d182408040f40003cc120410040e40003c5020c28041a40217c9020838040ac0003c04354048445020c280424c04d7c3020c1800404000349060c100457c0a07e80003821478400860800078a3c2030085d800078a0428f00864804ff9e1018500858800078a0c205008798093f80002e04303007f4800078c0c086007f7802078218188007ec800079018181007fd806479204107008158086780a828a041850084980b278604183000808193e920c182008af81b5f81d78d00037083850200f0b0017f101070a00f0d005bf1c2810400f070000f242020e00f1700e3f281060200f590127f00005bc1010c00e4b0000f081870400e590041f008552c1830800e870099f140820e00ef900e0f0c08306001010000d02e71201830800e270000f201811600fbb033ff0418306000fb0000db06041803eb40003c304043003e540003ca04180803d640003c0001641820e00ec30000f2c1830800e870000f00865140820e00ef9009af201830800e270000f201811600fbb0200f0418306000fb0244d02881 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t427 : (Cell.mk ![3,17,263,4877] ![3,17,271,6491] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x700035001710c68206015910000fc68206015910000f004010c18d040159700c3f00001081831a0159b011bf00001e0006a101120802ace0001e482020c02abe0001e302022402ad6013fe01c62682060402b1e01efe00002284040c02b760585f83063c029ce0001e1831e08029c60001e203060c02a0a0109e301040c02a3e0191e021827820e14029960001e101062c02a9202c9e0000a00002181060c0020209adbc000c420e0c7004ffc005fc000044041c180506c01bfc000071c0c1804fcc0003c01004706381804fe40153c00007860c181009f580007860c086009ef800078218182009ea80007806789c0c183009f68071f800008a1010700a108157781792c281060138b0000f1408304013870000f0c103060137b0000f20085020139100c7f010b11c1010a0135d0000f01635084840c013af0177fe0000a1821210027760001e30304240278600b7e0860608027aa013fe703060c027da01c7e284041c02842024fe0000b4212103004ebc000fc071843020c18004041a6f41061860051d41b7fc0000430e1408058643147e420206018430000f3028608017ff0000f18283020187d0086f00ca50428306017b30000f012210c38502016190000f0418306000fb017ad00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t428 : (Cell.mk ![3,17,263,3251] ![3,17,271,6491] ![7,2,1,1] ![false,true,false,false]).safe := primePair 3 13369979441873 (by decide +kernel) t426 t427
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t429 : (Cell.mk ![3,17,263,3251] ![3,17,271,6491] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x1981028300c7280017960c60400c7a80237d060c18063640003c0104c3060418063440003c5061018062cc0003c40a0c180637c0377c60a0c08061f40003c0000c00017838604017230000f1c302140170f0000f2818e0e017330086f2008502016eb0000f010e3e00066188021402dda002fe00006503100402dee00dfe386042802e1e0167e5031c1c02e6601eff408304016e10000f004130818106016d30000f1818406016af0000f1010f060166f0000f2008502016eb0121f0000302b450428306017b303eafe2021204032620001e284042403266008fe109022c032360001e5831810031ea0001e205060c031be0001e3050604030fa0001e03366035ea085060c02f660001e181060c00202040fb8101120156b0000f34103020158f0041f1420206015bb0085f00c930808316015490000f012150c08306001010000d0418618014750000f0c385020161901bdf0418306000fb0000d0ad510c28f0e012d10000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t430 : (Cell.mk ![3,17,263,3251] ![3,17,271,6491] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t428 t429
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t431 : (Cell.mk ![3,17,251,3251] ![3,17,257,6491] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x10c1418061fc0003c00014502182806214014fc30614080626c025fc5061018062cc036fc40a0c180637c047fc60a0c08061f40003c00017c18104016690000f28185080163d0000f1010f060166f0086f2008502016eb00caf010e50428306017b30122f0c38502016190000f0c18502000ef0000d03a910c28f0e012d10000f04013 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t432 : (Cell.mk ![3,17,251,3251] ![3,17,271,6491] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 13298034540785 (by decide +kernel) t431 t430
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t433 : (Cell.mk ![3,17,257,104417] ![3,17,257,156601] ![11,2,2,1] ![false,true,false,false]).safe := unpacked 0x31312144c6be0001e10626244c6d20083e9890a244c69a0001e48104284c6660001ec05080c4c5760001e02a22f030c104c3c60001e0352a38304344c0c60001f78a2828712f8380007881450512f8a8023f941438612f7d800079c1820512f998067f8c0428612fd28089f820819312f628000780cda8e0c10d1303180d7f80fb0a60c10312e9780007c0c08512bd38000780002860428112bd2800078a0428612bc7800078c2430412bb480007860c28312ba680007980818112bd880b27840c38912c3280d47800029a2038512cf381007a60c10312e978122781440d90c0c244a43a0001e18506104a4fa0087ed07040c4a5be010fe3090a044a4220001e021ea30928044a7160247e385060c4a1020001e035c2283120c4adc20385e1830a0c4945a0001f818306233710000f0c48a1e2332d0000f14486062337d0085f3c10104233230000f0c48326232250000f000050878412233c30165f1c41306236ed01a9f1c3031823d5901edf0c1850624a2d0231f02751a7830111741800079e14f06117428020f8e3c29e117488042fbc180831173e800078e148021171b8000792086011178380a8f80caa982c301116b480007861c29211517800079420303111f380007813a8b03c18110b8f80007901c2841184f8166f80000c81101c3ba0a0001e3010c0c3b8960001e0000b0302081d9ab0000f181041e1d98d0000f24206041d9b30085f3ca040a1d9530000f0c0830a1d9f5010df0c3082a1d8f90000f019550c188081dab301a9f3040a041ddd30287f14088081d7890000f10182061e445030ff035316c183041cab30000f30183081fda503abf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t434 : (Cell.mk ![3,17,257,156619] ![3,17,257,208807] ![11,2,2,1] ![false,true,false,false]).safe := unpacked 0x38001880002800008c08187135c2801ff800008e18103135c9804bf80000c0005c0000400a5430e0c289add40003f80002f000350c3830a26b750017f0072100001a185080c4d6ce0001e28406084d6c60001e011623830a104d6da013fe000021030e0c4d6fe0425f83850826b370000f00411142061226b190000f101820c26b570099f00001e0000a3850c1c4d572002fe2860e2c4d5460001e38b08084d52e0001e1850c344d4be0001e024e2a030e144d5a60277e000021850e184d73a0b93e0000a39206084da4a0c43e00003218203134998000780210840c2051343a8000780002cb080c48996d40007c000044041c58997540167c0000658a040c4caf60001e00002203120c4cb5e00b3e3010a044cc42029de0000380470613272800079c1010c1328780217804309c180861326b800078624088132368000780000920c18e13299809b781902840440913368819a7d18b840a264970003f0431708264a10047f5c20506264910000f383010c264d700cff0c481102646d0000f241831c265330157f000050808812266d101aff01f31242810426a13062df0000138086042706d0cfef240850827d250d42f000010c1040a296a70d9af440850e2c99f0ddef00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t435 : (Cell.mk ![3,17,257,104417] ![3,17,257,208807] ![11,2,2,1] ![false,true,false,false]).safe := primePair 3 39720407163809 (by decide +kernel) t433 t434
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t436 : (Cell.mk ![3,17,257,104417] ![3,17,257,208807] ![10,2,2,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t437 : (Cell.mk ![3,17,257,104417] ![3,17,257,208807] ![10,2,2,1] ![false,true,false,false]).safe := powerPair 0 t436 t435
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t438 : (Cell.mk ![3,17,257,208837] ![3,17,257,0] ![10,2,2,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t439 : (Cell.mk ![3,17,257,104417] ![3,17,257,0] ![10,2,2,1] ![false,true,false,false]).safe := primePair 3 66109776801655 (by decide +kernel) t437 t438
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t440 : (Cell.mk ![3,17,257,104417] ![3,17,257,0] ![10,2,1,1] ![false,true,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t441 : (Cell.mk ![3,17,257,104417] ![3,17,257,0] ![10,2,1,1] ![false,true,false,false]).safe := powerPair 2 t440 t439
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t442 : (Cell.mk ![3,17,257,104417] ![3,17,257,0] ![9,2,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t443 : (Cell.mk ![3,17,257,104417] ![3,17,257,0] ![9,2,1,1] ![false,true,false,false]).safe := powerPair 0 t442 t441
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t444 : (Cell.mk ![3,17,257,52201] ![3,17,257,104399] ![9,2,1,1] ![false,true,false,false]).safe := unpacked 0xd0a180851adc0003c602241051a840003c61a143051ae4021bcb0e083051cc4032bc0001741010a145390000f1418d101458d0042f008650c3080214669009af301071e147e30200f34a0a101449d0000f0c0820e13e7d0000f200880614b3302ccf4858306164a10310f035412418912131a10000f0000500001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t445 : (Cell.mk ![3,17,257,52201] ![3,17,257,0] ![9,2,1,1] ![false,true,false,false]).safe := primePair 3 39686842193853 (by decide +kernel) t444 t443
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t446 : (Cell.mk ![3,17,257,26099] ![3,17,257,52189] ![9,2,1,1] ![false,true,false,false]).safe := unpacked 0xe2428105afe8000780000921408805af68000780000861c48505aff8056f80000c80610282d7540007c30220382d8e4052bc0000460a0c202dc14068bc00007821448305a218001f8a2418305a1e80007920c18405a1a80007883c10305a0680007840428905a248089f960c08505a5a80abf80cd89218281059f080007800008c0c38305ab98103f861028905c498222f80000a82418605f73824ef80000f0410482c33c0003c50e08202c3840107c90208202c4440217d5060c382c5940327c90418382c2c40003c0544480808502bc4c0003c30c18082afec0003e408186053ac80007861018b053ca8021f8c24185053fd8043f8a106020539480007981c403054608087f8618301055fd80a9f80cb89804103052ce8000780000840c2090592481f878494ac830a1c14fda0001e3850c0c14fa20001e0000b604902053b580007a408186053ac8000780432861018b053ca804d78c24185053fd80bc78a106020539480007981c40305460810078618301055fd812279804103052ce80007840c20905924816678000281920e180860480b80007840c3010481180207820c10304818804279a0830104820806478a0c48304836808678c04305048068000794146820486080ca78c0c203047a2800078c0c1030493e810e792141860460580007815208a0418803fa580007817e2d000312418706098c90327f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t447 : (Cell.mk ![3,17,257,26099] ![3,17,257,0] ![9,2,1,1] ![false,true,false,false]).safe := primePair 3 26491630963665 (by decide +kernel) t446 t445
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t448 : (Cell.mk ![3,17,257,26099] ![3,17,257,0] ![8,2,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t449 : (Cell.mk ![3,17,257,26099] ![3,17,257,0] ![8,2,1,1] ![false,true,false,false]).safe := powerPair 0 t448 t447
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t450 : (Cell.mk ![3,17,257,13043] ![3,17,257,26083] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x7860c100cb4a0001e304041c0cb260001e40612100caae0001e40312040c9ee0001e38306140c8720001ea0406080c5360001e68212040bec60001e90304280b2060001e043ca046423030a04098aa0001f430302044510000f00005c08306044450000f004050c183040443b0000f18181060444b0098f0c10906044230000f1808808043f10000f0c18212043930000f28286060445301fdf1c18508042cb0000f2428302046010285f00005b408b08035e70000f2c20508035d50000f1420904035bf0000f2c1810a0358f0000f20184060352d0000f1450206034630000f2428116035ef0195f01d951c3020e0392f01edf247030e03f7d0234f181850204c550555f05991 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t451 : (Cell.mk ![3,17,257,13043] ![3,17,257,0] ![8,2,1,1] ![false,true,false,false]).safe := primePair 3 35701391386029 (by decide +kernel) t450 t449
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t452 : (Cell.mk ![3,17,251,13043] ![3,17,251,0] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t453 : (Cell.mk ![3,17,251,13043] ![3,17,257,0] ![8,2,1,1] ![false,true,false,false]).safe := primePair 2 13298563023087 (by decide +kernel) t452 t451
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t454 : (Cell.mk ![3,17,251,13043] ![3,17,257,0] ![7,2,1,1] ![true,true,false,false]).safe := unpacked 0x183050203b210000f00415182810603b1b0000f143830a03af30000f1c3060a03b2300ddf141810603b9f0121f0c1060803acd0000f281830a03c5b01a9f1c3020e0392f0000f00005247030e03f7d0245f181850204c550289f207860c065ad02cdf0c18502000ef0311d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t455 : (Cell.mk ![3,17,251,13043] ![3,17,257,0] ![7,2,1,1] ![false,true,false,false]).safe := powerPair 0 t454 t453
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t456 : (Cell.mk ![3,17,251,6521] ![3,17,257,13037] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x184040602fa50000f140861002fb30041f101850202fdb0085f0c5860802ff900c9f182020803071010df241810a031390151f202032202f830000f01d95181850e02c690000f18089060260f0000f0c18502000ef0275d02b91 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t457 : (Cell.mk ![3,17,251,6521] ![3,17,257,0] ![7,2,1,1] ![false,true,false,false]).safe := primePair 3 13266082345679 (by decide +kernel) t456 t455
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t458 : (Cell.mk ![3,17,251,6521] ![3,17,257,0] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t459 : (Cell.mk ![3,17,251,6521] ![3,17,257,0] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t457 t458
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t460 : (Cell.mk ![3,17,271,26099] ![3,17,271,39139] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x180830a0862f0000f004110c2870a086170000f000012c301060863900adfc28104085f90000f004011c28306085d50000f1c28406086090098f0000124284120866301e1f000012008912087350239f1418118088d3027df00001a0c301042a7800078c04283042ae8020f9c18301042b68042f8618082042a58000780868920c086042718000780000c0182080835d0000f24205180838f0043f0c101040834d0000f00cb12c088020841100dff1c1030c0826f0000f000012c38202085a302f4f242830c08c0b060df0000106653e18202480fc0a0001e30304040fc52008fe902061c0fbda0001e1010c0c0fc5e019fe2810a280fcfa0227e5050c040fb7a0001e48316040f8320001e03be2783062c0f1ca0001e00003c1090c070570000f0c50206070870041f2c186080701f0000f201830c070ed00c9f085020e06f530000f401030206c290000f0195120203060728f01a9f04383140831007f4b044cf0b095e810a0c0f10a0001e0000b8203160783d0000f00415140850c078610055f24305020789500eef2c20506078250000f2048104077590000f1820b02075b90000f3c18316078e501fef20203060728f0000f02863140831007f4b029afc21420201ca6c000bc50208501cacc011bc0000f2840406072950002f1408502072cb00e4f1418406072ef0128f3c1821a0733d016cf00003380830c0742d01c4f1820b02075b90208f3c18316078e5024cfe4303020704f0000f1c1090c070570042f0c50206070870086f2c186080701f0000f010e3201830c070ed0122f085020e06f530000f401030206c290000f20203060728f01f0f00003140831007f4b04d8f051c508101 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t461 : (Cell.mk ![3,17,271,39157] ![3,17,271,52189] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x9020c482e40c0003c60214482e474010bc00016921408605c758001fa02428605c9d8070f922c08205d128092f921818c05dd880b4fc0a24382e2140003c5121c402e1d40003c7101c482e1540003c0325491c18082e0ac0003c31c04182df2c0003c60a0c202dc140003c6061c182d5cc0003c30814482e24c07b7d4120c302fb9c0f7bc1088420610482c9240003c11e8e01810306327800078c403020632a8021f920c284063508043f840c3860631a800079204303063838087f982c3010644980a9f80cb99e04182062b58000780f78a82418605f738000780000e0000e10302141575e0001e000061810a101574e0001e3820604157720165e00006503041c1578a0215f9604587055a6800078a1028a055c4802378e6820205586800078a04403055358000780001c83023c14ce60001e1830a2414d320085e2840a0c14d9e010de78b0c0c14c960001e284180814e52021de02a46607100c1518202cde1860c04157f6083de601040c14b3a0001e094c21030824164920975e000060edab02819405f8580007940ca0905f7c800078c0440a05f9c8043780001800028e0c10105fc380797922008205fee809b7980c08c0604d80bd78a0c0860611f80df7800019e04182062b5810b7e1808505f6d800078a0428c05f5b8000780421f0428c020beb50003f0047314601040beb10000f30082080bea90000f14085180beb700e3f00003013b5c103120be5d0000f08189020be5b0000f2409a020be250000f18182060be6f00c8f010c301205082050c0be930134f680820c0be150000f34182060bd610000f24303180bbb10000fc2c20305c6380007821858405c668020f961018305c608000780002921408605c75806efa02428605c9d8090f922c08205d1280b2f921818c05dd880d4f80f69f203891c0b8390000f1c407120b8550047f008b524706020b82b0000f0c701060b7cb0000f18283080b7050000f016b318187060b5730000f0c205120b89301c3f504830c0bee70833f08184120b2490000f00003000050b3d1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t462 : (Cell.mk ![3,17,271,26099] ![3,17,271,52189] ![9,3,1,1] ![false,false,false,false]).safe := primePair 3 39687383193801 (by decide +kernel) t460 t461
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t463 : (Cell.mk ![3,17,269,26099] ![3,17,269,52189] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t464 : (Cell.mk ![3,17,269,26099] ![3,17,271,52189] ![9,3,1,1] ![false,false,false,false]).safe := primePair 2 13229310869761 (by decide +kernel) t463 t462
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t465 : (Cell.mk ![3,17,269,104417] ![3,17,269,208807] ![10,3,1,1] ![false,true,true,false]).safe := unpacked 0x2448318206ff0000f3010106206f30000f6c082062068f0000f5418404205b10000f101011220741010ef1c60206204070000f189050620a550196f60783022171f01daf20385082309f021ef30183081fda50000f242020c263a102a6f02ea1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t466 : (Cell.mk ![3,17,269,208837] ![3,17,269,0] ![10,3,1,1] ![false,true,true,false]).safe := unpacked 0x1c00004000043020c5a080540003c0000716189207f940003c010041062c32080240153c00004506041a080ac04bfc0000540e141a080cc061fc60404a208144072fc00006901041103fae0001e3860c0d03f2a0001e00002586240503fc6013be0000380c28340f92800078a0c30440f8880007aa0c18240f6b8000780650aa0c60440f2e8000780000863018540f95809b798241094105e8249780000a264183411e382757d833e3d039ea0001e786100d039a60001e010c260818950376e0001e5841c290349e0001fc1821a8177f0000f341820e817670000f3c187068179d0085f6c1071c817e100c9f302830c818d1010df2c20e1481a4f0151f019511c3030a8174b0000f146030881d97030ff00001a5810940344800078c14b024034d8020fac0848440340800078404106403718064f92101014033d800079e10104402cb800079e044894039480cafb8087834053680ecf810e88c0419440200800079c0418640871813af80000882428a4151f85b178c1890542e9785d3780000b604284461a885ff780000c191087d5970000f0c884047d5930000f44202087d58b0000f38083227d59f00c7f101040c7d57f0000f2c181047d51b0000f78109027d5e50193f2c181127d43b0000f0c383127d76b021bf30489027d0f90000f2060a0c7ddb302a3f02e71341120e7c42d0000f000019030a0ce9f360001ea060208e9e5e0001e1040a18e9fd2010fe3040a04e9cb60001e9850e08e962a0001ef850630ea2de02a7e18a0c0ce89960001e6090230ebc7203b7e043e26050610f22ae0467e3011c10e56a20001e000027820618fee9a0c45e1871e1931e5a2579e000023052a0d97df22629fcc10102985cec000fc10c0c6185d74011fc808143185cbc0003c304242185b7c0003e302081985e9c044fc20e20618583c0003c208380986524066fcc06182187ea4077fcd0a1c1184bac0003e52824198b0d4099fcd1024817e4fc0003c0bbc4206284964dbc0003c0000606822440ec10000f341121e40ea30000f0c40d0440ee50086f0c0821240f2d00caf0c4040c40f85010ef14181124105d0152f3c21408411d70196f487840a40e910000f2c3030e4084d0000f0c306064151f0262f1c2860c42e9502a6f14202144618d02eaf20307043fb950000f037212420b084c77b0386f285830c65f5f0725f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t467 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![10,3,1,1] ![false,true,true,false]).safe := primePair 3 66109776801655 (by decide +kernel) t465 t466
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t468 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![10,4,1,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t469 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![10,3,1,1] ![false,false,true,false]).safe := powerPair 1 t467 t468
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t470 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t471 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![10,3,1,1] ![false,false,false,false]).safe := powerPair 2 t469 t470
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t472 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![9,3,1,1] ![true,false,false,false]).safe := unpacked 0x8140c10c388c0003ca102818c389c010bcd042840c3904021bc50c0c68c39a4032bc9063c18c3b44043bca060868c38240003cb0c0c08c320c0003c000147123c30c3e5407bbe408c04306310000f004253c1810a302fb0000f0830c1430941009af2408622316030310f28284042fc9b0000f440850e2c99f0000f242020c263a10000f3c2061c32f770420f04643c1890c23af10000f00003a1824188eab40003c0108c90c28608eb14015bcc120c408ea740003c40a0c188ec3c04cbc30a24188ef3c05dbc0000ea0838311bc1800078c5410711bc48021f841c18811bb980007921028a11be88065f9e0430611c548087f80a998a0448211d2180b3f8e2098311b76800078e1818c11eac81def860c283125168200f80001d418404205b10000f1010112207410043f1c60206204070000f189050620a5500cbf60783022171f010ff0153320385082309f0167f30183081fda50000f242020c263a10648f3c2061c32f77068cf0000306e45 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t473 : (Cell.mk ![3,17,269,104417] ![3,17,269,0] ![9,3,1,1] ![false,false,false,false]).safe := powerPair 0 t472 t471
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t474 : (Cell.mk ![3,17,269,52201] ![3,17,269,104399] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x180890c0cf7d0000f18202020cf5f0000f3c104100cfb50085f10103140d08500c9f1c109080ceed0000f1818b080d2170151f2008e0c0d8670195f20303060e53f01d9f24685140fe9f021df2418912131a10261f02a5302b9502cd1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t475 : (Cell.mk ![3,17,269,52201] ![3,17,269,0] ![9,3,1,1] ![false,false,false,false]).safe := primePair 3 39686842193853 (by decide +kernel) t474 t473
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t476 : (Cell.mk ![3,17,271,52201] ![3,17,271,104399] ![10,3,1,1] ![false,false,true,false]).safe := unpacked 0x1c000c42180428391240003c016cf000210000130085020e4470000f140860a0e4310000fc205020e4170000f00003102810c0e40b0000f141840a0e4190098f140860a0e43100dcf01201000039010113071cf80007800009a20202071e2802cf804e98a04305072008058f800009e086010722981b9780000f0306041c6ea0001e08606081c6be0001e0000720428d0716c800079224085071798021780431920440107193804d780bc09a0c182071648000780000a638183071bb80f27e10587070c48000780001882c383070c180007840c20b070cb804c7961c182070bf80007800018614082070dd809a7c044820383e40003d2080c403838c0003c2080890384040217c0324c40620303835c0003c60814303850c0487c0b7445062828381c40003c1122c18387f40cd7c000040000f20205060dc390000f10283080dc310000f1c4040a0dc3f008af00003f02083836ee40003cb0c3c0836f2c010bc0218c51a2c3036fac026bc30e1418371d40703c5080868374e40813c1041c2836ebc0003c0a30612242036cec0003c0100400004912102836cc40003c0000701060c1b62e0001e008222050c041b64600abe20212241b68602b3e0000322008206d3b80007802109c1808f06d64802b780000c850e241b15a0001e3090a1c1b17e0085e28712181b1420001e8030c241b1ae0195e58302141b28a021de02a4258306101b42a02cde0820e141b75e0813e0000208c263020e181bdae0e2be00003244606069d280007882488c069d8802178614209069f580437901010406a1380657862008306a4680877a230307069cb80007900418306aac80cb780ed080f718c0c5840690b80007e4831c1019b2e0001e704042419b020001e00006189063819b3e013de6070c1419c1601c5f0103080cd490000f081840a0cd3f0000f140860c0cd250000f00c9314310040cce50000f541040a0cc910000f34104040cd570165f1c109080ceed02cff000031818b080d2170327f036b12008e0c0d86705c5f20303060e53f1709f0000124685140fe9f1761f2418912131a117a5f00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t477 : (Cell.mk ![3,17,271,52201] ![3,17,271,104399] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0x2841c1090c6a28001f86083820c6ab8023f8e084840c69e8000792103090c68f800078a183880c6758000796041820c6b480abf80002f180820618b4d0000f1c2860218b270000f5c3010418b53008bf083030818bd500cff01135186020218c9b0127f1c1890a18e29031af301813c1912d035ef042841618aff0000f03e63481040a17e450000f4858306164a10000f048212418912131a10000fa0000e002e22080e181f9360057e00002000034000dc70c08083f254005fc016c480e18103f25c01bfc60404703f1e40003c00004f0820383f29c068bc00014000060208141f89e0001e2050c041f8820001e3010a1c1f8520001e01922a070a0c1f7c60001fc000c40000470a0c783ef1400afc5063c083ef0c0003c00004f0218183eec40003c0000540e14183ef8c047fc058d40000430808203f1640ab3d00624283f43c13fbc00006800189c0440707d4e80007861450e07ce680007e0220383e5040003d30608303e5840107c8060c983e5dc0217c000164303040f8770000f10281120f88d0042f14183060f8cb0086f00ca51c182060f93100def0c28a1c0f9cd01fff024313c109080fb7502f6f00001c081810790d80007960c206079138020f8a1c1030792f8042f8064a92380820795c806ef924010a079bb8090f8a2430407a9080b2f80d48860818107c3780def8604303079048000780000d0c1c10384c40003c60e0820384a40003c2080890384040003c000170283140e07b0000f3808c0a0e0950042f00865101880c0e0d7009af182050c0e14301bbf1418a0a0e0710000f0448b060e1fd0243f181070c0ded70000f02cb12008e0c0d8670000f20303060e53f0323f0000124685140fe9f0e78f2418912131a10ebcf0f003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t478 : (Cell.mk ![3,17,271,52201] ![3,17,271,104399] ![10,3,1,1] ![false,false,false,false]).safe := powerPair 2 t476 t477
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t479 : (Cell.mk ![3,17,271,52201] ![3,17,271,104399] ![9,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t480 : (Cell.mk ![3,17,271,52201] ![3,17,271,104399] ![9,3,1,1] ![false,false,false,false]).safe := powerPair 0 t479 t478
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t481 : (Cell.mk ![3,17,271,104417] ![3,17,271,208807] ![10,4,2,1] ![true,false,false,false]).safe := unpacked 0x700033e00006002ea1820c28357d60001e30a0608357c20001e0000650304243579e0001e2030418357fe0245e68502203571a0001e000060000ab05022c3588e03a5e2920e0c35bde042df8143860d4f6800078e186060d4e4800078c145020d4d380007880c6050d5038065780871f0000314502061a9a10017f00003c085021a9930000f0040328103021a99f0054f140820e1a9810000f1828a041a9a7014bf1018c0a1aa07018ff0000301e758091021a7ad0000f1c101221a7af0040f18382021a7d10084f182020c1a7e500c8f58407041a809010cf3c703061a85d0150f0194301a851c182021a95101bcf44082121a7970000f141890c1aad30561f20603141a4650000f000030c101041b1450857f6c183041cab3089bf30183081fda508dff242020c263a10923f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t482 : (Cell.mk ![3,17,271,104417] ![3,17,271,208807] ![11,4,2,1] ![false,false,false,false]).safe := unpacked 0xe18286195db80007ae10587195ec8020f9c0c50b195b48000784281861955f8000784300821962f8086f80002d008206323530000f241840c323270000f4c494023235d0087f0c086183245900cbf2410326325df010ff015352478606329110167f0c10608322d90000f2408622316030000f0398128284042fc9b0000f03f03440850e2c99f0000f9160c30b602c0003c7122c18b605c010bc0218e3021448b614c026bc90e0808b6354037bcb061808b60240003c0000d5062828b662c05ebc000151181c30b726c074bfc0c0831697380007860c6031695e800079814303169778042f960410c1694480007ae30503168cb8000780a89a00c185169a780b2ff4189122d14b0000f14205062d16f0041f00853281830a2d1870099f0c489022d1490000f3c182082d0ef0000f5c60a062d1970167f00003401830a2d34f01bff02035f041830b30d40003c3060830b31040103c60c0c38b30840003d4080c18b31440323c70a0428b302c0003d01c0458b2c6c0003c0650d5041808b335406a3c07b954121c10b4034080bc7062030b599c1823c2021828b8cb4218bca0a1010bf26c229bc0000fa810614507aa0001e6052a245083a0087e5840c3850a1a010fe0000a301121450d6e01bff7c1010427e950000f109080627e530000f201810627e4b0000f141860227deb0000f347820227e99010ef015255c484122802b0166f2410c0e2837901adf0c1031e289db0314f240850827d250000f039c30c1040a296a703b0f440850e2c99f03f6f0d381242020c263a10000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t483 : (Cell.mk ![3,17,271,104417] ![3,17,271,208807] ![10,4,2,1] ![false,false,false,false]).safe := powerPair 0 t481 t482
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t484 : (Cell.mk ![3,17,271,234947] ![3,17,271,261043] ![12,4,2,1] ![false,true,false,false]).safe := unpacked 0x8000b8000080000801ea800009a304831d2af8032f80000f08481163a5310000f0c109023a5470047f008b524182123a549009ff00e3130483043a55b00f7f00001c302083a4ed0000f00005181041c3a4d10000f24186043a4f50098f00dc12408b0e3a52300f0f38304163a4a70000f00001d100428e8edc0003ca120818e8e1c0003ca180818e8c6c0003c032852123440e8f0c037bc0000431a3048e9594133bc000146180850ea29c149bc000078614a861d0198001f80002d14a860c3a0270003f543061a3a00d0000f140830a3a06900e6f342841039feb0000f3c287043a0c3016ef01b21105830c39f310000f00005e143891cd2780007800008a1c4821cd25800078000092085051cd168000780000c010a12399cb0000f004311018520399f50057f1840c083998f0000f00001503850e39a6101f8f00001c182818e62640003cc140c28e623c0003c5025038e615c0003c9061810e60440003c04384a0c3808e5cac0003c000050043060e62cc05ebc1039520a1c58e6fbc108bec30308396230000f3c10104395fb0000f5418608396530086f2830e023972b00caf4010c18398b3010ef00005482871639bef0166f01aa10c18a0a3a25b0842f00001281850c3af210e18f080910e3c8870e5cf00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t485 : (Cell.mk ![3,17,271,234947] ![3,17,271,261043] ![12,5,2,1] ![false,false,false,false]).safe := unpacked 0x30002710182083b7050000fe203041076e0a0007e008e60000a784060876e1a0193f8001288301011db738000798080851db6e80007860820c1db76804f780001f0000530805263b63f0017f306100a3b665005bf009f3144810a3b6bf00b3f40293043b63b0000f08784063b711033ef1c18b123b89f0382f0000300005c000145081438ed614005bc70c1420eef7c1123e8a043051d6c18001f8c143881d6b2800078e207841d69f80007880c28f1d688800078a0c3061d65e8000786140861d6c680abf92142081d5ef8000780ef9c42030c3ab6b0000f101860c3ab5f0000f0000328884063ab77009bfa841208755ba0001e0086608316407553e0001e9020c54755f60137ec0306307545a0001e4850820757be0405e0000604b4b800128c3010a1d453800b7f10101063a2470000f0c290063a2170000f14202023a24d008bf40182063a20d0000f14202143a1990000f3c287043a0c30000f105830c39f310000f01df301f35482871639bef0000f0c18a0a3a25b024bf281850c3af21074af080910e3c8870c1af0c5e1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t486 : (Cell.mk ![3,17,271,234947] ![3,17,271,261043] ![12,4,2,1] ![false,false,false,false]).safe := powerPair 1 t484 t485
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t487 : (Cell.mk ![3,17,271,208837] ![3,17,271,234931] ![12,4,2,1] ![false,false,false,false]).safe := unpacked 0x6030c0872abe0001e38b020c72a660001e2830610729b20001e2811018728060001e021c22890e0c724c60001e02cca6820e1871e660001f706822c38b430000f242870438bab0042f58a851238afd0000f140831638a730000f187010638c03010ef01525341070c38f330166f01ad12048612388bd0000f00001a401060c6f21a0001e088020c6f226008fe08b02206f2360117e20316106f29e019fe7842e1c6f3220227e5020c346f4de02afe1820c186f1e20001e0000b43061040dd704000ff038f1036ed10000f241090836e990000f201840c36dcd0000f302840636c2f0000f010e52c3860c368ed0000f101850e36f5f0166f03e411468c0637c0103f8f2460904362830000f00001086b3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t488 : (Cell.mk ![3,17,271,208837] ![3,17,271,261043] ![12,4,2,1] ![false,false,false,false]).safe := primePair 3 35426247349645 (by decide +kernel) t487 t486
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t489 : (Cell.mk ![3,17,271,280639] ![3,17,271,283873] ![14,5,2,1] ![false,false,false,false]).safe := unpacked 0x160418b22a2e8000780210923c083229f78000780000d843860a452830000f390870c4528d0047f14e020e452390000f00cf130412084530b00e3f38609024517f0000f00001a40c020889be20007e601040c89bd60001e287103089bee0117e303221089b360001e5050814899de0001f3810608896960001e03362706021489cea035fe084078c14e022292380017800008e1829c22925802d780000c21c30522941805979c8438622946807b78000180000f00031001730000100001c70a04491486c0003c01185c041c29148bc016bc9042819147f40003f8e18248a3020001e00002301041c8a38e00abe0000230206188a3b6015be482140c8a3fa01e3e026a780003800018e38609228c0801578c04107228e3803778c08186228ed805979208503228fe807b78000180a708a701072291c81f078000098209042298582cd7c9020c29145bc0003c72a08091447c0003c0224e0612088a1be0001e309041c8a1a20001e4840c248a1c6010be10104248a2120193e39504048a23e021be02a2602ca24820e0c8a1960001e00003ac24286227e8800078610121227be8000780001942c3072279680007807108a58485227ee807b79c30481228bf81d4780000f13120c8961a0001e0080618226248962600a9e9890608896120001e3030428895a20001e000062831420894ce0001e5051a24893260001f381060889696037de04042706021489cea042de000061898b8000382443832261f800078000180372920488722622804178e144812263a806378610185226538085780001d253810644b4f0000f142021244ba50047f380880644bd5008bf00cf3443830a44c3500e3f282840a44cef0289f9c0830444b4b0000f383010a44e750311f0000300005037d1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t490 : (Cell.mk ![3,17,271,283909] ![3,17,271,287149] ![14,5,2,1] ![false,false,false,false]).safe := unpacked 0xa00062505080c8c2ea0001f8e02148c28e0001e1831c048c2a20081e0108a20306388c2a60131e505080c8c2ea01b9e024027010a588c2360001e03a678808505230c180017802329414203230ba800079c042962308d8000780001807b0ae6c38e230378000780000e305080c8bfd20001f8c1420322ff48001780232921828422ff780507f00033101850e45fd10000f005b51438b1245fa90000f142030a45fdf00b3f2c4870645f950000f00003b061c1917c740003c7060c1117c4c0003c502086917b6c0003c0328d206080917d34037bc0d5445022431180040da7d12018a1178a40003c00006060c1916c2c0003c0000c0001706243116bb40003c0100c000143060c4916be401a3f00025243162245a9f0000f0c4862c45ac1005af301030645b1101b2f18b111a45a850000f00003f180c591683c0003c2023c61168ac010bcc062c211681c0003c0328cd1018091699c037bc9020c31166b40003c8061821160240003c0fe04604286116c841033e0002e0000200002007aa00003c208187115414000fc40c3891153840003c022d4027c490410311548402cfc00007890602454d30000f00421187120c454d50056f30482084552d020af000012428c02455990262f0000124601064566502baf20186084580902fef000011810a1845b210356f039a30000500001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t491 : (Cell.mk ![3,17,271,280639] ![3,17,271,287149] ![14,5,2,1] ![false,false,false,false]).safe := primePair 3 79371287418045 (by decide +kernel) t489 t490
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t492 : (Cell.mk ![3,17,271,274117] ![3,17,271,280627] ![14,5,2,1] ![false,false,false,false]).safe := unpacked 0x50e1449116340003c40a1c291167c0107c000078a2420b222b780007802388e14484222c2802df80000d831e2888a6e0001e00842484160c88ad200ade18f140c88a620001e00002482081488b6e047de00002106081888cf6052df584040c443150000f4c3030a444c70045f0000103773e3808221f3f8000780208802a99444783220bf8034f821c2f4a1630510fde40003cb1828190fdcc0003cc140c610fd6c0003c5142c610fe34033fcc0a0c490fce40003c512041110074055fc71c04110f9fc0003c077cca223c19105fc07cfe023c190f3dc0003c0100ca0404790f3f40153c81408090f46c0263cc0c24410f4d40373c0000d02a20190f62404d3f8810424878960001e0086618704048790a00afe4811024878120001e783040c879da01c3e38e020887cfe053be000065111e0c882fe05ebe0672a0b0c3c448908430970000f1819112430b10043f2448404430930000f18086044310500cbf3848704430150000f2c50904431b30153f01973182840c434f301abf01f15020511480b0843b350219f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t493 : (Cell.mk ![3,17,271,274117] ![3,17,271,287149] ![14,5,2,1] ![false,false,false,false]).safe := primePair 3 26629607016475 (by decide +kernel) t492 t491
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t494 : (Cell.mk ![3,17,271,274117] ![3,17,271,287149] ![13,5,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t495 : (Cell.mk ![3,17,271,274117] ![3,17,271,287149] ![13,5,2,1] ![false,false,false,false]).safe := powerPair 0 t494 t493
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t496 : (Cell.mk ![3,17,271,261059] ![3,17,271,274103] ![13,5,2,1] ![false,false,false,false]).safe := unpacked 0xc0001687100c8455a0001e0082600aaa3050e208456600d3e4860a1c845860187e000068811218845f20237fd1ca0908421f10003f1439412421f90047f504840c421e50000f00cf3201840a4224100e3f1c40308422a50129f103050e4237102ccf4818602425150310f000033c6021a428270368f00005f0e0c7905bb40003c010147063c2905b8c0003cf0a540905adc0003cb061c1905c2c0373c912282905d6c0483d502243105a640003de2e0c2105fec06a3c07b0c508181906dfc0803c0001490818590873c096bf181810c4149b0002f2430302414a70046f0c08606414950000f000031808512414bb00e2ff8618682209ee8001f8c34101209ed800079a08085209e88000780679960c30d209f08071f902830c20a1a8094f8628602209c1800079e10a04208eb8000780001d060a06408f50000f4498806409bd0043f0c6010c40b770087f00cb3487840a40e9100dff045252c3030e4084d0000f0c306064151f04aaf0b4c1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t497 : (Cell.mk ![3,17,271,261059] ![3,17,271,287149] ![13,5,2,1] ![false,false,false,false]).safe := primePair 3 30959747739285 (by decide +kernel) t496 t495
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t498 : (Cell.mk ![3,17,271,261059] ![3,17,271,287149] ![12,5,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t499 : (Cell.mk ![3,17,271,261059] ![3,17,271,287149] ![12,5,2,1] ![false,false,false,false]).safe := powerPair 0 t498 t497
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t500 : (Cell.mk ![3,17,271,287159] ![3,17,271,313249] ![12,5,2,1] ![false,false,false,false]).safe := unpacked 0x38001886101832312c80007f0c20306462590003f0047100b6300ca5e184060c8c4b20007e008e60000a00de3e30185231188000780201860c6032311d802a7804d280570880c18c231208061780000e1408523112800078020180002e0004a2810a188c432002de28606188c40e0001e020c26030a048c45e0235e18602088c4020001fc000c43081421186940003f8610284230d28001f802388814202230d080007c0005c000040000440a10111868400f7c02054000043061029186b4068fc00004e0c0c19186fc07efc30c04111880408ffc0a0cf1028404461a10002f000050c1840a461ad005af3830306461bf009ef0c301044620100e2f00003013a148184064625f0802f0000110311024630d085af4c186224648f089ef000013c18812467dd08f6f000030000500001281850e46e410976f242060647b0109baf000013808218494830a12f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t501 : (Cell.mk ![3,17,271,261059] ![3,17,271,313249] ![12,5,2,1] ![false,false,false,false]).safe := primePair 3 22128229638541 (by decide +kernel) t499 t500
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t502 : (Cell.mk ![3,17,271,261059] ![3,17,271,313249] ![12,4,2,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t503 : (Cell.mk ![3,17,271,261059] ![3,17,271,313249] ![12,4,2,1] ![false,false,false,false]).safe := powerPair 1 t502 t501
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t504 : (Cell.mk ![3,17,271,208837] ![3,17,271,313249] ![12,4,2,1] ![false,false,false,false]).safe := primePair 3 35392414022549 (by decide +kernel) t488 t503
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t505 : (Cell.mk ![3,17,271,208837] ![3,17,271,313249] ![11,4,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t506 : (Cell.mk ![3,17,271,208837] ![3,17,271,313249] ![11,4,2,1] ![false,false,false,false]).safe := powerPair 0 t505 t504
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t507 : (Cell.mk ![3,17,271,313267] ![3,17,271,417671] ![11,4,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t508 : (Cell.mk ![3,17,271,208837] ![3,17,271,417671] ![11,4,2,1] ![false,false,false,false]).safe := primePair 3 39722819045243 (by decide +kernel) t506 t507
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t509 : (Cell.mk ![3,17,271,417691] ![3,17,271,0] ![11,4,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t510 : (Cell.mk ![3,17,271,208837] ![3,17,271,0] ![11,4,2,1] ![false,false,false,false]).safe := primePair 3 44359240539999 (by decide +kernel) t508 t509
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t511 : (Cell.mk ![3,17,271,208837] ![3,17,271,0] ![10,4,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t512 : (Cell.mk ![3,17,271,208837] ![3,17,271,0] ![10,4,2,1] ![false,false,false,false]).safe := powerPair 0 t511 t510
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t513 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![10,4,2,1] ![false,false,false,false]).safe := primePair 3 66109776801655 (by decide +kernel) t483 t512
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t514 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![10,3,2,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t515 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![10,3,2,1] ![false,false,false,false]).safe := powerPair 1 t514 t513
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t516 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![10,3,1,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t517 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![10,3,1,1] ![false,false,false,false]).safe := powerPair 2 t516 t515
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t518 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![9,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t519 : (Cell.mk ![3,17,271,104417] ![3,17,271,0] ![9,3,1,1] ![false,false,false,false]).safe := powerPair 0 t518 t517
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t520 : (Cell.mk ![3,17,271,52201] ![3,17,271,0] ![9,3,1,1] ![false,false,false,false]).safe := primePair 3 39686842193853 (by decide +kernel) t480 t519
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t521 : (Cell.mk ![3,17,269,52201] ![3,17,271,0] ![9,3,1,1] ![false,false,false,false]).safe := primePair 2 13229310869761 (by decide +kernel) t475 t520
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t522 : (Cell.mk ![3,17,269,26099] ![3,17,271,0] ![9,3,1,1] ![false,false,false,false]).safe := primePair 3 26491630963665 (by decide +kernel) t464 t521
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t523 : (Cell.mk ![3,17,269,26099] ![3,17,271,0] ![8,3,1,1] ![true,false,false,false]).safe := unpacked 0x40a18502444c0003c0000c00016018a0a090df0000f00423e0000618a0a341218a002fe4031414121be00b7e000060166a30a100c121fa023be4010a101227a0395e202023c1233a041df040a241213a0001e68208141215e0081e010860130a2051204121360001e283120c120da0001e3010c141201a0001e5051a081218202f1e0000783041208d5f0000f00005182860c08d790055fd0a1c182348c0003c010947062c082342c0003c9043428234dc026bc70a0c18233740003c31010182369c06efc07fcc606101823d14084fc6060818249f419e7c90a0c302302c0003c0000f140831007f4b0002f000052418706098c9076ff0c083060010107b3d18181040cbd107f7f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t524 : (Cell.mk ![3,17,269,26099] ![3,17,271,0] ![8,3,1,1] ![false,false,false,false]).safe := powerPair 0 t523 t522
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t525 : (Cell.mk ![3,17,269,13043] ![3,17,271,26083] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0xe870c240a9660001e2830c040a9d20083e3090a180a93a0001e3820c1c0aa1a0193e08502140a8aa0001e385060c0abce02a3e48104100a5760001e03b2690304280b20603dbe0466a048e2181060c002020001a3030a04098aa0001f438306064430000f1c28706064490041f00855203850e0644f0099f2c2020c0649300ddf2018902064f70121f1c1830a064390000f50203040629b0000f341090205f630000f023134818214059030000fc706142017ef40003c40a242017e640003ca041c1817f3c022bc61c10301808c033bc0000c908081818424049bd4080c1018a6c05abf820c100bc620001e30404040bc560001e10306100bc260001e48704180bc720193e78208140bd4a021be02a263030e0c0bbae0001e78202080b88e0001e68212040bec603dbe00007a40c10a02c8180017821ca860418300080836b6e0000a386042408f96002de1830e1808fc200b5f800129210107023d8800078c08484023e1802d7840c20202403809e7800019e180880242d80ca7d1430a06046df0003f0c3040a047050047f181011204739008bf00cf32818502046d30000f1c30610047890127f202030c0492b0343f2428302046010000f0000300005a2840608075c20007e185080c075ca008fe2870614075e60117e3860c1407646019fe283020c0773e0227e1820c100759a0001e5030614078b60337e03be701820e0396b0000f000030c107100395b0000f1c4070c039410000f0c203040397900ddf000030820208039a70135f102811003a030179f0c1060803acd01bdf281830a03c5b0201f0000302595ce0208180e35c0003c90c04280e1940003cf020c580de340003c90a04580d7bc0003c0000c0499470c08380e4bc04ebc91c0c380fdf4177bec1870c04a030000f0820b0604a1d0042f243831204a450086f1c30e02049e50000f241880204ac3010ef202030c0492b0000f2428302046010000f01da301ee5247030e03f7d0000f0c08306001010246d181850204c550c9ff13fd1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t526 : (Cell.mk ![3,17,269,13043] ![3,17,271,0] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 35701391386029 (by decide +kernel) t525 t524
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t527 : (Cell.mk ![3,17,263,13043] ![3,17,263,0] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t528 : (Cell.mk ![3,17,263,13043] ![3,17,271,0] ![8,3,1,1] ![false,false,false,false]).safe := primePair 2 4501937324283 (by decide +kernel) t527 t526
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t529 : (Cell.mk ![3,17,263,13043] ![3,17,271,0] ![7,3,1,1] ![true,false,false,false]).safe := unpacked 0x60000b80012940818402c78800b7c1214081634c0003c0104c0155490a04301631c0003c30824281635402b7c6060820162d40003c0000e018308057a10000f0000583030302bbb800078020a860c20c02bc4802af8c2018302bd48077f941448102be88099f80bb9900419402c1680c5f981818502bb6800078e1418302af38000792041040295d8000780001a40c10a02c818234780002e04281022fa800078a0c085022fb8020780002dc30512045c70000f00405140830c045e30054f0428106045ef009bf182890c045bb0000f18085140458f0000f14208060452b0000f2828606044530000f1c18508042cb0000f24283020460102cbf030f3c0009c0000cb0e0c2810b4c0003c4161c1810b7401bbc310105810bc402cbc416041010ccc03dbc0000c306084810e4c053bca0a18181114c064be8183040421f0000f2050306042230042f0c289060425b0086f00ca30c4810c041f90000f3410302041330000f1c18508042cb0166f2428302046010380f0000303d85c00096c38514037610000f145020e0374f0000f0c103240371b0000f0c48212036bb0000f3c083160378d010ef2428116035ef0000f0196301aa51c3020e0392f01bef247030e03f7d0218f181850204c55096bf207860c065ad0e6ff0418306000fb0eb3d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t530 : (Cell.mk ![3,17,263,13043] ![3,17,271,0] ![7,3,1,1] ![false,false,false,false]).safe := powerPair 0 t529 t528
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t531 : (Cell.mk ![3,17,263,6521] ![3,17,271,13037] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0xa0c20301868800078c101040183880007920c0850189c8042f9010191017c180007808698090a8c0c28701634800078604183000808000680de88c044830130780007820c1830007d80006e781041803c7a0005e303063003ce2008de1840c0c03dba0115e000078e0818700f0b8001780002860418300080809e6e06302806e740003cc0a183806e0c0003c6080c3006d640003cb020c3006f140327c0434e030c08036aa0001e00007c3080c1806cec000fc011cc6040c2006d1c016fc4060c1006cdc0003c6080c3006d6404e3cb020c3006f1405f3c0000c07517000253c1820801af30016f0c08306001010363d143010a01c8103a7f301830a01fa5056bf18089060260f05aff0418306000fb0000d06371 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t532 : (Cell.mk ![3,17,263,6521] ![3,17,271,0] ![7,3,1,1] ![false,false,false,false]).safe := primePair 3 13266082345679 (by decide +kernel) t531 t530
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t533 : (Cell.mk ![3,17,263,6521] ![3,17,271,0] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x11018080a40c0003c00fc4000140000400007010c14051da0001e008224060218051ee00abe0000270110180520a0279fc20208500a3040003c0001784281010145d800078023a82085020145e802df8e080820146a807d7809f0940808e0144f800078c143820146d80cb780000d0814080a0f40003c70608080a16c0107c61004100a06c0003c0324441618380a19c0377c0000780002881408301361800bf8a041880135980007921028101364804ff86201870134f800078c180830133d80007a20c4840136a80b5f80d788c08203013d980e1f80002882c20e01491835f7800008c0c28701634838b780000c0c483011c78000780200800008e08189011ca80347c906186008dac0003c3120c3008e0c0117c00007020506023530000f004210c30c08023630056f00001e020c3008bdc0003c302380808c24010bc02184506043008d14026bc30e081808e9c0b57c00004b060410091e40cb7c0dc5400006080820087740003c3041010087940103c40410180875c0003c3080c10087c40323c8061808086cc0003c4060c10088840543c06504a0404280853c0003c07b1602063c0457a0001e78314080453e0001e305020c044fe0001e2030608044420001e50202140429e0001e0000a02ca23050808045c206f3e0000381890401ec70000f241010401ec10000f181831801e710000f0c2060601edd00c9f1c1030e01e170000f0151501651143010a01c810000fc4040401aad0000f0c1880801ab10040f202020201aab0000f180830601ac900c8f085050201a870000f1c2830201a2d0000f000053c1820801af301a8f143010a01c8101ecf02301301830a01fa50401f18089060260f0baff0418306000fb1361d000010c10c02032cf13b9f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t534 : (Cell.mk ![3,17,263,6521] ![3,17,271,0] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t533 t532
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t535 : (Cell.mk ![3,17,251,6521] ![3,17,271,0] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 13298034540785 (by decide +kernel) t459 t534
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t536 : (Cell.mk ![3,17,251,3251] ![3,17,271,0] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 66143574300997 (by decide +kernel) t432 t535
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t537 : (Cell.mk ![3,17,251,3251] ![3,17,271,0] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x380001800ba863838600b938015f800019c1c30200b91800078e1810a00b8780007940c70700b998085f900428100b75800078000180002821418300bd980ddff000351010306015b50000f081831a0159b0000f34103020158f0000f1420206015bb00e3f012730808316015490000fe082061802a560001e181040c02a6e008fe1030c0402a520001e019e6583020802a7a01c7e301040c02a3e0001e7820e14029960001e00006101062c02a920387e040ebc0c183009f6800078a1010700a1080217804318424206009d780007806f2820c30c00a3a80797861c28100b0c82687860c281000778389ee0c2810007780006f0a044803b6c0003c906083803b0c0003c0000e021840038ec0003c6100c18038bc0003c70404300392c0213c2061c10039640323c0430cb060c2003a1c0483c00014502083803be40847f080c10038740003c0000c3061018038840153c40608180385c0003c70a0428037cc0003c0000c04d16c0820200d850000f105810400d870042f00863009a50c0830400dc900aef205031000d3f0000f201830800e27027ef0c18502000ef0000d201811600fbb055bf0c28f0e012d105dff000030c1830a000f10d8ed3c28404019450dd2f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t538 : (Cell.mk ![3,17,251,3251] ![3,17,271,0] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t537 t536
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t539 : (Cell.mk ![3,17,281,5689] ![3,17,281,6491] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x2181060c030e20001fc1060c280619c0003c3020c18061c4011fc022c45060418061dc0393c00006890808030920001e008221830a24030aa00abe000030101180181d0000f0c20202018350041f008512420206018430099f3028608017ff0000f0000118283020187d031ef0362303765e0006a2060a0402f92002fe2840c1402f9600b7e305021402f7e0001e085081802faa01c7e6050c1002ffe024fe3050604030fa02d7e035e60000a03ae3c18206017950000f0c383040179b0041f0c103080178d0000f2818e0e017330000f010d12008502016eb0000f0165301795e00006283061c02f4a0001e00007c18206017950000f004130c383040179b0055f0c103080178d0000f2818e0e017330000f2008502016eb0000f0000301e8501fc10428306017b3039df (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t540 : (Cell.mk ![3,17,283,5689] ![3,17,283,6491] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0xc000840059e0000e002a600a6bc0000c0001400ac430a242006134029bc000045121010061240003c000040000c30614480615405abc000068001880000880818400c1d800078000080419c040460060740003c010440154c3080808060d401a7c0000490808180610c0563f1820502017f30000f00461042840c017d50000f3028608017ff009ef0000118283020187d0454f000030000500001e00066002ea103082402ef60057e184120802eee0001e00006482140c02eba0001e182061002f1a0217e5031c1c02e660001e032624010a0402dd60001f0001700155e0000a002e2184060c02d5200a9e00002203061402d3e0001e00003c000d430a101005a4c005fc5080878059d40003c027c4306142005a5c02cfc00004606101805abc083fc00007c18104016690000f0042128185080163d0000f000011010f060166f00aef2008502016eb0359f039d3c28404016930000f00001142021e016750000f00001000030c185080169700c0f000011818406016af0118f00001800008000380000843c18100b36800078000080000805499e0c08200b3480007f000030410a060164f0000f085030a016450000f0c0821401655009ff000033c181040166900f7f013b128185080163d0000f000011010f060166f02a8f2008502016eb045cf0000304b45000010428306017b30a78f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t541 : (Cell.mk ![3,17,281,5689] ![3,17,283,6491] ![9,3,1,1] ![false,false,false,false]).safe := primePair 2 22025135456527 (by decide +kernel) t539 t540
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t542 : (Cell.mk ![3,17,281,5689] ![3,17,283,6491] ![8,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t543 : (Cell.mk ![3,17,281,5689] ![3,17,283,6491] ![8,3,1,1] ![false,false,false,false]).safe := powerPair 0 t542 t541
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t544 : (Cell.mk ![3,17,281,4877] ![3,17,283,5683] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x8201420057140003c010845080818056ec0003c0268e01420200ae080007904028400ae28021f804388a1010300add80007800018079ae1018300a8580007840c20300a888020780420880c18300a8280007800008c0410300a8f8078780000cf041c280532c0007c0634c068542020c580552406d7f80019f0000300175e00066002ea082020802c1e0057e101040c02c120001e103022002bee0001e00006281040402c26029be4100a1002b8a0001e284040c02b760001e000060000b88020c029320001e18310040293e0081e40106180291a0001e3830620029420191e7820e14029960219e02a07900418600a46800178e0c18800a50802379e0838500a65804578000180712840418b00aa4812d7826f8f0a0410058540003c50208080584c0003c8201420057140003c5080818056ec0003c0434c048542020c58055240003c05e4450208180043c063770c0404028de0001e6020208028d60001e1010424028b20001e01922284041c028420001e02426026aa10908180275e0001f8602020146f0000f0041330101040146b0000f0808212014590000f142020e014210000f0000301355808506013570000f1418406013490000f0c20304013450000f182830e013190000f1c1010a0135d010cf0150301645084840c013af0178f0305114082060010f0000d04186180147504eafe000060000a183063c029ce0057e1831e08029c60001e00006203060c02a0a018fe301040c02a3e0217e7820e14029960001e000060000a101062c02a920377e281040c0021e03ffb80002c840c200273e0001e20610040273a0001e4010a04027220001e3820214026ba0001e021c784010a013930000f0000310308020139d0055f2008502013910000f1c1010a0135d0000f0000301355084840c013af026bf14082060010f02c5d0418618014750309f05901 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t545 : (Cell.mk ![3,17,281,4877] ![3,17,283,6491] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 13436001981977 (by decide +kernel) t544 t543
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t546 : (Cell.mk ![3,17,277,4877] ![3,17,277,6491] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x1418106018770000f0c18512018550000f2420206018430000f3028608017ff0000f18283020187d010df01513016550428306017b30000f01bd10c38502016190000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t547 : (Cell.mk ![3,17,277,4877] ![3,17,283,6491] ![8,3,1,1] ![false,false,false,false]).safe := primePair 2 4467573391629 (by decide +kernel) t546 t545
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t548 : (Cell.mk ![3,17,277,4877] ![3,17,283,6491] ![7,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t549 : (Cell.mk ![3,17,277,4877] ![3,17,283,6491] ![7,3,1,1] ![false,false,false,false]).safe := powerPair 0 t548 t547
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t550 : (Cell.mk ![3,17,277,3251] ![3,17,283,4871] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x280003840c0890092f8000786044860092980007804f99208181009388059f9218303009208000798104820093c809df8000180002d000371408906011690000f1c281120116f005bf3010104011a1009ff2018602011c300e3f01273e089060c022c60001e281120c022d2008fe000063850224022de013fe60202080234201c7e4030c0402386024fe0000602fea185060c02456059df8104820093c8000780211802b2861418300915800078a041030008780576e0004b8502140210e0001e2810a040210a0001e2810614020d20001e481041c020560001e021860240a2810614021260269e281040c0021e0001a4830608022be03a5e0f82208206040021a0001a403022c01f760001f80012e0000a002ce0850214020f60081e0000740001c10a0418041cc005fc016cc5021408041e401bfc502140804214052fc5020c28041a40003c9020838040ac0003c0000c000145020c280424c08ffc9060c100457c0a0fc1040c08004340b1f6c0820200d850000f105810400d870042f00003000050c0830400dc900aef14082060010f00f2da0006e106020c019f6002fe3020c0401a0200b7e4010a0401a3e013fe01c660000b86081830067580007860c18100671800079c180820065a8000780001807128c041820067b807b78a04103000878122e90281880069f8144f900c184007138201fd83020c01f5a0001e182021801f2a0001e010c65020c0401eb20001f80013860c101007d08000780001820c182007d180377960c083007d6805978608086007ca8000780001e5020c0401eb20005e0328bc2811200edb0000f241820e00ec30000f00853009952c1830800e870000f140820e00ef900f1f201830800e270000f04103020010d03ffd201811600fbb088af0bd91 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t551 : (Cell.mk ![3,17,277,3251] ![3,17,283,6491] ![7,3,1,1] ![false,false,false,false]).safe := primePair 3 13369979441873 (by decide +kernel) t550 t549
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t552 : (Cell.mk ![3,17,293,3251] ![3,17,293,6491] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0xa00063400004005dc10a0c080374c0003f8214181006e98001f8023880000807a98a0c083006e680007800008c04283006ea80b0f800008e14085006f980dcf8000280001e182021401b7a0001e008c22830c1001b460001e000039604101006c28000780230882c082006c3802d780002800018604182006e480bc780000c0004ca062008034f40057c0000600880200d2b0000f004210c4011000d2d0056f00001e086041801a060001e000062810c0801a1e00b7e3020c0401a020001e01c624010a0401a3e01efe04acb40c4010069e8000780000c01100401a560001e00842188022001a5a00ade0000381060200d010000f00411200850200d1f0055f0000501b13e3010404019660001e008e20000270602080196a00dfe0166a018e63010608019ee01b7f8a0430200687800178c08301006808000790042810068f804578000280001d00003180830400cf70017f01511205031000d3f06b3f00001201830800e270b00f201811600fbb0b44f000010c28f0e012d10b9cf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t553 : (Cell.mk ![3,17,277,3251] ![3,17,293,6491] ![7,3,1,1] ![false,false,false,false]).safe := primePair 2 30958396899605 (by decide +kernel) t551 t552
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t554 : (Cell.mk ![3,17,277,3251] ![3,17,293,6491] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x500007041041000d690000f080820800d79005bf082081400d550000f00e312c0820200d8500f7f00001105810400d87014ff000050c0830400dc901a7f00001a062008034f40003c3100440034b40003c0218480214080347c0003c00016182060c019d60001e00003c30604700331c0003c3023830032ec0003c022c43060c080338c027fc00004e0c0410032d40003c065146020c10033dc06a3f83010400cb50000f00005180830400cf70056f009a1205031000d3f038cf00001201830800e2705e3f04103020010d0627d201811600fbb066bf000010c28f0e012d106c3f1c28104001150707d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t555 : (Cell.mk ![3,17,277,3251] ![3,17,293,6491] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t554 t553
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t556 : (Cell.mk ![3,17,281,6521] ![3,17,283,7321] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x70003300175180850e01c730000f00003e3c18200e2580007802098a1c78300e27802af9e0c10300e228000780b00881418100e158000780000f041860601bbf0000fe0830c0c0377e0007e008e7c106181806efc000fc0000c016d430c0c6006e9c0003c606302806e740003c0000cc0a183806e0c0003c6080c3006d640003c08d44b020c3006f140927c0000c0001682810a01a7d0000f00001850220034d60001e0000a2811004034d20001e012e22810a04034f60157e00003c000d420e1418068bc005fcc041c28068d4016fc027c480230100693402cfc214140806a1c0943c0000780002861408200cc9800078a0410900cc080007921078500ca880007820c28100ccb8071f921820900cda8093f80b588e1418100d1680bff82359e0880230034a20005e008c22811004034d200b5e00002000062810a04034f6018de00003c0000c1180838068fc005fc016c4c041c28068d40003e6020e140346a0003e008a60000240118080349a0241e10a0a040350e0505e00003821408500d0b80007860428100d10802378a0c08500d118045780001e2810a0c034220005f808310019ed0000f004130c4090c019cf0000f0c30106019fd0099f020512430412019b50000fc9083c2806544000bc10614080665c011bc90c1048066d4022bc0338470a0c08068b40cffc0000c19c54f06082006bcc2c13f2410302019a90002fc28104019930000f1408212019810000f008432420f0a019510000f04185020199700dcf2430412019b50166f1c2830201a2d01aaf00003000053c1820801af30216f025a114082060010f1237d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t557 : (Cell.mk ![3,17,281,7331] ![3,17,283,8123] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0x700003000050c48c1201cb70000f006f1246090201cb50000fc000149182408072d4005bc016840000e40880201ca30000f00421044010a01c990000f009a3304811001ca500aef00001201891801cc9024ff00001101830a01d5302a7f00003000051c1030e01e170313f0000114082060010f036bd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t558 : (Cell.mk ![3,17,281,6521] ![3,17,283,8123] ![9,3,1,1] ![false,false,false,false]).safe := primePair 3 22196669914241 (by decide +kernel) t556 t557
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t559 : (Cell.mk ![3,17,281,6521] ![3,17,283,8123] ![8,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t560 : (Cell.mk ![3,17,281,6521] ![3,17,283,8123] ![8,3,1,1] ![false,false,false,false]).safe := powerPair 0 t559 t558
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t561 : (Cell.mk ![3,17,281,8147] ![3,17,283,9769] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t562 : (Cell.mk ![3,17,281,6521] ![3,17,283,9769] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 52880453148581 (by decide +kernel) t560 t561
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t563 : (Cell.mk ![3,17,277,6521] ![3,17,277,9769] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0xe186022c04bc20001e1030c0404bee008fe483040c04c0a0117e019e6301161004bb20001e0880c0c04b560001e902080c04a7a0001e035e25830208048f20001fc000c4606181808fcc005fc000063030418047c60001e1860608047de008be00003030206023bf0000f004110830308023d50055f0000120086060240501b9fc08141808d4c0003c30c302008d8c010bc02184506043008d140003c30e081808e9c037bc00004b060410091e40ccfc0ddcc1649700005001619080c18088940003c2121018088ac010bc2140848088e4021bc60a0418089fc032bc4060c10088840003c05484a0404280853c0003c06a8c06f97c18a040229f0000f18281060227f0000f1018304022210000f281010a0214f0000f010e3a04302011318000780001c84060c0444a0001e109080c044560085e010c610a0424044720135e305020c044fe0267e2030608044420001e50202140429e0001e000060426a069223050808045c20a5fe00003e1808600f8080007960c08800f9c80217861030300f6e8000780651806f28e0818700f0b80007809b08a1808500e4080007e0000e000060000a189100c039e60001e4880624039c20001e000060831220039f201b5e182120403a42023df43123048072dc0003c9182408072d40003c022ccc120440072940003c806246007324038fc4060c280754c0a27c0000c000147040c380785c0bd7f00005808080806aac0003c6020c1806b24010bc214140806a1c0003c70a0c08068b40003c0438f140850201a7b0002f2008c0401a4d0000f085050201a87008af1c2830201a2d0000f00003012653c1820801af3025cf143010a01c8102b6f06331301830a01fa507d5f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t564 : (Cell.mk ![3,17,277,6521] ![3,17,283,9769] ![8,3,1,1] ![false,false,false,false]).safe := primePair 2 4467573391629 (by decide +kernel) t563 t562
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t565 : (Cell.mk ![3,17,277,9781] ![3,17,277,11399] ![9,3,1,1] ![true,false,false,false]).safe := unpacked 0x38001980002862420501365800079210281013648000780001f0000520187040269b0017f0c3820c0268f0000f009f30c4030e0269f00b3f18301060267b0000f4418908026d50202f1810406027b30246f0000300005105841c0292302b2f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t566 : (Cell.mk ![3,17,277,9781] ![3,17,277,11399] ![10,3,1,1] ![false,false,false,false]).safe := unpacked 0x1c21a20500aea40003c0000c0001440434400aef401bfcd1028100ae940003c30808680af3403dfc0000c60c10180b024053ff8001a9218082015b4800078a24301015b6802df804f9940c1060159f800079028101015d1807bf816708a0c2030156e800078000180002d000311438202028d90000f000011c10104028d50000f000018e082c051020001e0000a1011c100512e00a7e7041618050ea0001e01b6250202380513e01dfe3050e08051b603f5e00003480208200a04c0003c4060c100a00c0003ca0c243009f140003c61004100a06c033fc044c441618380a19c049fc00006900c3820134d8001f861c106013478000786201870134f8045f8c180830133d80007a20c4840136a8089f80ab88c08203013d980b5f82c01f000330017118383040285d0000fc60e0c100a174000bc01184b0c1c180a1840327c000040000f0002700003102810c02831002af1408610028210000f14205020283d00b2f00f61e08610040503e0001e008e2000022810c200504200dfe000022840a040507a018fe00002023e63830404050b6047bf004104014098000780210880c182014018000780000805719418486013e2800078c200820140d8083780000882c30701433828a780000c10182013d78000780201880c104013d3800078410281013cd8000780001c040c0809dac0003cb08081809db40107c0214c1062c2009ddc0267c302182809d540003c08445106242009b540003f1030206026350002f181030c026290000f00003181840c0263f009ef18301060267b00e2f4418908026d50126f016a11810406027b303e7f0000309ab5105841c029230f53f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t567 : (Cell.mk ![3,17,277,9781] ![3,17,277,11399] ![9,3,1,1] ![false,false,false,false]).safe := powerPair 0 t565 t566
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t568 : (Cell.mk ![3,17,277,11411] ![3,17,277,13037] ![9,3,1,1] ![false,false,false,false]).safe := unpacked 0xc30a04280badc0003c011940168450214180bac40003f8214186017528001f80239e0000e085061805d4a002de0000600dca2810a0c05d6201bbe024225030a0405d8203cfe2830c0405d460001e0000200007c0000f80019860c28a0172d800bf8039286145020172b8000794086030171c8000780870980c0820171980007c30614500b96c0007c000140000780018800008015a800008a2810c0171f8000786145020172b804bf8000094086030171c8000780000d101830c02e0d0003f0c2030602e190047f008b1301810402e33009ff029731c1830a02e6f0411f000013410a0602ecd0700f00001c0009460c04400b6d4005bc60220080b6cc0003d10c18080b714027bc0000f03021402d4d0000f286060402d610042f00863200850802da1009af01d41281030802d3b0000f000010c1860602e070240f202032202f8309dcf000030000500001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t569 : (Cell.mk ![3,17,277,9781] ![3,17,277,13037] ![9,3,1,1] ![false,false,false,false]).safe := primePair 3 26492715150441 (by decide +kernel) t567 t568
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t570 : (Cell.mk ![3,17,277,9781] ![3,17,277,13037] ![8,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t571 : (Cell.mk ![3,17,277,9781] ![3,17,277,13037] ![8,3,1,1] ![false,false,false,false]).safe := powerPair 0 t570 t569
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t572 : (Cell.mk ![3,17,281,9781] ![3,17,283,13037] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t573 : (Cell.mk ![3,17,277,9781] ![3,17,283,13037] ![8,3,1,1] ![false,false,false,false]).safe := primePair 2 4467573391629 (by decide +kernel) t571 t572
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t574 : (Cell.mk ![3,17,277,6521] ![3,17,283,13037] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 26425061025295 (by decide +kernel) t564 t573
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t575 : (Cell.mk ![3,17,277,6521] ![3,17,283,13037] ![7,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t576 : (Cell.mk ![3,17,277,6521] ![3,17,283,13037] ![7,3,1,1] ![false,false,false,false]).safe := powerPair 0 t575 t574
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t577 : (Cell.mk ![3,17,277,13043] ![3,17,283,0] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t578 : (Cell.mk ![3,17,277,6521] ![3,17,283,0] ![7,3,1,1] ![false,false,false,false]).safe := primePair 3 13266082345679 (by decide +kernel) t576 t577
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t579 : (Cell.mk ![3,17,293,6521] ![3,17,293,0] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t580 : (Cell.mk ![3,17,277,6521] ![3,17,293,0] ![7,3,1,1] ![false,false,false,false]).safe := primePair 2 30958396899605 (by decide +kernel) t578 t579
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t581 : (Cell.mk ![3,17,277,6521] ![3,17,293,0] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t582 : (Cell.mk ![3,17,277,6521] ![3,17,293,0] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t581 t580
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t583 : (Cell.mk ![3,17,277,3251] ![3,17,293,0] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 66143574300997 (by decide +kernel) t555 t582
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t584 : (Cell.mk ![3,17,277,3251] ![3,17,293,0] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t585 : (Cell.mk ![3,17,277,3251] ![3,17,293,0] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t584 t583
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t586 : (Cell.mk ![3,17,251,3251] ![3,17,293,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8899446964487 (by decide +kernel) t538 t585
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t587 : (Cell.mk ![3,17,251,1619] ![3,17,293,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 48516495838345 (by decide +kernel) t425 t586
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t588 : (Cell.mk ![3,17,251,809] ![3,17,293,1613] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0xe202080c00c220007e0000a382080800c3e00b7f78c10306002ed800078023a8618206002f3802df841018200306805178c18182002e88000780e488e140820008a80006811098e14484002ae80007e0000b800128e082020030f800b78a041030008780006e08186002fd8000780201802a28618206002f3800078a04103000878000684101820030680787820818100086800068c18182002e8800078e140820008a8138680001d00033441810c0051b0017f0c8830200527005bf1810104005110000f1c28104001150000d86040400a2a0001e1810c0800a2e007fe0106a883021800a36012fe191060400a4e01b7e08206040021a023fb430302004cd0000f00005e0006a303020c0098e002fe281040c0021e0161b820c10009520001e0000a281040c0021e0001a181060c009820131e4850c0c0099e03a1e08206040021a0001a302020800a2204b1e38502080022a07ffa08866385121000aba0afde111437040c1800bb60001e0082a186081800bce00abe181060c002020139a104060800c1a01c1f818202005cf0000f00005a18181002d5800078020a8404101002e4802af860418300080800068c0c082002d3800078c18182002e880bb7820c1830007d80006819118e14484002ae80007860c185000788000681df0840c0830008381e96c2810a0040f0000f0c0850200419003ff00005241810a0041b0097fe08506040080e0007e008ea2830214007fa0001e2810608007e20001e2810a0c0081201c7e1830404008860405f01830a004930000f0041514082060010f0000d0c2840a004810000f1408b06004630000f04103020010d0000d0c18202004430000f1c281040011501a9d043331818406003d10000f048b10818106001070000d18203060049d04e3f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t589 : (Cell.mk ![3,17,251,809] ![3,17,293,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 13263133738561 (by decide +kernel) t588 t587
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t590 : (Cell.mk ![3,17,251,809] ![3,17,293,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x31010a04003730000fc0001c214080800dc40003c0000c404281000dcc01bbc02c94508085000ddc0433c3061408003bc05434306082000e840653c0000f061408003bc00037000251408202003350000f0808502003290000f0c18502000ef0000d1c281040033700e2f0000328101040036d017af0c1830a000f103aad1818406003d103eef0818106001070432d18203060049d0476f0c101060064104baf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t591 : (Cell.mk ![3,17,251,809] ![3,17,293,0] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t590 t589
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t592 : (Cell.mk ![3,17,197,809] ![3,17,293,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 13366212952297 (by decide +kernel) t408 t591
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t593 : (Cell.mk ![3,17,197,401] ![3,17,293,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 26561961001729 (by decide +kernel) t359 t592
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t594 : (Cell.mk ![3,17,349,601] ![3,17,389,797] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x3841010300177800078023ac10103001778000780002802a18608085000a88061ec0c20200171800078000280001d000330c20206002dd0017f0c1010a001510000d1010308002e70107f1c10404002f50252f10182020015b0296dc20508002bd0000f000030c1840a002c50054f0c203040015d0098de0000a00006205080c0054a0057e2840a100055600dfe1840608002ba0001a20508140056601efe2030404002b60001a202060c005ae04b7e00006183080c002c20b1bb40000c3040428009dc005fc306080800a04016fc4060818005d4027f46020c1800a1c038ff8001a84180830014680007d08301060028d0003f004730c106020029300b6f08183080016700fade0830608005060001e0000a00007c000d4005cc3040428009dc0003c306080800a0401bfc2060c200059c000346020c1800a1c059bc3040c18005bc0ba340000e800018a1808200132800bff0428602002690003f00475005b31430104002650000f10182060017500b3d18082060025f0000f0c103060016f0000d00003080850c0026b01eefc1010a001510000d0c18202002810000f1808306002870084f10182020015b00c8d010c3a1808200132800078610182000ae8020ef000050818302002570017f0c18106002510000f0c203040015d0000d18082060025f00e3f10182020015b0000d01f03080850c0026b0204f0c18406001610368d1420304002a10a45f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t595 : (Cell.mk ![3,17,349,601] ![3,17,389,797] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x1018206001750000de0006a104040c005de0001e00b662020610005ce0001e203040c002ea0001a3820808005ea01efe182060c002de0001a03802202060c005ae0001fc000c40001400004308081800b7400ffc4040c2000b9c020fe00002002ae0000200002104040c005de0001e012aa000022020610005ce0001e203040c002ea0203a000023820808005ea0441fc000c4005d450e082000be400afc000042060c200059c000368a1c1040017c8001f840c184000b38023e80458c0c20200171800078020286101030016e80007880818400173804c7840c184000b380006809008e082020017a809a78608183000b7816f680000d0818308002cf0000f004710c1840a002c50000f1018206001750000d80c103000ba8000680208881420500159800078608183000b780006f000350c20508002bd0017f0c1840a002c5005bf081830800167009fde0000a205080c0054a0001e2840a100055600b7e1030610002ce0001a20508140056601c7e182060c002de0415a049c2202060c005ae0845e14007450e082000be4000fc3080c1000574011f78001a86101030016e800bf880818400173802df8610182000ae800068e082020017a8071f880c101000ad8000680fb088081830016b8000781271860c203000b081316f0003508301060028d0017f0c1060200293005bf1018206001750000d1808306002870000f0c103060016f0000d016b1017f3080850c0026b0000f0c18406001610000d1420304002a1021bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t596 : (Cell.mk ![3,17,349,601] ![3,17,389,797] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t594 t595
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t597 : (Cell.mk ![3,17,307,601] ![3,17,347,797] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x2800018a1c1040017c800bf8e082020017a8000782141870009e8000688081830016b80007d061c10004e4000368a1028400155800078a0c3820009c800068814205001598045f82141870009e8088688081830016b80aa780cc1861c1010009b80006d08301060028d0000f0c10602002930047f1808306002870000f042830e0013d0000d01133080850c0026b0000f0c38202001370000d1420304002a101aff050a1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t598 : (Cell.mk ![3,17,307,601] ![3,17,389,797] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8831801229643 (by decide +kernel) t597 t596
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t599 : (Cell.mk ![3,17,307,401] ![3,17,389,599] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x60c2830011d80007840c184000b3802068608183000b780426f041830a002230000f004750c083060022d005bf101820600175009fdc283120020b0000f1018206001750000d0c185060021d0084f0c103060016f0000d14181060023301eff02fb30c18406001610000d1418902002090000f0397108085060014b0000d0820208001df0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t600 : (Cell.mk ![3,17,307,401] ![3,17,389,797] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 4501941518913 (by decide +kernel) t599 t598
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t601 : (Cell.mk ![3,17,307,401] ![3,17,389,797] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x14000cc3120430007f40003c1041c280046c016f4202083800494027f78218182000f98000780002800018e0808200099800068c0c104000f580007840410700092800069204303000fb809df800018a0c48100104813b7861c1010009b815d68404283000a5817f6f0000504284040018d0017f00003081830800167006fd0c103060016f00b3d80c103000ba800068808203000bf8020fd000330818308001670000d10104060017f0000f0c103060016f009fd1420208001850168f0000314085080019102b7fc08502001a30000f0c203040015d0040d081810a001a50084fc10302001af0000f0c1010a001510000d081810a001a50000f10182020015b00c8d00003e0006a202080c002fe002fe1840608002ba00b7a28404100030a013ffc000d4304042800544000344041018005fc0003c508082000614027fc40608080056c038f40828c502142000644087bc306101800584112b44060818006c41e27f0000700165000031030202001cd0000f1418704001390082d0820604001cf00c6f042830e0013d010adc0009c000140000c2080c10006dc00fbc1041018006ec020bc10a0c38004f400034604041000724042bc0000f8001a8818101000e6800bf8e0808200099802de8410302000e7804ffc0410300074c0003c1041c280046c01077800028818101000e68000782083850008d800068410302000e7804ff84041070009280b468c08082000e48000781699861c1010009b8173ef000350c10302001af0017f141870400139005bda0850214003320001e1810a0400346008fe2830e08002720001a10302140034a019fe085061c0027a0365a03ec7420208001850000f042830e0013d0000d008531408508001910099f0c38202001370000d1018206001b1032bf08085060014b094ad0820208001df115bf041830a0024114e1f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t602 : (Cell.mk ![3,17,307,401] ![3,17,389,797] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t601 t600
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t603 : (Cell.mk ![3,17,307,809] ![3,17,347,997] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x860c107001dc80007f00001000010c1820e003b9002bf006f5000011018304003c700dcf838306003ad0000f00005005411c18304003a90000f0c10706003b300acf00001a2050808007160001e1040a100071e008fe2840428006ee0001e019e218304100074201c7e085061c0027a0001b47060c1000ea40003c3041c1800ecc011fc5061c10004e4022f68808502001b9800078a1010a001bb8023f8a0c3820009c80006860c104001d08067f82141870009e80f168113082e49f08385020033b0000f00005041070a0033d005bf1c1010400355009ff1c28104003370000f042830e0013d0000d016b1017f328101040036d0193f0c38202001370000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t604 : (Cell.mk ![3,17,307,1009] ![3,17,347,1201] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x10000100155101830a004930000f006d3a2030614009260001f830a10009160001e0000a20306140092600a9e0130601e634000cc5081408011fc0003c016c430a10280120401bfc0000680001960c1840022a80007802d88a04583002318037f82141870009e80006d101830a004930000fa2030614009260007e008e61850814009020001e2830e080027201cdb83080c0089e0001e0080bc30610180113c000fc00014016ce0306080088a0001e0082a00aa6184060c0089200d3e5830610008aa02e1e2830e08002720001a281160c008c603f1e085061c0027a06cda07543810a04007f60001e0000a000062830214007fa00d1f4304181800f7c0003c011cc5020c1000fc4016fc502141801024052fc10a0c38004f400034074c430608080110c079fe183080c0089e0001fc30610180113c000fc011c4028143080c18011240003f880c182002228001f8023a861018300224802df804f8960c1840022a80d5f800008a0c3820009c8101e8a04583002318123f82141870009e8145e80000c3021408010640007c011540000490604280106c01b7c0000786042810020c800078023a920c0850020d802df804f88a0c3820009c8059ed00031141810a003fd0000f1408304003f10000f830418007ca0001e0000b060610007ae0001e0080a1820c0c007be00a9e2810608007e201d7e025e22830e08002720001a2810a0c00812044de085061c0027a084da0000218304040088608fde0f4a7028116004690000f0000514205020047f0055f0c2840a004810099f1c101040013300ddda184060c008920007e5830610008aa008fe3820208002660001a281160c008c6019ff01830a004930000f000050c2840a004810000f041070a0011b0000d1408b06004630000f080820e001250121d039910c18202004430000f03f130c38202001370405d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t605 : (Cell.mk ![3,17,307,809] ![3,17,347,1201] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 26492438315985 (by decide +kernel) t603 t604
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t606 : (Cell.mk ![3,17,307,809] ![3,17,347,1201] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x140000c3080c1801124005fcb060c2001154016fc1041c280046c027f45022c180118c038fc202083800494049f702140800fec0003c010178214083001fa800078604281001fd8023f80002804f98a0c085001fe8083f8a04182001f8800078e080820009980c7e8a042830020480e9fe0000e1810a04008320001e0000a000064830214008360105f4000ce084830021380007842418100212800078041a804b98404109002168055f920c0850020d8000782083850008d80a56d00033141810a003fd0000f1408304003f10000f041070a0011b0000d14085060040900e3f080820e00125037bd0c182020044305d6f000030c38202001370799d80820e0035f0000f0000500003838202003590000f004050000304107040035b0068f1c10104003550000f1418704001390158dc0001c005940000c502080800cd40003c202140800ca40003c5061c10004e40003470a041000cdc042bc10a0c38004f40bab40000ca04041000db40d0bf080c1800f2c0003c01017080c1800f2c0003c000140150f06083800ee40003c010140150c4060c1000f1c01a3c7040410004cc000343041c1800ecc0003c306082000e840003c202083800494000378428101001b880007800028808502001b9802df82083850008d804fe8a1010a001bb8071f860c104001d08093f84041070009280b5e80d79c04107001a38000780002c1c2810019d800078020282083850019e802a78e0808200099807668e08082001aa80987c1c101001ac80007800028208382001ad802a782083850008d800068e08082001aa8000784041070009280906d1408202003350003f1c10104001330000d0808502003290000f080820e001250000d1c28104003370113f042f328101040036d0443f0c382020013708c2d1818406003d10c8cf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t607 : (Cell.mk ![3,17,307,809] ![3,17,347,1201] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t606 t605
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t608 : (Cell.mk ![3,17,307,1213] ![3,17,317,1409] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x289080c00aae0001e0082a00aa6484060c00aa20001e3820208002660001a191060400a4e0001e101041c0024a0001a302020800a220001e037a3448406005570000f000010055500001c19106005290000f10183220052f0040f008450098124203060055100acf1c1010400133016dd86043020028b80007c30202005150000f0c0860400517003ff0083100dc500001441810c0051b0104f1c10104001330000d0c8830200527018cfa883021800a360007e382020800266008fa191060400a4e0117e019e3041c280046c00036a20c0860028d8000782083850008d800068644181002938045f8087084041070009280916c0c08300281800078208181002848020780422804c086041820027f800078e080820009980006f040410004cc00034010468c0c0830026380007860418300260800078e080820009980006806789214303002678071f840410700092800068c0808200288817a7d1818106004c70000f0c08306004c10000f041070a0011b008bd2428606004cf00cff080820e001250113d1810104005110157f019b10ab13 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t609 : (Cell.mk ![3,17,307,1423] ![3,17,317,1613] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x60818300176c0003c000140000c30c10300179c01a7c2080c100183402b7c7040410004cc03c7703040400b9e0001e0000a00aa7010a1800b660001e286060400b560001e0108a01306101040400b920159e38202080026602b3bc0000c2080c1001654005fc30208200167c016fc000140000f800018208385002bb800bf841c289002b2800078404107002c0804ff8071af0838512005650003f080820e005810047f00005009f310182020059301aaf1c10104001330000d1818104005a702f9f1830304005d104dafa00006382080800c3e002ff018206006070000f0c1030c005fb0000f00855c1030c005fb0000f0000500543c10306002ed800078020a802a98618206002f38034f84101820030680d7782083850008d800068c18182002e880007840410700092816ae84b60c20e1448015940007c000042020838016040167c000140000440608080164c0317c7040410004cc0427460604100169c0537c0000460c0c10017440697f80018880c10300303800bf80000c0c304002f980007802008608186002fd802a78000280000c0c1818017540003c0104460818300176c0157c026568001b8818303002ea800bf8c10306002ed802df80002805988618206002f380ba78410182003068173f82083850008d8195e80000c30208200167c0003c00014000070404100163c0003c010042020838016040003c02616020838016040003c000140150440608080164c0453c60604100169c0717f8608082002e5800078c0c101002e78023f8045a804f88404101002e4800078c0c082002d38000782083850008d809dec10182002ca800078604104002cf8020780002f041070a005770003f0838512005650000f080820e00581008bf00cf510182020059300e3f1818104005a701bff041070a0011b0203d024711830304005d105e3f080820e0012509aad000010beb3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t610 : (Cell.mk ![3,17,307,1213] ![3,17,317,1613] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 30960548578653 (by decide +kernel) t608 t609
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t611 : (Cell.mk ![3,17,331,1213] ![3,17,347,1409] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x100017001530418304004bd0000fe0006608306080097a002fe00b621830418009620001fc000cc3060830012c4005fc016c4000140000f80019800b884182030025180007800008041ac20c10180128c0007c000040001401b4c3041820012a40463c000043020c18013040c9fc0000490a18180133c0dffc6040410014440f0ff80019800b8860c8830029480007d0003300177000030c1910600529003ff0083110183220052f0106f0000500003000012420306005510186fc000840000400a9f000070016100003000010000100a450000300001c08604005170000f000050054300681441810c0051b007cf0c883020052701a0f00001e289080c00aae0001e008ea00b6600de2484060c00aa20001e191060400a4e0001f8000380001860c8830029480157880c191002978037780592800019210183002a8806d7f0000500173441810c0051b0000f0c8830200527006ff01d1114187040013902f0dc10112004eb0000f00005000030c08304004ff0068f00ac11418704001390000da1818100266800078020a802a98c0c083002638000786041830026080007807888a0c3820009c8000692143030026780a4f8c08082002888148f82141870009e84e5ef000030830406004a30017f00005000030c10608004a90083f0c08306004c100c7f141870400139010bd2428606004cf014ff1810104005110193f042830e0013d01d7d021b100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t612 : (Cell.mk ![3,17,331,1423] ![3,17,347,1613] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0xc00084000040000400f940000c00004000040001c000040000f80018d000310000700001003f3041010a005bf006af00001e000660850c0c00b5a0001e00b621010a1800b6600dfe00002286060400b560001e0000a0000600002101040400b9205a7f0c082080059f0000f0045580000c10182002ca80007802008604104002cf802a78000280609e082080c00b320005e104060800b2a0001e181041000b3e0115e0000a0000601ec3c000c430404100163c0003c000042020838016040003c02cd4031cf800018608082002c7800bf8404107002c080007804faf041070a005770003f0838512005650000f080820e00581008bf0000500e3301aa11018202005930299f1818104005a70515f000011418704001390884d1830304005d108c8f042830e0013d090cd0000100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t613 : (Cell.mk ![3,17,331,1213] ![3,17,347,1613] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 30960548578653 (by decide +kernel) t611 t612
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t614 : (Cell.mk ![3,17,307,1213] ![3,17,347,1613] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 13435196670263 (by decide +kernel) t610 t613
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t615 : (Cell.mk ![3,17,307,1213] ![3,17,347,1613] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t616 : (Cell.mk ![3,17,307,1213] ![3,17,347,1613] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t615 t614
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t617 : (Cell.mk ![3,17,307,809] ![3,17,347,1613] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 26526529619101 (by decide +kernel) t607 t616
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t618 : (Cell.mk ![3,17,349,809] ![3,17,367,887] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x404107001af8000780202f080820e0035f0003f00005005b3e1070404006b20007e008ea00b660820e08006b600dfe3820208006aa0001e1840608002ba0001a38502080066e0001e2030404002b60001a050c3c0000420e140800cec005fc00004000141041c2800cf4020fc00004704041000d54036fc0000602083800d7c0003c000160e080800d640003c010141041c1000d6c0153c03b04704041000d540003e02083800d1c0003c000160e140800cec0003c010141041c2800cf40153c704041000d5403b3c04c043080c10005740a236800188a041010019a8000784042810019480007d02182800c4c0003c202140800ca40107c021443080c10005740003470a041000cdc05f3c40608080056c000378001a8a041010019a800078608085000a8802dec2810c0031d0000f00005140860a003130000f0c1010a001510000d08085020032900dbf1c281040033701bef10182020015b0202d02461085d3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t619 : (Cell.mk ![3,17,349,907] ![3,17,367,997] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0xc20306003cb0000f0040500543006811018304003c70000f0c10706003b30000fc1820e003b90000f00005000031018304003c70068f838306003ad0000f00005005431c18304003a90000f0c10706003b300acf019c10c203040015d0000d0c18208003a10000f10182020015b0000dc1040a003970000f0000500003c0000c0001c00a9440a101000e2c0003e8814202001c58001f802398410284001c7806ef8a1010a001bb800078610182000ae80e6e860c104001d08108fe0c107001dc800078020280001880c182001e3803478608085000a880006c1c183001d68000780202802a18e0c182001d4800078608085000a8800068608383001d980787860c104001d080007880c101000ad8134682808c1c183001d680007800008000280000d000311c18304003a90017f0c1010a0015100d7d0c10706003b3011bf0000180002c0005440a101000e2c0057c00004208142000e3c020bf04102800e5c0003c0101401504208142000e3c0003c30404280054402b368808502001b980007802388608085000a8800068a1010a001bb804ffd1010a04003730000f0c1010a001510047d142021400377008bf00cf10c18208003a1037cf10182020015b0533d00001058b3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t620 : (Cell.mk ![3,17,349,809] ![3,17,367,997] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 44049457218413 (by decide +kernel) t618 t619
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t621 : (Cell.mk ![3,17,373,809] ![3,17,389,887] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x300007080820e0035f0000f005a180820e0035f0000f000010054500003e1070404006b20001e008e200b6b0000100157000010838202003590000fe1070404006b20007e008e20000a01e060820e08006b602e7f80013841c101001ac800b780002800018208382001ad8041780630880c103000ba800068e08082001aa80007e0000e101041c006be002de0000a00007c20e080800d64000fc011d40000c1041c1000d6c01bfc4060818005d404d7603040c002ea0001a3820208006aa0083e03fc3c000d4005cc502080800cd40003c4060818005d400034202140800ca40003c03dc470a041000cdc042fc3040c18005bc0003700027043050e003050016f0000500003140860a003130082f10182060017500c6d080850200329010af1c2810400337014efc0001c202083800d1c005bc000140000f841c2810019d8001f8023a8000182083850019e8037f840c184000b3809ae8e08082001aa80bcfc1010a0032b0000f00005000031408202003350067f0818308001670000dc0009c10a043000c740003c016940000c502182800c4c0003c2060c200059c00034202140800ca4042bc70a041000cdc08f7c3040c18005bc10fb4185078001882140860018e800bf800008000280000f043050e003050000f00005005b1140860a00313006ff081830800167014ad080850200329018ef000011c281040033701e6f0c103060016f022ad0000102823 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t622 : (Cell.mk ![3,17,373,907] ![3,17,389,997] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x3800188000280001c28101001b88000780200f000310850202003710017f00001006f500d731010a040037300ebf850202003710000f00005000031010a04003730068f00ac1101820600175022ed1420214003770272f000010c18208003a102cafc0001c00584306083800ee40003e183041c007720003e008ab000010000700001000010c1820e003b90051f0000500a93000011018304003c70198f08183080016701dcde107060c0075a0001e008e307060c0075a0001e0000200a8a0186780013841c183001d6800078000280001804108e0c182001d480007840c184000b380d8e8608383001d980faf80000c0004c0055f0000700161000010c1040a003970000f800008000080000801e98028b80000800008608205001cb8046f8068a8000180000f000310017510284040038b0000f8000b800008000080002c0005440a101000e2c0057c02a8e8814202001c58001f80001802d88410284001c780ce7840c184000b380006d000331010a04003730000f005b10818308001670000d14202140037700b3fc0001c304102800e5c005bc000140000e8814202001c580007d10284040038b0003f0047308205080038f00a2f0818308001670168d818308001670000d1420214003770040f023010c18208003a10717f0c103060016f0bc8d0000100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t623 : (Cell.mk ![3,17,373,809] ![3,17,389,997] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 44049457218413 (by decide +kernel) t621 t622
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t624 : (Cell.mk ![3,17,349,809] ![3,17,389,997] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 13298298782049 (by decide +kernel) t620 t623
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t625 : (Cell.mk ![3,17,349,1009] ![3,17,367,1103] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x6080820021f80007800008000280001c000040000c0001e00026002ae082120c0084e0053e0000210906040084a0001e00002022cb000010015700001084830200425003df000010000500a9308082120042d01e7f00001c08502004190000f000050054300681241810a0041b007cf000010c203040015d038fd8000180003c0004c0055c10a041800fd400a7f000070428106003f50016f005a100001000050c08502003fb012cf0000300001141810a003fd0198fc0001c106083000f94005bc0168401b94304181800f7c0003e0830418007ca0003e000020000b0000100007000010830308003d70000f00001009550c10606003df00a9f015a3a1820c0c007be0007e0000600b622810608007e20547e00003810a04007f60001e0080bc10a041800fd4000fc302140800fec011fc00014027cc506042800ff4041fc5020c1000fc40003c063c43080c1000574068f45021418010241afbf000270c101040043f0016f0000500003c0009c2120c0801094005bc016940000c2020848010b4020bc3040428005440003490604280106c0003c074045021418010240003c40608080056c08a3700027041820c003e50016f00005830308003d70000f004050c10606003df0054f000030c1010a00151011ad1408304003f1015ef14085060040901a2f10182020015b01e6d022a1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t626 : (Cell.mk ![3,17,349,1109] ![3,17,367,1201] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x200002000060000e0000200002205022c008d200cbe0000a000062840a04008fe01a3e000021850814009020253f00005e00066002e21830a10009160001f80013860c28400245800b7802d0806ea880c185002498078fe0c28400245800078000080002880c18500249803478056180000d0003314205020047f0000fa00007028116004690000f000050055314205020047f0069f00c410c2840a004810133f0c1010a001510395d0000180009c0000c0055c1160c180117400fbc000040000402a940000c0000430404280054400037860c203002278000780238802da8037986101830022480007e0004e183080c0089e0001e00b4b83080c0089e0001e0000a00a87018304004450000f00415005530c20306004490069f018310c1010a001510000d2c183080045502a2fc184060044f0000f00405e183080c0089e0007e0000a00b67018304004450000f00415005530c20306004490069f0c1010a001510170d2c183080045501b4f01f811408b0600463061cf10182020015b0bbad00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t627 : (Cell.mk ![3,17,349,1009] ![3,17,367,1201] ![7,3,1,1] ![false,false,false,false]).safe := primePair 3 13297757717571 (by decide +kernel) t625 t626
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t628 : (Cell.mk ![3,17,349,1009] ![3,17,367,1201] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t629 : (Cell.mk ![3,17,349,1009] ![3,17,367,1201] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t628 t627
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t630 : (Cell.mk ![3,17,373,1009] ![3,17,389,1201] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t631 : (Cell.mk ![3,17,349,1009] ![3,17,389,1201] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 13298298782049 (by decide +kernel) t629 t630
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t632 : (Cell.mk ![3,17,349,809] ![3,17,389,1201] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 26492438315985 (by decide +kernel) t624 t631
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t633 : (Cell.mk ![3,17,349,809] ![3,17,389,1201] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t634 : (Cell.mk ![3,17,349,809] ![3,17,389,1201] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t633 t632
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t635 : (Cell.mk ![3,17,349,1213] ![3,17,389,1613] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t636 : (Cell.mk ![3,17,349,809] ![3,17,389,1613] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 26526529619101 (by decide +kernel) t634 t635
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t637 : (Cell.mk ![3,17,307,809] ![3,17,389,1613] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8831801229643 (by decide +kernel) t617 t636
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t638 : (Cell.mk ![3,17,307,1823] ![3,17,311,2017] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x2101040c00f860003e00002202020800f9200b3e00003c206101801ed4000fc011c43080c5801e7c0003c000041040c2001eec02cfc06a1406f0f1018b020079d0002f0c203160079f0046f0410308007bb008af00ce50000300f61b004483003b980007802129604401003c5802b7804e980588862c088003c68062f82083850008d80006f000030c20202007cd0017f1010104007c90000f0410308007bb0000f00e35808082003e4800078208184003dd8000780002804c9d2c088020078b0000f004730c581100078d005bf041070a0011b0243d02871a305020800ea20007e00007c4040c007130000f00415e20206003898000780002802a9d00033202060a007090017f0818710007270119f041070a0011b0000d01fc1241830c007610210f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t639 : (Cell.mk ![3,17,313,1823] ![3,17,317,2017] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x40004c202081801f0c0003f0808206007c30002f004611010104007c900b3f00001e00066103080c00f6a0001e00b62184062c00f3e0001f018b020079d0000f0c203160079f0041f008510410308007bb014cf000050000300001b004483003b98000780210802b29604401003c580357c01120c00ee60001e008420000a581100400f1600d5e015c7004483003b980007800029604401003c5802b78000180570862c088003c6811af8e080820009982a8680000c710103001c4c0007c000140000f0002100003000010000100527000010000300001103050c006fd00a2f0000100fa500003202060a007090122f0000108187100072701e7fe1860a0400eaa0007e1830c1400eae008fe01162013ea305020800ea20001e01ee7c000cc30c140801d54005fc306182801d5c016fc027d460a041001d440003e8c14082003a88001f8023980a90f0c388080071f0003f1c4040c007130000f008b5009f3202060a007090000f00f71081871000727010bf1c101040013303c0d00001241830c007610643f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t640 : (Cell.mk ![3,17,307,1823] ![3,17,317,2017] ![8,3,1,1] ![false,false,false,false]).safe := primePair 2 8831004311845 (by decide +kernel) t638 t639
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t641 : (Cell.mk ![3,17,307,1619] ![3,17,317,1811] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x50c041001bdc0003c0104401554602081801bc40003f800188a180820037b800078000080002f00031000010c48306006d30000f0818906006d9006ff0000100c751808206006f100dbf01a23a000660000e00006286020800dee007fe0000b4602081801bc4000fc0000c03c8680019d02182801a8c0003c010540154c40a043001ab401a7c031049060c1801b340363c7040410004cc00036c10312006df0000f000030818906006d90000f009751808206006f100abfe189060c00da60001e103120c00db2008fe0000a301040c00de2013fe01c6783081400d760001e0080a00a86205021800d5a0001e483060c00d9a0159e38202080026605b3a063a3c104300801a0c000fc0000c2180410019fc0003c502086001a14027fc000140000f80001f000330410314006650017f0072500003300820600679009afe18a0a0c00caa0001e0000a00b674181060064d0000f00415005532828302006530069f0818a0a0065b011cf1c10104001330000d038d118281040069d03a1f080820e001250000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t642 : (Cell.mk ![3,17,307,1619] ![3,17,317,2017] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 26561690470139 (by decide +kernel) t641 t640
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t643 : (Cell.mk ![3,17,307,1619] ![3,17,317,2017] ![7,3,1,1] ![true,false,false,false]).safe := unpacked 0x410c02006830000f003f308601040067f0000f1408218006850097f0000500003c1040c50019940003c011940000cc020818019e401bbe80019f14181060064d0000f00475005b3282830200653006ff0818a0a0065b00caf041070a0011b02c3d18281040069d0307f080820e00125034bd1828602006fb038ff (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t644 : (Cell.mk ![3,17,307,1619] ![3,17,317,2017] ![7,3,1,1] ![false,false,false,false]).safe := powerPair 0 t643 t642
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t645 : (Cell.mk ![3,17,307,1619] ![3,17,317,2017] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t646 : (Cell.mk ![3,17,307,1619] ![3,17,317,2017] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t645 t644
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t647 : (Cell.mk ![3,17,307,2027] ![3,17,311,2221] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0xc10c12008710000f00401304840a0085f0000f00985860908008690000f0c10c12008710040f00841304840a0085f0000fe0006200002000026090814010be007fe0106a02e67843048400434800078608609004388023798242050042f800078000280001807b0c0a0410021640003c0104450208180214c0003c0265402b4e050208010b20001e281040c010a60001e010ab408206008530000f00005005530102124205020085d01d7f041070a0011b0558d8202180102a0001e007e200a661010c0c0101e0001f40001c10c0c28020140003c016cc20218180203c01bfc02cc400004502080802084061bc000140000c00007800018614385003f6800078a1c281003f580007804f88e14085003f080007f00033001711408506007db0000f000011c2810a007e10083f00c758a04283003ed80007800008e14085003f0802cf8000280589800008c0c287003fb8155fe0a04100208c0003c5020808020840003c021540264c02b44606143801fdc0003c1041c280046c041748021828020a418fbf1438502007eb0002f1c2810a007e10000f0000500003181850e007f700b2f041070a0011b00f6d200860a00829013af017e1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t648 : (Cell.mk ![3,17,307,2237] ![3,17,311,2423] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x200006000034000dc005cc30808080236c00afc01bc4306101002374020fc000042060c20023840413c000140000e40404040117a0001fc000c411010180227c0003f82202030044f8001f80238f0000104404060089f0017f00001006f30808808008a50139f000011010110008ad0191f000012020202008bd01e9f022d5000031010110008cb029af000012c08604008f50462f041070a0011b04a6d00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t649 : (Cell.mk ![3,17,307,2027] ![3,17,311,2423] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 35322620545179 (by decide +kernel) t647 t648
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t650 : (Cell.mk ![3,17,313,2027] ![3,17,317,2423] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t651 : (Cell.mk ![3,17,307,2027] ![3,17,317,2423] ![8,3,1,1] ![false,false,false,false]).safe := primePair 2 8831004311845 (by decide +kernel) t649 t650
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t652 : (Cell.mk ![3,17,307,2027] ![3,17,317,2423] ![7,3,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t653 : (Cell.mk ![3,17,307,2027] ![3,17,317,2423] ![7,3,1,1] ![false,false,false,false]).safe := powerPair 0 t652 t651
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t654 : (Cell.mk ![3,17,307,2027] ![3,17,317,2423] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t655 : (Cell.mk ![3,17,307,2027] ![3,17,317,2423] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t654 t653
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t656 : (Cell.mk ![3,17,307,1619] ![3,17,317,2423] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 22094389708751 (by decide +kernel) t646 t655
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t657 : (Cell.mk ![3,17,307,2437] ![3,17,317,3229] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t658 : (Cell.mk ![3,17,307,1619] ![3,17,317,3229] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 30890222684511 (by decide +kernel) t656 t657
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t659 : (Cell.mk ![3,17,331,1619] ![3,17,347,3229] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t660 : (Cell.mk ![3,17,307,1619] ![3,17,347,3229] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 13435196670263 (by decide +kernel) t658 t659
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t661 : (Cell.mk ![3,17,307,1619] ![3,17,347,3229] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t662 : (Cell.mk ![3,17,307,1619] ![3,17,347,3229] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t661 t660
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t663 : (Cell.mk ![3,17,307,3251] ![3,17,347,0] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t664 : (Cell.mk ![3,17,307,1619] ![3,17,347,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 48516495838345 (by decide +kernel) t662 t663
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t665 : (Cell.mk ![3,17,349,1619] ![3,17,389,0] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t666 : (Cell.mk ![3,17,307,1619] ![3,17,389,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8831801229643 (by decide +kernel) t664 t665
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t667 : (Cell.mk ![3,17,307,809] ![3,17,389,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 13263133738561 (by decide +kernel) t637 t666
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t668 : (Cell.mk ![3,17,307,809] ![3,17,389,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t669 : (Cell.mk ![3,17,307,809] ![3,17,389,0] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t668 t667
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t670 : (Cell.mk ![3,17,307,401] ![3,17,389,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 26561961001729 (by decide +kernel) t602 t669
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t671 : (Cell.mk ![3,17,197,401] ![3,17,389,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 9037955465497 (by decide +kernel) t593 t670
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t672 : (Cell.mk ![3,17,197,401] ![3,17,389,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0xe00062000020000a20604040039a007fe0000230104040017e012fa1040c080039e01b7e000030808208001c10000f80000800ab80000800008404104000e08028f804aac2080c10006dc0003c011541041018006ec0167e080c10006dc0003c000141041018006ec0153c02606020820007040003c010141041018006ec0003c026046020808002fc02b34000046040410007240cefc60c04100030412cb40000600002002ae00002007aa202080c002fe0001fc000d44041018005fc005fc016c45080820006140413c000045021420006440573f8001a8608181000d7800bf8c041010005f802def042810a001990000f004750c08502001a3005bf1808202000bf0000d081810a001a500e3f01c611408508001910000f1830104000c1021ed000011018206001b10416f0820208001df0964f0830602000c509a8d041830a0024109ecf000010c28106000e90a44d1828704003010a88f0838502001190accd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t673 : (Cell.mk ![3,17,197,401] ![3,17,389,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t672 t671
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t674 : (Cell.mk ![3,17,197,401] ![3,17,389,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t675 : (Cell.mk ![3,17,197,401] ![3,17,389,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t674 t673
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t676 : (Cell.mk ![3,17,197,199] ![3,17,389,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 8934341476731 (by decide +kernel) t352 t675
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t677 : (Cell.mk ![3,17,449,557] ![3,17,491,599] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x80003800028000080000f00005001710c28302002390000f0c185060023b006ff0820304001b70104d000010410406001bb015cde0000a000020830614004460057e00002181060c0045a0107f0000700155e0000a002e210104100038200a9a0000341060c280088c000ff8001a820c18500111800078404104000e0802de80730860418300116807d78c08082000e480f5680000f00035001710c283120020b0000f1810104001c90000dc283120020b0000f1810104001c90040d008410c185060021d014bf820304001b70000d004010c185060021d0000f0410406001bb0098d1418106002330574f000011030202001cd076cd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t678 : (Cell.mk ![3,17,449,557] ![3,17,491,599] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x38000280000801598808206000e980006f0000500173101040c001d3002bd006f1e0000a002e62020818003a60001a00de21850604004720001e1830a0c00476018ffc00014005cc40410300074c00af430a0c08008e401bfc3061418008ec02cfc03dc780002800b9860c2830011d80007803788410302000e78041e8a0c0830011980007e0000e0000a0830614004460055e00006181060c0045a0105e1040c080039e018db40000c40410300074c005f430a0c480082c016ff8001a800b9861418900105800078410302000e78037e860c2830010e80a978a0c083001198150781720e0000e0000a00006185060400472007dfc00014202082000704000340000f8001a8404104000e080006802d986141810011c8037f8c08082000e480916860c2830011d80f47f00005001730c185060023b0000f0820304001b70000d0410406001bb00b3d1418106002330000f036711030202001cd037bd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t679 : (Cell.mk ![3,17,449,557] ![3,17,491,599] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t677 t678
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t680 : (Cell.mk ![3,17,449,503] ![3,17,491,547] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x40001c0055780002800b88808206000e9802a6800008624086000fe8056780000f00005001710c4810c001fd0000f000010820604001cf0083d00001e0000a0860608003e60001e2020818003a60001a013e21040c080039e0001a3030410003d60001f430410100079c0003c20818100073c011f46060820007ac022fc033c49021818007dc087bf8001a8624086000fe800078410182000db802de8208203000dd804fe80718f000350430304001f30000f1810104001c90000d1818208001eb0000f0410406001bb0000d012712408606001f7013bf1030202001cd0276d06fb3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t681 : (Cell.mk ![3,17,449,503] ![3,17,491,599] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 22095729787401 (by decide +kernel) t680 t679
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t682 : (Cell.mk ![3,17,449,503] ![3,17,491,599] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x38001a8404104000e0800be800018608202000f38037f8c08082000e48059e8c0c104000f5807bff00005000030c10404001e70000f0820304001b70000d1818208001eb00b3f0410406001bb00f7d2408606001f70276f1030202001cd02bad000031418902002090312f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t683 : (Cell.mk ![3,17,449,503] ![3,17,491,599] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t682 t681
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t684 : (Cell.mk ![3,17,397,503] ![3,17,443,599] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x7000050c10302001af0017dc28302002390000f0c10302001af0000d0c185060023b0084f01231081810a001a50000d0c08502001a30000d1418106002330000fc185060023b0000f042810a001990040d0c08502001a30084dc083060022d0000f081810a001a50040da1850624004160007fc000d430a0c480082c0003c3040c08006bc016f42060428006940003430614180087404abe860418300116800078214085000cc80006860c2830010e800078604281000d18067e8a0c083001198182f8208883141f000350c185060023b0000f04284040018d0000d1418106002330000f1420208001850000d01271013b3140850800191014fd1418902002090000fe0000a000061850624004160001e08502140033200dfa1830a0c0043a0167e1810a040034601efa283020c004660277e000070a1010006340003780002800b9861418900105800078214202000c680006860c2830010e8059f8a0c08300119809b7f000050017310104060017f0000d0c185060023b0000f1418106002330000f14202080018500f7d0000314085080019102c9de0006a000061890218003fa0057e10302140034a00dfbc000d4005cc3120430007f400afc10a0428006640003430214080068c02cf78001a8218182000f980007802d98608181000d780006840c085000d2800068c0c104000f5800078604281000d1800069204303000fb80bffe08202000f3800078214085000cc802068c0c104000f5804278604281000d1806469204303000fb8086780a81e24086000fe800078808203000bf802068a10104000c280426f000050430304001f30000f04284040018d005bdc10404001e70000f04284040018d0000d1818208001eb0084f1420208001850000d2408606001f701abf02b7314085080019102cbd14189020020907e0f0cc41 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t685 : (Cell.mk ![3,17,397,503] ![3,17,491,599] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 17695808422321 (by decide +kernel) t684 t683
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t686 : (Cell.mk ![3,17,499,503] ![3,17,541,547] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x38001a9204303000fb800be80001f000352408606001f70000d005b30c4810c001fd006ff012210c4810c001fd0136d00001c0009c005940000c30410100079c00fb43120430007f4020bc6060820007ac031b40428410c0c10007cc047b618182000f980006801f89204303000fb8029fc000040055e000020000e0052a00003c000d4005c410c0c10007cc00afc30410100079c00037800028218182000f9800078608202000f3802de804f88c0c104000f580f0680000f000350c10404001e70000d0c10404001e70000f009f11818208001eb00b3f0430304001f3032fd000012408606001f70387f03cb3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t687 : (Cell.mk ![3,17,499,557] ![3,17,587,599] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x200006000020052e0000a000024810c0c003ee00cba00006000034000c4000040000400004000040000401edc00014000078001a800b89204303000fb8015e80931f000352408606001f70017d00003006f10c283120020b01bdf000010c185060021d02e6f0c4810c001fd032ad141810600233036ef0000180000800ab8000280000802898608202000f38032e8000086141810011c805ef860c2830011d8080f8c0c104000f580a2e80000e00042002cf0000700155000010000300001e0006a002e20830614004460001e00de7c000d41060c280088c0003f80002820c18500111800bf802d98065086041830011680b0ff00005001730c10404001e70000d006f10c083060022d0000f1818208001eb00c7de0000a083061400446002fe00007c000178001a820c18500111800bf803918608202000f380436860418300116809cf8c0c104000f580bee80e08f00035001730c283120020b002bf1818208001eb0000d00b310c185060021d00c7f141810600233061ff000010430304001f30814d000031418902002090c32d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t688 : (Cell.mk ![3,17,499,503] ![3,17,587,599] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 22095729787401 (by decide +kernel) t686 t687
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t689 : (Cell.mk ![3,17,499,503] ![3,17,587,599] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t690 : (Cell.mk ![3,17,499,503] ![3,17,587,599] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t689 t688
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t691 : (Cell.mk ![3,17,397,503] ![3,17,587,599] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8934077235679 (by decide +kernel) t685 t690
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t692 : (Cell.mk ![3,17,397,401] ![3,17,491,499] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x101040c001d30000d101040c001d30000f0820604001cf0000d00c911030202001cd0000d01213e0000a1010410003820001a00b6630202080039200dfa2020818003a60001e1040c080039e0001e082080c003760001a3020208003920001e20604040039a0387bc000141041018006ec005fc202082000704016fc1041018006ec027f42080c10006dc00034604041000724049fc40c08080073405af406bcc0f287040c08006bc0003440c0808007340103f8001a8818101000e680007840c085000d2802de8410302000e78091ff00005101040c001d30017f042810a001990000d0820604001cf0000f0c08502001a300e3d1810104001c90000f02d231408508001910000d032a11018206001b1033ed1018206001b10000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t693 : (Cell.mk ![3,17,397,401] ![3,17,587,599] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 8934077235679 (by decide +kernel) t692 t691
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t694 : (Cell.mk ![3,17,421,601] ![3,17,443,643] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x700035001730c10302001af002bd143010400265006ff081810a001a50000d18082060025f0000f0c08502001a30000d017f180000800008014b8000282081830012c8028f80000f0003500171081830200257002bf000010c10302001af012cd8000b800aad000310c083060024b0000fc083060024b0000f004010c10302001af0000d0c1810600251011cf00001c18106002510000f00401081810a001a50054d18082060025f037cf8000b800aad00031000011430104002650054f00001a180820013280007802088214085000cc802aed0818302002570003f0c18106002510000f008b1042810a001990000d18082060025f00e3f0c08502001a3026cd0000106843 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t695 : (Cell.mk ![3,17,421,647] ![3,17,443,691] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0xe0006a002e3000010000700005000010051300001e0000a002e60056220304180052a007ff4000cc005c4406083000a540003c3040c08006bc01bf4304180800a4c0003f000070000508301060028d002af000038301060028d0000f004030c10302001af0054d0c1060200293011af015e1e0000a002e620304180052a0001e1820c04005260001e0166210302140034a018fa301060c0050e0001e1810a04003460001b86080850013b80017860c1010014080237840c085000d2804568c041830014380677f0003508301060028d0000fa106020c0051a0007e008e61820c0400526016de08502140033201f5bc000d40000c3040428009dc0003c306080800a0401bfc10a042800664000346020c1800a1c03dfc30214080068c09e740f3c68001886080850013b80007f000350c1010a002770017f005b10c182020028100caf00001042810a001990122d1808306002870166f0c08502001a301aad0000102023 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t696 : (Cell.mk ![3,17,421,601] ![3,17,443,691] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 8831807521387 (by decide +kernel) t694 t695
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t697 : (Cell.mk ![3,17,397,601] ![3,17,419,691] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x60000e002ca0000620304180052a007dfc000d420c041800a340003c016cc304180800a4c01bfc10a101000634000346020c1800a1c0003c508082000614000340804780018800ba80000880c1060014a801ff86083010014980007800008214202000c6806dec0005c1060c1000a0c0003e0c1820014180007801f8c000040000400a5c1060c1000a0c00f7c00004025540000686080850013b8000780238860c10100140802df800008214202000c6800068c041830014381307c06083000a540003c4041018005fc00034304180800a4c0003c032446020c1800a1c0003c508082000614048778000286080850013b800078808203000bf802de860c10100140804ff8c04183001438071f8a10104000c28093e80b5883539d0c0410009940003c0104410a1010006340003460208180097c0003c5080820006140003780002860418300125800bf860c08300128802df8214202000c6800068c041030012f8071ff0428602002690000f0000510104060017f0000d1430104002650000f18082060025f0000f1420208001850127d0292103c73080850c0026b03dbf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t698 : (Cell.mk ![3,17,397,601] ![3,17,443,691] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 22025942860177 (by decide +kernel) t697 t696
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t699 : (Cell.mk ![3,17,397,701] ![3,17,419,797] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x700031001750000110104060017f003fd800008000080000801eb800008032a88142030015280007f000351028406002a50017f005b110104060017f0000d1420508002ab0170f00001102840a002b3024bf142020800185028fd000011010306002d702e7f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t700 : (Cell.mk ![3,17,397,701] ![3,17,419,797] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x60004e002c3c000040000400ad40000e0002a002a62870410005f20053f80003800b2800018a1c1040017c801f780410800008214202000c680ca6c0004c0055f8001880000802a2840c2020017180007f0003100001000050818404002e3003ff0083300001c00084308081800b74005bc4040c2000b9c06c7c0000700027000050820206002ef002af00003a1030808005c60001e008e6184040c005ba0001e2020610005ce013fe02ca208508080031a02f3a3820808005ea078df40000c50e082000be40003c4041018005fc00034027c4704101000bd40003c50808200061403df68000186101030016e800bf8808203000bf802de880818400173804ff8e082020017a8071f8a10104000c28093e80b58e0004e002ca1840a100057a0001fc000d4308142000af4005fc016cc306102800b140377c0484410a1010006340003440a102800acc0003c508082000614000371028406002a50000f1420508002ab0046f04284040018d008ad102840a002b300cefc0009c000142060c2000b3c00abc0000f8001a840c1840016780007802d98808203000bf8037ef000050c20508002bd0000f005b310104060017f0000d0c1840a002c500b3f102840a002b30000f1420208001850270d03c611010306002d705dbf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t701 : (Cell.mk ![3,17,397,701] ![3,17,419,797] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t699 t700
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t702 : (Cell.mk ![3,17,421,701] ![3,17,443,797] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x180013800b08000280000840c20200171802978000180000f000310000500001003f3000010c20206002dd0067f1010308002e70169f00001042810a0019901c1d1c10404002f50205f0c08502001a30249d00001e0006a002e300001000070000500001005131028406002a50090f000010c10302001af00e8d1420508002ab012cf0000180000800a980000801eb8028ae0004e0000a00542000060000388142030015280007802308a1028400155802d780000840c085000d280bee88142050015981a2fc0005c0001400004308142000af400f7c0000c00004306102800b1402a7c00007800028000380002f000350818308002cf0017f009a300ae10c1840a002c50000fc0009c00594308142000af400abc0000c306102800b14020bc0318410a042800664078360000e002abc00014005c40150f8000280001801588a102840015580007d000031028406002a50017f1420508002ab005bf009f1042810a001990000d102840a002b301e2f0c08502001a3054bd000011010306002d7092cf00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t703 : (Cell.mk ![3,17,397,701] ![3,17,443,797] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 22025942860177 (by decide +kernel) t701 t702
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t704 : (Cell.mk ![3,17,397,601] ![3,17,443,797] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 22128481010337 (by decide +kernel) t698 t703
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t705 : (Cell.mk ![3,17,397,601] ![3,17,443,797] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0xc0001c000140000c2060c080095c00fbc4041018005fc020b78001a800018604183001258015fd000330c083060024b0000f10104060017f005bd0c1810600251010ef18082060025f0218f142020800185025cd00003080850c0026b02b4f14085080019102f8d1420304002a1033cf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t706 : (Cell.mk ![3,17,397,601] ![3,17,443,797] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t705 t704
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t707 : (Cell.mk ![3,17,449,601] ![3,17,467,643] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x14000cc0000c00ac400fdc000170002100167002a5042860200269003efa0850c04004d20007e008e20000600003c000d410a1808009a40003c016c42020820007040003402ccf8001a821430100134800078404104000e080006d0428602002690000f0808208001c10047d008b3013e11810104001c90219de0006a002e6005623020208003920001a2860208004ca0107fc00014202082000704000340000c60404100072401bf450c04100099402cfc03dc70000700005c0001c0059410a1808009a400abc0000c50c0410009940003c2080c10006dc0003404d041041018006ec0523780002f000350410306002590017f007230818302002570000f1810104001c90000d0c18106002510000f015210410406001bb0000d18082060025f01aafc0009c000141040c180096400abc0000f80002800b9840c1810012b8015f8410182000db8078ef00035000030c083060024b002bf0820304001b70000d0c181060025100b3f0410406001bb022cd18082060025f0270f02b41 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t708 : (Cell.mk ![3,17,479,601] ![3,17,491,643] ![7,3,1,1] ![false,false,false,false]).safe := unpacked 0x10001700155e0000a002e200006181060c0049600d1f0001700155c0009c0001400a840000c3020c180092c0003c40410300074c02ff70c083060024b0002f101040c001d30046d008a10c1810600251024df00001e0006a082060c004b20001e00b6300017000050410306002590029f00001008130818302002570000fc2060c080095c000bc011843060418009440003f0c083060024b0002f0c18106002510046f008a10820604001cf0284d18082060025f056df00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t709 : (Cell.mk ![3,17,449,601] ![3,17,491,643] ![7,3,1,1] ![false,false,false,false]).safe := primePair 2 17798883443149 (by decide +kernel) t707 t708
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t710 : (Cell.mk ![3,17,449,601] ![3,17,491,643] ![7,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t711 : (Cell.mk ![3,17,449,601] ![3,17,491,643] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 1 t710 t709
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t712 : (Cell.mk ![3,17,449,647] ![3,17,491,691] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x1c000d4005c420c041800a340003f8001a800b8800008000080000800038000280000c0005c00556800188418083001468020780939d08301060028d0003f00003005b10c10602002930219f0820304001b7025dd000010410406001bb02b5d8000b800aae0004e0000a0054210104100038200cfa0000780013800b2801508404104000e080006c0001c00014000078001a800b88404104000e08015e8056186080850013b80a17f000350808208001c10017d000030c1010a00277006ff00b311810104001c9030cd0c18202002810350f000018000b820c1820014180007802cae0004e083060800506002de00b4a00dc3000070418304002830015f00005000010081300001c3040428009dc0003c01184306080800a04016bc2080c10006dc00037820c182001418001f8000280001d000330c1010a002770000f0c1820200281005bf0820304001b7010ed015210410406001bb03e0d18083060028707ccf000011030202001cd0b1dd00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t713 : (Cell.mk ![3,17,449,601] ![3,17,491,691] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 8831807521387 (by decide +kernel) t711 t712
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t714 : (Cell.mk ![3,17,449,701] ![3,17,491,797] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t715 : (Cell.mk ![3,17,449,601] ![3,17,491,797] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 22128481010337 (by decide +kernel) t713 t714
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t716 : (Cell.mk ![3,17,449,601] ![3,17,491,797] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t717 : (Cell.mk ![3,17,449,601] ![3,17,491,797] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t716 t715
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t718 : (Cell.mk ![3,17,397,601] ![3,17,491,797] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 17695808422321 (by decide +kernel) t706 t717
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t719 : (Cell.mk ![3,17,499,601] ![3,17,587,797] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t720 : (Cell.mk ![3,17,397,601] ![3,17,587,797] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8934077235679 (by decide +kernel) t718 t719
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t721 : (Cell.mk ![3,17,397,401] ![3,17,587,797] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 4501941518913 (by decide +kernel) t693 t720
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t722 : (Cell.mk ![3,17,593,599] ![3,17,787,797] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t723 : (Cell.mk ![3,17,397,401] ![3,17,787,797] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 13298567217723 (by decide +kernel) t721 t722
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t724 : (Cell.mk ![3,17,397,401] ![3,17,787,797] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t725 : (Cell.mk ![3,17,397,401] ![3,17,787,797] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t724 t723
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t726 : (Cell.mk ![3,17,397,809] ![3,17,787,0] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x60004e0820214006560001e00b4380000800008000080001802938000082080850019580007800008069280001800008a041010019a80be7f00031800008000380000800008028a803e1e0004e0000a00006007c3c104042800cac000fc011d4016cc01bc4502080800cd4020fc4041018005fc06a76140860018e80007801f8f00001042810c0031d0017f00001006f500d638502180063a0001e0000a0000600ce30c143800c140003c00fd4014cc019c4502182800c4c01efc4041018005fc00034202140800ca409a3f140860a003130002f10104060017f0046d080850200329008af00ce11c2810400337073bf142020800185077fd000010000328101040036d07ebf140850800191082fd1818406003d10873f000011018206001b108cbd18203060049d090ff0820208001df0953d0c10106006410997f0c185060023b09dbd00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t727 : (Cell.mk ![3,17,397,401] ![3,17,787,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 26561961001729 (by decide +kernel) t725 t726
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t728 : (Cell.mk ![3,17,797,809] ![3,17,0,0] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t729 : (Cell.mk ![3,17,397,401] ![3,17,0,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 26561961001729 (by decide +kernel) t727 t728
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t730 : (Cell.mk ![3,17,397,401] ![3,17,0,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t731 : (Cell.mk ![3,17,397,401] ![3,17,0,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t730 t729
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t732 : (Cell.mk ![3,17,397,401] ![3,17,0,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t733 : (Cell.mk ![3,17,397,401] ![3,17,0,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t732 t731
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t734 : (Cell.mk ![3,17,197,199] ![3,17,0,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 8934341476731 (by decide +kernel) t676 t733
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t735 : (Cell.mk ![3,17,97,101] ![3,17,0,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 4467044909237 (by decide +kernel) t341 t734
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t736 : (Cell.mk ![3,17,97,101] ![3,17,0,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x18000380002840c1810004a8015784041040002c803768000186081830004b80637d00003a10306040012a0001e008e6182060c0012e00b7e082080c000a6016db800138000284041040002c80006f000050808208000590017d005b3a1010410000b20001a008e61810a040011200b7e082080c000a60001a1830214001160381e0820208000c20811a183040c0013a0899e1070404000d60921a000078000380002800018a041820003f801f7f000050808202000650017d00003e0006a1010404000ca0001a00b662810608000fe00dfe3820208000ce0245bc000d40000c70404100019c000343041c10001b40003c1060838001c402cfc1040410001840003420e0808001ac0c8f470404100019c0003f8001a84041040002c800bff000350808208000590000f041040600053005bd04101040006100faf041010400061013ed1c10104000670182f01c630428106000830585f0428106000830ab1d1808202000bf0af5f041010a000b50b39d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t737 : (Cell.mk ![3,17,97,101] ![3,17,0,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t736 t735
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t738 : (Cell.mk ![3,17,47,53] ![3,17,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t270 t737
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t739 : (Cell.mk ![3,17,47,53] ![3,17,0,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t740 : (Cell.mk ![3,17,47,53] ![3,17,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t739 t738
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t741 : (Cell.mk ![3,17,23,29] ![3,17,43,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x1c0000c000143020818000f400afc0000c1040c0800074020f70000704183040002b0000fc0001c1060c10000ac005bc0169420208180007c032343020c18000bc0433c0000e840c0830001a80007860418300017800078000182081810000e804fe82081810001d8123f86081810002381a978e080820003381cb7e1830214001160005e182060c0012e008de0000a181060800026013db780019841c1010003580007860838200036802df804fa8a041820003f8059f860418200009807d6860428100044809f7800018a0418300053813c7861408300074815e7c850c0c0099e0001e0890a18009aa0085e303020c0098e0001e0000bc1160c18011740003c5022c180118c011fcb060c20011540003c033d44060c10011140003c5081408011fc049fc6040410014440927c2080c10018340a37c5020808020840b47c000168a0c085001fe8001f81b81de183080c002c20007e1840608002ba0001e1820214002a20001e3820208002660001e0226a182060c002de024fe02dc63030410003d60305e185020c001d20001e0830404000220b1dbc000cc202082000164005fc104041000184016fc027d43020c100004c0003410410180014c0003e8000384041040002c800bf820808200030802df800028604182000098059ed1018206000490000f0c08304000130047d041040600053008bf01c63e1030208000860001e0000a181040c0007a0001e1810608000260001a01c660820604000760001e18206040008e0277e0830404000220001a3820208000ce09b1e103020c0002e1bddb82081810000e80006f0000508082060001f0000d08082060001f0000f009f304103020001d0000d0c101040002500f7f0818106000170000d0c182020002901c5f14151 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t742 : (Cell.mk ![3,17,23,29] ![3,17,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t741 t740
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t743 : (Cell.mk ![3,17,19,23] ![3,17,19,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t744 : (Cell.mk ![3,17,19,23] ![3,17,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t743 t742
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t745 : (Cell.mk ![3,19,47,107] ![3,19,67,211] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x38214083000568001f80001840428100059802df800028c041010005f8059f860418300017807bee0000e00006183040c0013a0055e0000bc1060c100028c0003c0000c3060818002740003c027d43020c18000bc02cf70818302000950002f004650c083060002f0000d0c1030600097009ef1408306000a7025bf08181060003503dad00003c0009c1060838001c4005bc0000c000145020c10001fc020bc2060418000d4000340000f80019800ba841c10100035800078e080820003380007840c0830001a80006f000350808202000650000f0c083060002f0000d1c1010400067009ff08181060003500e3d012730c107040006d0232f0c1810a0008b0394f818302000950000f000050c10306000970054f1408306000a70098f0c18202000290000d01203c08502000890000f0040514083040007f0000f0c18202000290000d00dc30c107040006d0000f0c1810a0008b0134f04183040002b02acd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t746 : (Cell.mk ![3,19,47,223] ![3,19,67,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x42418100212800078000180002f0003300175241810a0041b002bf08082120042d00d7f0c08502004190000f000038205080038f0000f000050c1040a003970054f10284040038b0000f1c18304003a900dcf012030830308003d70134f0c203060044902ebf00005441810c0051b0343f1828602006fb0387fc308142000af4000bc306102800b14011bc4040c1800b5c022bc0000f102840a002b30002f1c10404002f50128f016c5e0830608005060007e1830404005020001e1820214004ee0001e2860208004ca0001e02266183020c004a20001e02d6a2831204004120001e301060c0050e0387e5020208006da070fe1830404000520f2da000074082060010f0000f00413000051c28104001150069fc08306001010000f0000300545c3061408003bc0003c011943060c28003c4016bc5020c10003940003c20604180041c052bc30e0808004dc08efc3060808000a40003680003820c1830007d80007860418300080802df860c185000788000780002f0418202000e30000f0c10104000df0000f080820c000d30000f00cf51408304000e500e3f081810600107021ef0c38202001370262f0c182020002902a6d02ea30c10302001af05c1f04183040002b0df3d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t747 : (Cell.mk ![3,19,47,107] ![3,19,67,0] ![3,1,1,1] ![true,false,false,false]).safe := primePair 3 26594710126785 (by decide +kernel) t745 t746
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t748 : (Cell.mk ![3,19,71,107] ![3,19,89,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x700033001750c082060003d0000d0808202000650000f08181040004300b3d1c101040006700f7f000030c1030200047014fd0c107040006d0193f0c1810a0008b01d7f1830104000c1021bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t749 : (Cell.mk ![3,19,47,107] ![3,19,89,0] ![3,1,1,1] ![true,false,false,false]).safe := primePair 2 4467573391419 (by decide +kernel) t747 t748
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t750 : (Cell.mk ![3,19,71,1823] ![3,19,73,3643] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x60000bc3041028027640003c10608200278c011fc022d420814480271c0003cb060418027bc038fc604104002884049fc91a08180268c0003c06bcc40404400232c0003ec08604008f50000f00003c6040c18023a4000bc3160430023e40273c2060410025240383c91a08180268c0493c0000f1010110008cb0002f01c25140850600a9903ddf0c082060003d0000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t751 : (Cell.mk ![3,19,71,3659] ![3,19,73,0] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0xc000140059c0000e800038218188007ec80007802d98604303007f48037f8c0c086007f78078f80002e0000e00006403022c01f760055e00dca303100c01fa60105f160c0803ecc0003c00fccb06041803eb40003c025d43020c1803e9c0003c3022c1803ed403bfc0000ec5020c00f5b0000f00005a5020c0401eb20007e301060801e9e0001e01c2630b140801ece01ebe2020e1401e1a0001e406060401ff609a7e4030c04023860a2fe482020c02abe0ab7e000060000a3010a1c038e60b8ff028a042a2ad0000f0041538205142a2b10055f14502082a2a50000f1c7040a2a2c500ddf64183042a3430121f2c1840a2a2770000f0000538202262a42b01bdf04182062a7ed0201f8860c0c53c420001e304040c53e220087e010eaa860c2453a460001e70a040c5331e0001e40a0404541720247ea09080c5249e0001e6820c284eb620001e0000b4b1228108f1ac000fc6062438abbcc123fc5022030e500c134ff04040c1c6f70000f04608081c7030042f18287041c6db0000f1c785021c73900caf20183021c835010ef182050c1c6690000f3c20b241c2a30000f3c605121bb830000f24185061ad490000f026250838318190a30000f2030706157670000f14205021c9f702fef24281160e4d30000f1018512072550000f1c18202039230000f09253e0c2840216580007961c185021698020f8614203021628000780001d120c18109540003c2020c28109cc0107c9060c081094c0003c0324cc060c2010a240377c8082c3810b8c07fbc3060818108640003c404041010f9c0a1bc0000e810614076220001e305020c076360083e1850e0c075fa0001e3060a04076420193e289060c076a6021be4810a0c077a202a3e185080c075ca0001e2840a1c0794e03b3e043a61821804080860463e401040c08efa0aa7e388120c0ab620b2fe2030a240e4aa0bb7e3830404072460001e000060ceebc3030a012fd0000f1478704012cd0000f141870c0130d0085f1808304012b50000f200850201391010df2018602011c30000f24101060155f0195f01d9301ed5180850e01c730201f0c082060003d1209d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t752 : (Cell.mk ![3,19,71,1823] ![3,19,73,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 35288265002535 (by decide +kernel) t750 t751
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t753 : (Cell.mk ![3,19,71,907] ![3,19,73,1811] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x140860a006a30000f0430502006a10000f102810c006ad0085f2418306006cd00c9f1408218006850000f015131c104040061f0000f01a950c082060003d0000d441810c0051b0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t754 : (Cell.mk ![3,19,71,907] ![3,19,73,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 26561690470139 (by decide +kernel) t753 t752
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t755 : (Cell.mk ![3,19,79,907] ![3,19,79,0] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t756 : (Cell.mk ![3,19,71,907] ![3,19,79,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 2 8899444867139 (by decide +kernel) t754 t755
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t757 : (Cell.mk ![3,19,71,449] ![3,19,79,887] ![4,2,1,1] ![true,false,false,false]).safe := unpacked 0xc0001680003881420300152800bf8a1028400155802df8a10182001508000780719e20304180052a0001e1820c04005260001e2840608005420115e0000601c4a20508140056603dbe3820808005ea048ff8082060025f0000f1430104002650041f00853009950c18106002510000f1418902002090000f1808306002870135f0818104000430000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t758 : (Cell.mk ![3,19,71,449] ![3,19,79,0] ![4,2,1,1] ![true,false,false,false]).safe := primePair 3 44049457218413 (by decide +kernel) t757 t756
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t759 : (Cell.mk ![3,19,71,449] ![3,19,79,0] ![4,1,1,1] ![true,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t760 : (Cell.mk ![3,19,71,449] ![3,19,79,0] ![4,1,1,1] ![true,false,false,false]).safe := powerPair 1 t759 t758
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t761 : (Cell.mk ![3,19,83,449] ![3,19,89,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0xa000064810c0c003ee002ff80013800018410302000e7800078818101000e68000780592f0820604001cf0000f1030202001cd0000f00005009f3820304001b70000f00405005431810104001c90068f101040c001d30225f14189020020902c4f1018206000490308d180830600287034cf28101040036d0390f00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t762 : (Cell.mk ![3,19,71,449] ![3,19,89,0] ![4,1,1,1] ![true,false,false,false]).safe := primePair 2 13263666413639 (by decide +kernel) t760 t761
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t763 : (Cell.mk ![3,19,71,907] ![3,19,73,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x80861000e3b0000f184030600e2f0000f000051c1010c00e4b0098f142020600e6b00dcf140831600e9b0120f101070a00f0d0164f203030200ffb01a8f2018602011c301ecf24101060155f0230f00005180850e01c730288fe022c200b3fc0003ca040c200b4ec010bc11610400b3bc0003ca1818100b584032bc30e18300b21c0003c30a28100b95c054bc60a10280c7b4065bc40620200ab140003c70608080e48c087bc098946021438071cc0003c3020818000f40aeb7061018038840003c3080c10038740003c021143040c38038240003c50214300379c0003c3040428036f40003ca062008034f40003c6040c30031840003c000164205020085d0000f1c2810a007e10000f1010110008cb0086f00ca5140850600a9900def0c082060003d0000d201830800e270366f1828602006fb0000f09b81 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t764 : (Cell.mk ![3,19,79,907] ![3,19,79,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x700035081860c02c170000f0c3060802c0f0000f183040602c090000f182030c02bfd0000f181030802beb0000f101030c02c23016bf000058502140564e0001e3010a0405662007fe2810a28056260001e50c0a0c055d60001e1820c040567a0217e029ea40a04040574602c7e1870c180590e06d5e185140805cae075de3050814063da07e5e20310100558a0001e38304040724608f5e097c3105860e028670000f000012c30706028610000f00001808508028490000f0c1010a028510040f14205020283d0000f00c811c182020285b00dcf000013820b0c0287501e5f90c082009ee40003ca0c243009f14010bc021842080c1009ebc0003c61004100a06c037bc0000480c04300a3dc0d7fc0000703081804c7e0001e206040c04c6a0001e186022404c2a0001e301161004bb20001e1820c0c04ca6021be02a22307240804a960001e0000218b023804e32037bf40830a022750000f2810908022310000f3c18a040229f0085f1010406021d70000f010d1140851201fff0000f1c10312023950165f00001101880802ac50775f1c182020392307b9f0000108115a0a0428069f40003cc041c28068d40003c81218200671c0003c306202006ac4032bcc081418063940003c0548490404180557c0003f020c1803e9c0003c3022c1803ed40103c616281003d9c0003c4041c2803c340003c80c0c0803fec0433c80618080470c0543c90404180557c0653c076040e5946021438071cc0eabc000078608205004ec8001f80002820c104004f1802dfd1448d04009a90000f0820512009c70047f2c18106009ef012af181041000a21016ef2468206009a30000f00005a2020220011960007e2810a0c0153204a3e052a2403061001c4e0553f430104006f70000f1808206006f10000f2418306006cd0000f1408218006850000f010d51c104040061f0000f01651441810c0051b0000f1828602006fb01bdf00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t765 : (Cell.mk ![3,19,71,907] ![3,19,79,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 2 8899444867139 (by decide +kernel) t763 t764
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t766 : (Cell.mk ![3,19,71,449] ![3,19,79,887] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x1010308002e70000f1010306002d70000f00005c10602002930000f1420304002a10040f00845102840a002b30098f1c10404002f50175f1808306002870000f01fd10818104000430000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t767 : (Cell.mk ![3,19,71,449] ![3,19,79,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 44049457218413 (by decide +kernel) t766 t765
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t768 : (Cell.mk ![3,19,71,449] ![3,19,79,0] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t769 : (Cell.mk ![3,19,71,449] ![3,19,79,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t767 t768
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t770 : (Cell.mk ![3,19,83,449] ![3,19,89,887] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x2800038000080000840c18400167801ff80000e102840015e8000780200860c20500162802a78000088081830016b80a1f8000280000d08142000aac0003c010445080c1000a840003f80018841808300146800bf800008608301001498037f800008a10182001508063f8085a8000088142050015980e678e082020017a81dff80000f04041000d540003c502080800cd40003c02154704101000bd40003c0374440608180012403c77860c101001408001f86080850013b80007804588a1808200132800078071af0818302002570003f18082060025f0047f143010400265008bf00cf500e310c18106002510000f00001b818208001eb0000f004152408606001f70055f101040c001d30000f00e0114189020020900f4f1018206000490000d18083060028703c2fa0006e0860608003e6002fe3030410003d60001e0000a4810c0c003ee0167f030202001cd0000f004151810104001c90000f101040c001d30099f14189020020901d4f1018206000490218d180830600287025cf02a01 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t771 : (Cell.mk ![3,19,83,907] ![3,19,89,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x500031103050c006fd0000f00001202060a00709006ff1c4040c0071300b3f0000104101040074b010bf0000104483060076d0163f1c2810a007e101a7f00005000011010110008cb0213f140850600a990257f00001201830800e2702aff10182060004902f3da189060c00da60001e103120c00db2008fe301040c00de20117e019e2483060c00d9a0001e000038041030033c8000794141810032980007804308a0410c00342804d78000280000f000310410406005990017f000010c082080059f006ff000011818104005a700c7f0000180c101002c980007802088608082002c780007800008410182002ca8056f80000c70a2420015740007c50c0c08016ac09a7c0ab578001a8404107002c0800078208385002bb800078608082002c7804ff8410182002ca8071f8e14484002ae800078a18181002d580b5f8000280e188e082020030f824c780000e0c28400245800078c101830024e802078a102810023f80007860c1060025880647808628090086101830022480007f000350c20306003cb0000f1818406003d1005bf1018304003c70000f1c18304003a90000f000050830308003d7013bf0c2030600449017ff01c31441810c0051b034ff1018206000490ac4d1828602006fb0b08f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t772 : (Cell.mk ![3,19,83,449] ![3,19,89,0] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 44049457218413 (by decide +kernel) t770 t771
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t773 : (Cell.mk ![3,19,83,449] ![3,19,89,0] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x2d86080805fea0001e18b0c1005ff20085e010c6304041005fda0001e2810c2005f660001e603040405e960001e6820e0c0604602cde0000782030c02bfd0000f181030802beb0000f101030c02c230085f205020202ba30000f0c3860c02c87010df015130c28a0402e570165f182840a031ed0367f101880802ac50000f03ef51c18202039230403fa4840a0404d920007f81840c0263f0000f1030206026350000f0c30112026150000f00c951808b08025d90000f0c10606026530121f18392040254b0000f0c5811c0271901f0f1c10312023950000f101880802ac50278f000051c182020392302d0f03143b830312011150000f240860c0112d0041f181890a0110b0000f0c182060115900c9f140851e010c90000f203030200ffb0000f2018602011c30195f01d9524101060155f01edf02343180850e01c730248f201830800e270000f1018206000490000d1828602006fb0000f0aca128101040036d0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t774 : (Cell.mk ![3,19,83,449] ![3,19,89,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t772 t773
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t775 : (Cell.mk ![3,19,71,449] ![3,19,89,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 2 13263666413639 (by decide +kernel) t769 t774
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t776 : (Cell.mk ![3,19,71,449] ![3,19,89,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t762 t775
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t777 : (Cell.mk ![3,19,71,223] ![3,19,89,443] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0xa0000e1840608002ba002fe0000a183080c002c200dff010a0c002960001e1820214002a20081e0108a085061c0027a0001e2030404002b601b9e203040c002ea03a7e203040c000920001a04b6218704040026e0001e0566618206040008e0001b840608002ba0001e0000a00006183080c002c200d1f800138404283000a5800078608085000a8802d7804f2c04283000a5800078608085000a88020780002804c1d00033042830e0013d0017f10182020015b01b9f10182060017502a9f1018206000490000d0c38202001370000f00003a0006e1030610002ce002fe182060c002de00b7e183080c002c20001e0000a181040c0007a01efbc20214180052c0003c304042800544011fc10a0c38004f40003c033d43020818000f4038f440608080056c049fc4060818005d40a9bc20604100010c0bab780002c1070a0011b0000f003f51c10104001330053f0c082060003d0000d1c28104001150000f0818104000430136dc10104000df0000f00405080820c000d30000f1408304000e50098f0818104000430000d0818106001070120f0c382020013702def065030c10302000470664d0a311 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t778 : (Cell.mk ![3,19,71,223] ![3,19,89,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 13263666413999 (by decide +kernel) t777 t776
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t779 : (Cell.mk ![3,19,71,107] ![3,19,89,211] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x28c041010005f80007880c103000248023ed0c182060009d0000f0c10306000970000f1018206000490000d1408306000a700cff019e30c10302000470000d01f610c1810a0008b0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t780 : (Cell.mk ![3,19,71,107] ![3,19,89,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 26594710126785 (by decide +kernel) t779 t778
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t781 : (Cell.mk ![3,19,47,107] ![3,19,67,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x1408e0200b990000f102811c00b9b0041f00005a701060c0171a0007e38208140177201c1e1060618017d20249e183041c016f60001e3020618018c20359e0000b4502141802a64000fc8060c200389c092ff020610073ba0001e206040c073ca0083e2080e08073760001e203060c0732a0001e2811010073f6021be185080c075ca02a3e2840a1c0794e032be18218040808603b3e401040c08efa043be388120c0ab6204c3e2030a240e4aa054be3830404072460001e3010a1c038e60001e06e2a403061001c4e0001e181060c0005e0793bc3141418019540003c20628280196c011fcc020818019e4022fca0a0c080194c0003c502086001a14044fc70410100187c0003c066d510604300146c0003c3020c18000bc0003460a180801bec08dfc2060418000d4245f780002861418900105800bf860c2830010e802df8a0c08300119804ff80002860c08300128807bfd101040c001d30000f1418902002090047f18083060028701c6f0818106000350000d28101040036d024ef0bed30c0110c10302001af0000f04183040002b0000d1830104000c10000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t782 : (Cell.mk ![3,19,47,107] ![3,19,89,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 4467573391419 (by decide +kernel) t781 t780
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t783 : (Cell.mk ![3,19,47,107] ![3,19,89,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t749 t782
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t784 : (Cell.mk ![3,19,47,53] ![3,19,89,103] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x38001af000050017308203040004f0042f1018206000490086d1018206000490000f00003e00067c0000c005d780019800ba8208203000298015f84101820002780007840c0820002180006880c1030002480007e041030001e80006840c0820002180206880c103000248042780641860818100023812cec0c082000218000686041030001e8000780421860818100023804c7f0003508203040004f0017f0818106000350000d009f31018206000490000f04183040002b0000d0c082060003d0000f04103020003b017fd065e1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t785 : (Cell.mk ![3,19,47,53] ![3,19,89,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 8830998020185 (by decide +kernel) t784 t783
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t786 : (Cell.mk ![3,19,97,101] ![3,19,139,149] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x1c000d45020c10001fc005f41060838001c4000345020c10001fc0003c038c403dcc20e0808001ac0003470404100019c0003f8001a8a041820003f800be80001820c10700038800068a041820003f8000780001f0000508382020006b0017fe0006a1010404000ca0001a1070404000d60001e3820208000ce013fa1820e08000da027de083041c000e20305f4083040007f0000f0410406000530000d041820e000710000f04101040006100c9d02d3308382020006b02e7d1c10104000670000f047a1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t787 : (Cell.mk ![3,19,97,151] ![3,19,139,199] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x2820c182000518001f8a041820003f8000680458800008a04183000538059ff00001e0006208202140016a002fe00e4a00003c10a0418002b40003c011d4016c42021408002cc01bfc3041c10001b40003782140830005680007f0428106000ad0003f004750808502000b300a2f0c107040006d00e6d012a11408306000a70000f041820e000710313d00001a2810608000fe0007a182060c0012e0001e01162083041c000e20001a1830214001160001f42060c0800254000fc3041c10001b4011f43040c180025c022fc1060838001c4033f68608382000368000686042810004480007820c107000388045e860c085000458067f81130860c1030004e81b0f84039c28106000ad0000f003f50808502000b30053f1c10104000670000d1408306000a70000f011f10410104000610000d0c182060009d0000f01bb308382020006b01cfde0006a0000610306040012a0057e1820e08000da00dfa182060c0012e0167e083041c000e201efbc000d40000c3041c10001b4000343021408002240003c1060838001c402cf430604280022c03dfc30608180027409dbc0000f821408300056800078023af0428106000ad0003f00005005b30808502000b300caf1c10104000670000d1408306000a70000f0410104000610000d0c182060009d0000fc08502000890000f0410406000530040d0c1810a0008b0084f04101040006100c8d0c182060009d010cf0150308382020006b0382d06941 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t788 : (Cell.mk ![3,19,97,101] ![3,19,139,199] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 4570119929987 (by decide +kernel) t786 t787
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t789 : (Cell.mk ![3,19,149,151] ![3,19,193,199] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x1c000d41040428002d4005fc2021408002cc016f40000f80002800b98404281000598015f8091082140830005680006f000350418304000a30017f005b30418304000a3006fd1408306000a700b3f0428106000ad00f7d013b1c0009c000141040428002d400abc0000c3040c180025c020b78001a821408300056800bf80001f000350428106000ad0017f005b30c1030600097006fd0808502000b30122f1408306000a70000f0818302000950000d02b410c182060009d02c8d0c182060009d0000fe0000a00003c000d4005c430214080022400af42060c08002540003f8000286042810004480006840c1810004a802df804f8860c0850004580c8e86081830004b80eaf80000840c1810004a8116ed0c08502000890003d0c08502000890000f008b10c1810a0008b009ff000010c182060009d0368f03ac300001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t790 : (Cell.mk ![3,19,97,101] ![3,19,193,199] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 4570119929987 (by decide +kernel) t788 t789
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t791 : (Cell.mk ![3,19,97,211] ![3,19,113,313] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x70003100001083850200119002bf00005000010808202000650097d8000380000800008000280000d000310808202000650017d1c281040011500c0f000011c101040006701f3da1830614001e20007e00002181060c0020200b7e00003040c08004340003c00fc420604180041c0003c025d60604180041c0003c0001401504202080800194000343020c18004040003e0c1830007d8000780002860c1850007880007840410100032804be860418300080806df808f88e0808200033816768a041030008781e2f80000c1c2810008c800078020284041040002c802a6d0808208000590000d1c28104001150047f012310410406000530000d14082060010f0000fa1830614001e20001e181060c00202008fe082080c000a60117a281040c0021e019fe022620820208000c205cdbc0001430a0418003a40003c016c45020c10003940003c0000686140830007480007840410100032800068a041820007280007806788e08082000338071e86080820006f80007c0410100032800068c1808200060802078e08082000338042686080820006f8064780860c18202000e30000f003f50808208000590053d1408304000e50097f0410406000530000d80820c000d30000f004050808208000590000d041060c000c70000f1830104000c10000f0410406000530000d0c10104000df0164f02c7104101040006102dbd0c18502000ef0671f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t792 : (Cell.mk ![3,19,97,317] ![3,19,113,421] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x800038214202000c6800af80000800008040a8a10104000c280007d1420208001850003f0047180c103000ba800078020a802a88608183000b7800078410182000bd8056f80000820820300029811cef042830e0013d0003f0000108085060014b005bf0000100005000010c1010a0015100dbf880c101000ad80007c0001c000040000440608080056c00f7c02054000078404283000a58000780238802dac04283000a58000780002802a08608085000a8806bf84041040002c8104ef000310c38202001370017f005b5000011c10104001330000f0808208000590000d141870400139010bfa3820208002660007e1010410000b2008fa2830e08002720117e019e30182020015b0000f000058085060014b0000f004050c1010a001510054f1418704001390000f013110410406000530145d0c203040015d0727f0000104101040006109fcd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t793 : (Cell.mk ![3,19,97,211] ![3,19,113,421] ![5,1,1,1] ![false,true,false,false]).safe := primePair 3 8831004311845 (by decide +kernel) t791 t792
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t794 : (Cell.mk ![3,19,97,211] ![3,19,113,421] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x145080820006140003e02080c002fe0001e0000a28404100030a00abe01327018206001750000f00415005530c103060016f0000f08203040017b00adf1c10104000670000d0c203040015d0000f026d10410104000610000d080820e001250000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t795 : (Cell.mk ![3,19,97,211] ![3,19,113,421] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t793 t794
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t796 : (Cell.mk ![3,19,127,317] ![3,19,139,367] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x70003300171002b510182020015b0000f14083040007f0000d80002880c101000ad800aff0003100001002b510182020015b0000f14083040007f0083d01203a2030404002b60007fc000cc005d440608080056c0003c5020c10001fc01bf40000c04387800188404283000a580007f042830e0013d0000f08085060014b0047f008b100fa514083040007f0000d01523e085061c0027a0001e1010a0c00296008fe0116a2810608000fe013fa01c6601ee21820214002a204e3fc000d430e0808004dc0003c5020c10001fc00034027cc02cc47040410004cc0003c5061c10004e4042ff0000700005c0001c0059430e0808004dc00abc5020c10001fc026340000e8a041820003f8001e802398e0808200099802df8a0c3820009c80c7f80e98d10182020015b0003f004738085060014b0000f00405005430c1010a001510068f0c107040006d0000d1418704001390000f018f1041820e0007101a3d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t797 : (Cell.mk ![3,19,127,373] ![3,19,139,421] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x10001780003800a98000080000f0003300171101820600175002bf8000bc0001c0054c00004000044060818005d4019bc02a945020c10001fc064f40000c0000780019800b8840c184000b38015f8000080002c0005c0054f0000700003002a100001007b50c1840600161008ff818308001670000f00401005450c18406001610000f14083040007f00acd80002860c203000b0800af8a041820003f802ce804e9d0c18406001610003f14083040007f0047d00003009f10c103060016f03bef08203040017b0601f00001e08508080031a0001e008e30001704284040018d0015f0000100001008151420208001850000f01343e0000608508080031a002fe00b6a28404100030a0001f0104060017f0000f000051420208001850055f00993016010c107040006d0000d80c103000ba800078020a802a9803488608183000b780007860838200036800068410182000bd8082fc041018005fc0003c010545080820006140157c0000c3041c10001b402b77000050016700003081830800167003ef00005a183080c002c20007e00006182060c002de01e3f018206001750000f00005005530c103060016f0000f0c107040006d00add08203040017b0226f035b1041820e0007107b8d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t798 : (Cell.mk ![3,19,127,317] ![3,19,139,421] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 13332387987805 (by decide +kernel) t796 t797
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t799 : (Cell.mk ![3,19,127,317] ![3,19,139,421] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t800 : (Cell.mk ![3,19,127,317] ![3,19,139,421] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t799 t798
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t801 : (Cell.mk ![3,19,127,211] ![3,19,139,313] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x50838502001190003f14083040007f0000d008b31c28104001150000f00e3114082060010f0000f041820e000710000dc70a041000454000bc3041c10001b4011b78208181000868001f80002e0000e002ca103020c0020e0055e000061820e08000da0001b060c18003ec0003c000143060c28003c40003c025cc3041c10001b4000343020c180040403bfc50208180043c0953c1060838001c40c8b40d98780002861408300074800078a041820003f802de80001f0418202000e30003f0047514083040007f0000d009f31408304000e500b3f041820e000710000d0c10104000df0000f023210c18502000ef0246f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t802 : (Cell.mk ![3,19,127,211] ![3,19,139,421] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 8831004311845 (by decide +kernel) t801 t800
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t803 : (Cell.mk ![3,19,127,211] ![3,19,139,421] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x1000170000100005000010c107040006d0051d1830104000c10095f00001041820e0007100edd0c10104000df0131f000010c18502000ef0189f080820e0012501cdf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t804 : (Cell.mk ![3,19,127,211] ![3,19,139,421] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t803 t802
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t805 : (Cell.mk ![3,19,97,211] ![3,19,139,421] ![5,1,1,1] ![false,false,false,false]).safe := primePair 2 9037150158955 (by decide +kernel) t795 t804
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t806 : (Cell.mk ![3,19,97,211] ![3,19,139,421] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x143060c28003c40003e860c185000788001f8023986041830008080517820820300029807368a04103000878095782080820003080b76f0000500173080820200065002bd1830104000c1006ff1c101040006700b3d0c10104000df00f7fc0009c10608080038c0003c01697820c101000718001f80002802d984041040002c806ee8a04182000728090f82082030002980006c04106000698000780202f0003500007080820c000d3002bf00005008330808208000590000d830602000c50000f00405005430808208000590000d041060c000c700acf1830104000c10000f0410406000530000d0c10104000df02a7f0410104000610494d0c18502000ef0613f080820e001250809f0000308382020006b0861d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t807 : (Cell.mk ![3,19,97,211] ![3,19,139,421] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t806 t805
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t808 : (Cell.mk ![3,19,97,431] ![3,19,103,859] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x70820206002ef0000f004731010308002e70000f1c10404002f5009ff0000500003182870400301010bf080820800059014fde000662840a10005560001e20508140056600b7e013ea000061010410000b2018fb80001800b28000380001f0003308301060028d0017f0c106020029300adf00005a301060c0050e0007e00007706080800a040003c010146020c1800a1c0153c026cc20208200016402bf45080c1000a84094fc308081800b740e8bc10410180014c00036860208004ca0001e0082a082060c004b20001f030604004ae0001e183020c004a20001e181060c004960001e0000a082060c004b201b9e024061010410000b20001b418106002330000f004150c185060021d0000f009930808208000590000d0c283020023900f1f0410406000530000d2408606001f70000f080850c0026b03cef09cf1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t809 : (Cell.mk ![3,19,107,431] ![3,19,113,859] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x1c000c40000470a041000cdc00afc000078218287001828001f8a04305001898023f804588a041010019a804ff80b3280bd1e0000e0000638502080066e0055e28104040066a0001e0164a0000601b43438208002f90000f1c10404002f50000f000050099300ad118287040030100c1f8081830016b80007840c18400167800078042a88142050015980007806e9807888a10182001508000786101030016e80a4ff000331028406002a50017f1420508002ab005bf00005102840a002b300b3f00003a301060c0050e0001e0000628406080054200b7e184040c005ba0355e03dc3c28104003370000f1408202003350000f0085500003a000663050e0800602002fe1010404000ca0001a184040c005ba0001e032023820208000ce0349b430104002650000f00005c18106002510000f0c083060024b0000f008450410306002590098f013130c28302002390000f018911c10104000670000d2408606001f70000f080850c0026b0225fe000661890218003fa002fe28312040041200b7e0000a1830a0c0043a0167e000061010404000ca0217a185060400472029fe3820208000ce0327b818208001eb0000f00415a0006e1820808003ce002fe3030410003d600b7e0000a016661010404000ca0239b01040c001d30000f0820604001cf0000f0000500003818101000e6800078410302000e78020f8042a804c98404101000328056e8410104000ef80cf7d000370808208001c10017f0410406001bb0000f0000500b330808202000650000dc10302001af0000f00405081810a001a50000f009830808202000650000d1018206001b100f0f1810104001c9023ff1c101040006705c5d2408606001f70609f080850c0026b0824f08681 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t810 : (Cell.mk ![3,19,97,431] ![3,19,113,859] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 4467038617697 (by decide +kernel) t808 t809
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t811 : (Cell.mk ![3,19,101,1733] ![3,19,103,3463] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x1c000cc3040410029ec0003f0c1010400a7b0002f00465080820600a750000f0c1840400a630000f00003e0000a3860410014620001e3020820014420001e013e62870c08014720167e2030404014fe0491e401040c015ce0519e38208140177205a1e0000a000061010410000b20679bc0000c005d49060c1801b340003c0000f8001a860c2050035d8000786102810035c80007804f9860c184003628059f86241830036980bd790103050038480df7800029004483003b9810b78000192102810042e81377d00003c088020083f0000f200860a008290000f000030818110008410098fc1408200411800078020982080860040a80007821828100413804cf8a1c281003f58000780fea9004483003b980007d2008906007730003f0047324205020085d02b0f080820800059030bd2008616009fd0601f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t812 : (Cell.mk ![3,19,101,1733] ![3,19,103,3463] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x81830600ce50000f0c1830200ce30000f000050c1811c00cc70000f0c1030600ceb00dcf047060200cb90000f181060200d010164f2c2020800c890000f01ec100005800038000080000860c2840059f801ef880c185005a38040f80000f0003100001e209040c016460001e008e228412080165200b7e18508240165a0195e00003840608016220001e1820e20015e60001e010824820610016360131e00002284060c016a205d7e00003c50e082002ad4000fc60a1c1002af4011fc704102802aac0003c033c44060808029fc0003c00004802081802b9c04efc13094704102802ee4135bc1cb8ec06083802c0c0003c3080c1002c440107c3041c4002bcc0003c0000c9040c2002c6c0377c5080c1802d440487f050e080157a0001e008263820814015560001e2030404014fe0001e401040c015ce01bbe050ca3820814017720535e0000605ea361010400644800078e08205005dc8000780432804d18057084041040002c80616d123410026a40003c3041028027640107cd040c200266c0003c0324430208180250c0003c0485404d4f4103080099b0000f0c08206009430000f00005009a300ae1c20202007cd0000f0428308007d30040f0808206007c30000f1438502007eb00c8f010c52008906007730000f016430178124205020085d018cf0808208000590000d2008616009fd041ff (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t813 : (Cell.mk ![3,19,101,1733] ![3,19,103,3463] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t811 t812
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t814 : (Cell.mk ![3,19,103,3467] ![3,19,103,6917] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x400014616281003d9c0057c0000780002800b89628106007ad8015f80000c24202007928000780002860848400794802a78608083007a3804c7806e09408301007ac807878608086007ca81127800009018181007fd813e780000d2c1830800e870003fc2050800e750000f00405102840400e710000f142020600e6b0000f0c1840a00e7d00dcf1c2810600eb10167f01ab11c1010c00e4b0000f00001242020e00f170217f000051478406010bb0543f10284040142f0587f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t815 : (Cell.mk ![3,19,103,3467] ![3,19,103,6917] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x280003863020500c7580007802d9981028300c7280007e6040a0c031ca0005e008ca5831810031ea021bfc5060c18063640003c011cc3060c080635c0003c027d43020c280631c0003c3080c18062b40003c40a0c180637c04efc0000e8a0428400bf08001fe0a042805efc0003c0105410a0c1805ecc0003c40c140805f240267c50c102805fd40493c05a0c5060418061dc05f3cf0a1010065141293c706081805e540003c14b0400017800008214083009c58000780000803798a04182009c380007e28106080270e0005e008c2182060c026f60001e000024010a040272202f3e000020000630304240278603cbf8e181850097e800178a0c3860098680237821828300993804578067080001cf0e083004b040007f0106080256a0001e0830404025660001e010a23820c040257e0133e00002026c63030a3c025be0295e3820214026ba0509e00003218303009208000780210802b186041820090f80007c40906011f50000f0808812011fb003ff000030c101100120d0097f2048306011ef0000f0c18410011d70000f000030c083040121f0177f01bb19060c100457c0003c70a0448045bc010bc0218c3120430044e40003c0378411808080469403cbcc082410049e40ecfc00004244161858a007b580007840430b007bf801ff804198c2c502007b3800079628106007ad800079408301007ac80007800018608086007ca80bbf9018181007fd80ddf80ff8f101070a00f0d0000f1c2810400f070000f1c2811200edb0000f00cf31c2810600eb10000f1c1010c00e4b0000f016b1242020e00f17017ff03d651478406010bb03eaf10284040142f0d52f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t816 : (Cell.mk ![3,19,103,3467] ![3,19,103,6917] ![8,2,1,1] ![false,false,false,false]).safe := powerPair 1 t814 t815
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t817 : (Cell.mk ![3,19,103,3467] ![3,19,103,6917] ![7,2,1,1] ![true,false,false,false]).safe := unpacked 0xc4041c2803c340003e0e140803c2c0003c0000c4041c2803c340153c0261470a041003c1c0003c70a044803b6c0003c0000ec18b0600e950000f0c5830600e8f0000f00835140831600e9b0097f2c1830800e870000f0c1840a00e7d0000f016631c2810600eb1017af1c1010c00e4b0000f242020e00f170390f000051478406010bb03e8f10284040142f042cf00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t818 : (Cell.mk ![3,19,103,3467] ![3,19,103,6917] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 0 t817 t816
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t819 : (Cell.mk ![3,19,101,3467] ![3,19,101,6917] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x45060c18063640007c3060c080635c0003c000070a0c20062e40003c5061018062cc0003c021043020c280631c0263c00006810c140310a0001e0860a0c030fe0001e18502180311e010be01922184060c0315a01bbe205060c031be055de00003820502017f30000f1408508017e10000f1030502017c90000f143040a017f500c9f010d11418106018770121f000013c2840401945047fff060410059a40003c5080878059d4010bc10428180593c0003c304181805af4032bc043848201420057140003c706081805e54059bc000041a057820c040257e0001e3030a3c025be0083e3820214026ba010be6041208024f20001e021a228f080c021760001e02caa20508080285e02f3e10a4742060a017cb0000f000031408508017e10055fc60a042805efc0003c10a0c1805ecc0003c40c140805f24022bc50c102805fd4059fc0000c5060418061dc06ffcf0a101006514080ff820c10600b618001f860418200b678023f860818100b6c8045f900428100b758067f8e1810a00b878089f80ab9860830300b5e80007904028400ae2800078e0c10300bca80f9f823f2881420200a1780007d2410302012710003f2430606012410000f0c083040121f0000f0460202011a50000f3020904012790113f1478406010bb0000f0000510284040142f01aff01f3306dd1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t820 : (Cell.mk ![3,19,101,3467] ![3,19,103,6917] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 8830998020185 (by decide +kernel) t819 t818
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t821 : (Cell.mk ![3,19,101,83417] ![3,19,101,90359] ![12,4,1,1] ![false,false,true,false]).safe := unpacked 0x388182870b02d8001f802398c143820b02b800078e080830b027800078000190103050b034807bfc0104102bf960001e082080c2bf8a0001e48802082bfa6010de0194658404042bf420001e38b061c2bff60245e40308142be560001e05ca23050e242bae60001fc1010415a510000f00411041030815a430000f00001503820215a5500adf00001301860815a910105f1028c0215af10149f00001180860615bdb01a1f00001182871215d7301f9f023d38e0c5810acca800078e24a010ac888000780000d030c0e1580f0000f186070a158050000f148090c157c70000f180880c1577b0000f010f1442140c158350123f00001c2c2020a9fe8000798044860a9e2800078c043020aa1f8042f961c1820aa888064f8086890101090ab548090f81be9a2044010ad0681c8fc0c140854e3c0003c0104c60a041054e2c0003c508182854e440267c0000cc02243054f1403c7c6021810550fc04d7cb0e0c105544405e7c808084855aa406f7c0000d1022008568340857c09647c3020e152e10000f3078604152ef0042f00863181070a152d70000f6008e0c1523b0000f242870a151750000f1821d0214fab0000f00003c6020e148010000f3c1860a147c70000f0c18f061482b0084f1450b0e147410000f484040a14905010cf015031c3060614c6f0164f036616c2020615343037af (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t822 : (Cell.mk ![3,19,101,90371] ![3,19,101,97303] ![12,4,1,1] ![false,false,true,false]).safe := unpacked 0x704182061672f0003f00471005b30c10308167270000fc0009c206101059c8c0003c0000c3040c2059c9c01bbc02c84308084859c440003c212189059b840003f800198c4818d0b360800bf92189030b36d802df84243120b370804ff807189c041820b39a817c78000180000ca0a1c10599a40003e828704166690000f004210c5050e1666d009bf000011c281041669f00f3f01373ca0a1c10599a4000bc3141438599b4011bc70a041059a7c022bc0000c0388685840c1662b0000f004212c20612166190000f009a3c0008450e0850599540313d206341059af40d27c00007c20304165b50000f004233c3080e1656b0000f009a1282860e165050000fc0009c2060c20593b40003c0000c3061010593a40003c30808085939c0003c7040c18593d403dbc0000f4858306164a10002f282860e165050194f01d81442051e165c702def3c185141641b0000f00001000033018d0a167890a93f00001304011616e5b0aebf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t823 : (Cell.mk ![3,19,101,83417] ![3,19,101,97303] ![12,4,1,1] ![false,false,true,false]).safe := primePair 3 26496752246961 (by decide +kernel) t821 t822
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t824 : (Cell.mk ![3,19,101,83417] ![3,19,101,97303] ![11,4,1,1] ![true,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t825 : (Cell.mk ![3,19,101,83417] ![3,19,101,97303] ![11,4,1,1] ![false,false,true,false]).safe := powerPair 0 t824 t823
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t826 : (Cell.mk ![3,19,101,97327] ![3,19,101,111217] ![11,4,1,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t827 : (Cell.mk ![3,19,101,83417] ![3,19,101,111217] ![11,4,1,1] ![false,false,true,false]).safe := primePair 3 52813359053803 (by decide +kernel) t825 t826
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t828 : (Cell.mk ![3,19,101,83417] ![3,19,101,111217] ![10,4,1,1] ![true,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t829 : (Cell.mk ![3,19,101,83417] ![3,19,101,111217] ![10,4,1,1] ![false,false,true,false]).safe := powerPair 0 t828 t827
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t830 : (Cell.mk ![3,19,101,83417] ![3,19,101,111217] ![10,3,1,1] ![false,true,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t831 : (Cell.mk ![3,19,101,83417] ![3,19,101,111217] ![10,3,1,1] ![false,false,true,false]).safe := powerPair 1 t830 t829
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t832 : (Cell.mk ![3,19,101,55609] ![3,19,101,83407] ![10,3,1,1] ![false,false,true,false]).safe := unpacked 0x1a445030990280007a22818c098f68000780001e24484098cc80007920c489098d0802079224202098ca8000780641980c103098ee806e78a3488a0990580dd786284070998080ff7982810409a5b8121780001e6850218262c60005e60220082703e05c1e06483c041030946b80007860830d094528000786247870942e800078c301030940580007a81070109470808779c0c187093928000780cb19004281091ee800078c2810708e7f80007811908a10589095438123780000ec8606181d8ba0005e90406201d8160001e3190c0c1d8d20115e28a0a0c1d7620001e00007c283080e6bd0000f24103060e6e30041f20205080e7050085f68205140e76b00c9f18601040e84b010df015132c211080e9e70165f14487060ed6502cff0c2030a0e6ad0000f1c2831a0f42b0357f039b1500820210f7303aff00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t833 : (Cell.mk ![3,19,101,55609] ![3,19,101,111217] ![10,3,1,1] ![false,false,true,false]).safe := primePair 3 22093590775229 (by decide +kernel) t832 t831
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t834 : (Cell.mk ![3,19,101,55609] ![3,19,101,111217] ![9,3,1,1] ![true,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t835 : (Cell.mk ![3,19,101,55609] ![3,19,101,111217] ![9,3,1,1] ![false,false,true,false]).safe := powerPair 0 t834 t833
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t836 : (Cell.mk ![3,19,101,111227] ![3,19,101,0] ![9,3,1,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t837 : (Cell.mk ![3,19,101,55609] ![3,19,101,0] ![9,3,1,1] ![false,false,true,false]).safe := primePair 3 22096000430675 (by decide +kernel) t835 t836
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t838 : (Cell.mk ![3,19,101,27803] ![3,19,101,55603] ![9,3,1,1] ![false,false,true,false]).safe := unpacked 0x8000380000840c481069448014f800008c08189069458040f800008c181030694e806cf80000c000049020c10349fc0003c00004312041834a0c01b7ce08183034a9c078bc00004418143034c5408ebc00004906142034ff40a4bcc061010356d40b5bc00006090c0c1a46a0001e486062c1a43e0001e010a258406081a41a0001e000038089060d1bd0000f24186180d1990000f186020e0d1870000f00c9138301120d1c300ddf1c182060d1770000f00001e144810680f800078a240850680a80007821408e067fb800079a08385068198064f9e08208067da8000780a8884242020684f80b2f8e084840677680007d06281832e640003c70a0c5032e7c0107c302083832f0c0217c716181832f5c0327d40818283310c0437c4040c20335240547c704242033bb40657c07644a0410483491c1913c000068194120bef90000f504830c0bee70000f20503280bf0b0086f18085020bed90000f2c3060e0bf93010ef0418c120c1490152f301030e0c4bb0196f01da128189160cb7101eef000018c1808c05ef78000f862a980000c222430284d40003c5084448285040107d1121818284bc0003cc061420285d40327c60e1478287140437c3061c28284440003c606081827db40003c910107026f740003c90410182549c0003c0984409d4c40a104821e3c0003f090a181188e0001e000062030c24118ba00abe1850610119020133e4850c18118760001e5830208117aa0001e0000660a04041195602f3fc10a1c102296c000fc50e08302293c0003c7041818229240003c60214382297c033fc81e1808229dc044fc30818482288c0003c066ccf0c0c10225340003c706080822c1c07cfc3040428239a40fd3c90410182549c10e3c0000e40890c06df70000f383010a06dc30000f241071006d3f0000f602840a06e2900caf241810406ff1010ef3c1821a0733d0152f0c1040607a150196f01da310284120878f01eef06c21401860a0a2bb09a3f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t839 : (Cell.mk ![3,19,101,27803] ![3,19,101,0] ![9,3,1,1] ![false,false,true,false]).safe := primePair 3 13436033489147 (by decide +kernel) t838 t837
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t840 : (Cell.mk ![3,19,101,27803] ![3,19,101,0] ![8,3,1,1] ![true,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t841 : (Cell.mk ![3,19,101,27803] ![3,19,101,0] ![8,3,1,1] ![false,false,true,false]).safe := powerPair 0 t840 t839
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t842 : (Cell.mk ![3,19,101,13901] ![3,19,101,27799] ![8,3,1,1] ![false,false,true,false]).safe := unpacked 0xc0404100fcdc0003c30630100fcf4010bc0000e03060807dae0001e00826a810c2007dde00abe7030e0807ef20267e082020807d720001e6830608080ba0377e00007f101030c038350000f0818602038330000f082020603841008bf18089160380b0000f1418404038530113f0418304038c50157f1c10112037df0000f01df310183060399501f3f182860603cf10239f2420508043b50490f10a01120513504d4f05181 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t843 : (Cell.mk ![3,19,101,13901] ![3,19,101,0] ![8,3,1,1] ![false,false,true,false]).safe := primePair 3 8899453283459 (by decide +kernel) t842 t841
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t844 : (Cell.mk ![3,19,101,13901] ![3,19,101,0] ![8,3,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t845 : (Cell.mk ![3,19,101,13901] ![3,19,101,0] ![8,3,1,1] ![false,false,false,false]).safe := powerPair 2 t843 t844
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t846 : (Cell.mk ![3,19,101,6947] ![3,19,101,13883] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t847 : (Cell.mk ![3,19,101,6947] ![3,19,101,0] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 39651410720305 (by decide +kernel) t846 t845
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t848 : (Cell.mk ![3,19,101,6947] ![3,19,101,0] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x10000500001a1840404085060001e008e218308080850a00b7e0000260306100851201b9e0000240c060c085220269e0000342020c28109cc0003c1061448109840003c022c45120c18109540003e920c181021298001f8a241830212a8023f80458860c08802121800078000088080830213e80ed780002961c1850216981df780000f000351070602041bd0017f0820e0c041bf005bf3830106041b70000f1818208041e700e3f01271180830c041ab0000fc0c30d0209f800078020886186820209d80007800009808303020b28056f800008c04186020d58082f80a4afc18308040a90000f0c20312040910000f008611810f06040b7009af00df534103020413300f3fa3418302030800079214683020338020f8610189020488042f8c087830205b8064f800029a08181020998090f80b28860c1030210c82c6780000de0848101fb280007842408301faf80007860c60201f9e80007aa0430801f77800078086a9c0c38201fbc8090f80b40820808201f5c80007800009a0c1820202e80ea7c0a1c400f25c0003c50e20380f2240003c50814380f29c0217c90218280f31c0327c7101c100f2140003c00016830610077860001e4810a0c077a20083e0851204077c2010be20502140775a0001e021aa3860a100782e0243e1830e18076720001e061c2203060c0732a0001e3050c0c079e206cde000024840a100876a1fa1e21402240a26a2029e0000210302180d90620d9e0000b82811e033830000f3c10306033730000f00005f0e0c180cbb40003c01094a0618180ccbc015bc40c14080ce8404cfc30614500d1b405dfcc0208080cb240003c07fc440630180bd440003c00006800038e08189011ca800bf840c483011c78000780002840c382011d68059f8c0c106011f1807bf841048501221809dfd141810c023450000f380830c022f70000f0c502020229d0000f0c30c080236300cff0c3050e025190292f1018806021c10000f031a13820b0c02875032ef0000524101040363105f1f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t849 : (Cell.mk ![3,19,101,6947] ![3,19,101,0] ![8,2,1,1] ![false,false,false,false]).safe := powerPair 1 t848 t847
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t850 : (Cell.mk ![3,19,101,6947] ![3,19,101,0] ![7,2,1,1] ![true,false,false,false]).safe := unpacked 0x380002800b9860c20501ddc800078a0c18401de18037f920428301de88059f80001821448101df08085ffc000d430a24180ed64005fc40614480ed7c016fc5120c180ed4c0003c038cc9080c280edc403dfc40a04280eeb404f7c0001470c14200f05c0b93e840608075c20001e3830a10075d60083e000062810614076220133ff870c0c074ce0001e00846587043c0750e00ade2030418075aa0139e037aa3860608074c60001e1830e1807672042be00007880c18301cca800178c1430301e7882edf9210284021da830ff88500890289a8331f840c086036418353f80002f0000504302020357b0000f14086040357d005bf1810104035770000f2c1810a0358f00e3f000051048202035bd013bfbc2870c034af0000f1c305080349d0000f008551c4070a034c90099f14508060353b00e0f0c185140346d0000f02e733008202032c90000f1018c0602f510000f3820b0c028750000f0000524101040363103dbf00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t851 : (Cell.mk ![3,19,101,6947] ![3,19,101,0] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 0 t850 t849
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t852 : (Cell.mk ![3,19,103,8677] ![3,19,103,9103] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0xcc08141808d4c000bc0001700027000030410302023270000f081811c0230b0000f0c08e02023090000f00003200820602329010af014e5141810c023450162f380830c022f70000f0c502020229d0000f0288180002800ab8000080000863c18a011518028f800009e0c5020114f800078000080002840c7830115b808af800009c041860117b80b6fd020218045220001e008420860a040450a0001f140830a022750000f0000118281060227f0059f0000104305020228500b1f00f55e10a0424044720007e5021210044620001e3021408044960117e019e201c6a1850218044ce01efe000032101830111280007880c182011108000780002f1018208021e90000f0c20304021f10047f0c10404021e50000f00cf51818308021fb00e3f01c1108484060222b01d5f0c502020229d050bf0000107143 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t853 : (Cell.mk ![3,19,103,9109] ![3,19,103,9533] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0xc14383012898000780208802a98a1c1860128380007d0000700173182870602513002bf00003c50e0c300941c000bc032460000e0000600002186060c049f60001f800038000186181830127d8015780370800008e0c30301280808bf800018a1c1860128380b7f8000080e3ae0c1010127a80007860808b0126f8000780420c00004000040001c11604100936400f7c000042022c08093740257c0000430404580937c03b7c000040514cb0208080935c0003f8001982080850126680007840428101265800078000196041010126b8059f807b881a028c0c1820127b81aa780000d060c38092840003c0104c3061c180926c0003c0264402b543160c08091f40003e83061c049420001e00007860c3830124d8001780002f041048091340003c0000c3020838091ac0157c026543160c08091f402b7c068045020c28092ec0ae7f24281040243d0000f00465284010c0240b0000f009e1181820c023e30000f082090a0244300f6f0000100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t854 : (Cell.mk ![3,19,103,8677] ![3,19,103,9533] ![10,3,2,1] ![false,false,false,false]).safe := primePair 3 13403527586659 (by decide +kernel) t852 t853
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t855 : (Cell.mk ![3,19,103,8677] ![3,19,103,9533] ![9,3,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t856 : (Cell.mk ![3,19,103,8677] ![3,19,103,9533] ![9,3,2,1] ![false,false,false,false]).safe := powerPair 0 t855 t854
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t857 : (Cell.mk ![3,19,103,9539] ![3,19,103,10399] ![9,3,2,1] ![false,false,false,false]).safe := unpacked 0x1101860a025270001f000010059348104060253d006df00001000051c902080254300d9f000010c30106025970131f2418206026050175f00001000030c4840a026cb01e1f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t858 : (Cell.mk ![3,19,103,8677] ![3,19,103,10399] ![9,3,2,1] ![false,false,false,false]).safe := primePair 3 13401654830361 (by decide +kernel) t856 t857
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t859 : (Cell.mk ![3,19,103,6947] ![3,19,103,8669] ![9,3,2,1] ![false,false,false,false]).safe := unpacked 0x11061c10083ec0003c0001440c441808434015fc514080808564026fc037c60c10f0106280007860878101061800078c04182010718041f8063a9e0428401058800078a303030103b8000780b18861c1060107780bbf81571940c1010101380007d00007000030c1010a0201d0000f00003a2430400ff580007802098a0428900fff802af80002f00033101030e01fd30000f182020601fe1005bf00003e3018300fd78000780209840c38c00fdd802af80a62921820200ff380b07980c18500fd280007960c08800f9c8000780001940c1010101381b8781da0d183820601e250003f101030801df90000f180830601d990000f00cf3304811001ca50000f012713010f0201e4d013bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t860 : (Cell.mk ![3,19,103,6947] ![3,19,103,10399] ![9,3,2,1] ![false,false,false,false]).safe := primePair 3 17697419043265 (by decide +kernel) t859 t858
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t861 : (Cell.mk ![3,19,103,6947] ![3,19,103,10399] ![8,3,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t862 : (Cell.mk ![3,19,103,6947] ![3,19,103,10399] ![8,3,2,1] ![false,false,false,false]).safe := powerPair 0 t861 t860
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t863 : (Cell.mk ![3,19,103,10427] ![3,19,103,13883] ![8,3,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t864 : (Cell.mk ![3,19,103,6947] ![3,19,103,13883] ![8,3,2,1] ![false,false,false,false]).safe := primePair 3 61713055492213 (by decide +kernel) t862 t863
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t865 : (Cell.mk ![3,19,103,6947] ![3,19,103,13883] ![8,3,1,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t866 : (Cell.mk ![3,19,103,6947] ![3,19,103,13883] ![8,3,1,1] ![false,false,false,false]).safe := powerPair 2 t865 t864
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t867 : (Cell.mk ![3,19,103,13901] ![3,19,103,0] ![8,3,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t868 : (Cell.mk ![3,19,103,6947] ![3,19,103,0] ![8,3,1,1] ![false,false,false,false]).safe := primePair 3 39651410720305 (by decide +kernel) t866 t867
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t869 : (Cell.mk ![3,19,103,6947] ![3,19,103,0] ![8,2,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t870 : (Cell.mk ![3,19,103,6947] ![3,19,103,0] ![8,2,1,1] ![false,false,false,false]).safe := powerPair 1 t869 t868
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t871 : (Cell.mk ![3,19,103,6947] ![3,19,103,0] ![7,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t872 : (Cell.mk ![3,19,103,6947] ![3,19,103,0] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 0 t871 t870
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t873 : (Cell.mk ![3,19,101,6947] ![3,19,103,0] ![7,2,1,1] ![false,false,false,false]).safe := primePair 2 8830998020185 (by decide +kernel) t851 t872
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t874 : (Cell.mk ![3,19,101,3467] ![3,19,103,0] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 66074322148083 (by decide +kernel) t820 t873
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t875 : (Cell.mk ![3,19,101,3467] ![3,19,103,0] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t876 : (Cell.mk ![3,19,101,3467] ![3,19,103,0] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t875 t874
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t877 : (Cell.mk ![3,19,101,1733] ![3,19,103,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 8830998023545 (by decide +kernel) t813 t876
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t878 : (Cell.mk ![3,19,97,1733] ![3,19,97,0] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0xb061c100dfcc0003c0000c60224580e02c015bc50610100e14c026bc1060c100e314037bfe781062c06f1a0001e008e630f020c06f4600b7e5870a2806ec20001e90a040406e020001e382022406fbe0253e00006203060c0732a0547e3050c0c079e205cfe4840a100876a0657e21402240a26a06dfe10302180d9060767e07eebc82020c064de0001e2030c24064f60085e1040608064b20001e2840a24063b60001e1830820062120001e02a4660104040659202cde203180c05ea20001e7041618050ea0001e0468a482020806c620491f81030e023b10000f0c20604023c50041f00005a1030e080475a0007e3030418047c601c1e1041214048860249f810283011a980007802128a0c086011a2800079c041860117b8000786281010114e800078618604011b18091786182870128c81677880c403010e0800079c105860143a81ab780002920808201b1881d7781f91d808812011fb0000f0c101100120d0040f2048306011ef0000f0c18410011d70000f0c083040121f010cf0460202011a50000f3020904012790194f1478406010bb0000f021c510284040142f0230f027733c1820801af3028bf0d6c1080820800d790000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t879 : (Cell.mk ![3,19,97,1733] ![3,19,103,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 4467846021203 (by decide +kernel) t878 t877
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t880 : (Cell.mk ![3,19,97,863] ![3,19,103,1723] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x3000271030606005d50016f00003c60c0c1001744000bc60818300176c02d3c40608180181c03e3c30404180190404f3c060140000f85121000aba0001e1070a2400aca0083e104060800b2a010be0000b49080c1801544000fc0490c60608080173c04e3e83020c00c9a0001e505060400ca60083e601040c00cf2010be182020c00c820001e021aa02426303040400b9e0001e1010410000b202f3a09c23818106004c70000f004150c185080048b0000f009930808208000590000d241810a0041b0000f013510c08304004ff0149f0410406000530000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t881 : (Cell.mk ![3,19,97,863] ![3,19,103,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 22026213394083 (by decide +kernel) t880 t879
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t882 : (Cell.mk ![3,19,97,863] ![3,19,103,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x7000050c184060044f0000f005b30c20306004490000f0c18202004430000f2c183080045500f7f000050c185080048b014ff00003c606101800f440003c4060c1000f1c0003c304181800f7c022bc0339780002860c107001dc800bf8608383001d980007880c182001e3804ff8608303001ef8071f80002809d9d80820e0035f0000f004050850202003710054f009b31c18304003a900aff241810a0041b0324f0c08304004ff050ff0410406000530553d140860a006a30597f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t883 : (Cell.mk ![3,19,97,863] ![3,19,103,0] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t882 t881
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t884 : (Cell.mk ![3,19,107,863] ![3,19,109,1291] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x380890a004e10000f004030c10112004eb0054f2428606004cf0000f00de11818106004c70000f013650c185080048b0000fe000020000a0890a18009aa0057e000021011214009c20107e000021820224009d601b7e00003c000d450c0c0801334005fc016c490a18180133c01bfc00006030614009260001e304060c0093a0083e106080c00946010be01922303020c0098e01bbe0000b0000704583060045d0000f00001000011408b06004630081f0000110281160046900d9f00001848302004250000f08082120042d0040f0c18202004430084f00c812c183080045500dcf025150c185080048b0265f05d83a18181002668000780209921430300267802af8c0c083002638000780002d830610008aa0001e0084a1830a100091600ade00006033e36840a04008fe0001e205022c008d20001e5830610008aa0001e0192a1830a100091601bbe02486027021010404000ca0299b40001c3021408010640003c5021418010240003c506042800ff40003c0001706083800ee40003c3041c1800ecc0003c4060c1000f1c0213c03214304181800f7c0373c085cc08ac4202080800194000347060c1000ea40003c90604280106c0b1fee0c107001dc80007802018608383001d980007880c182001e3804c7806e28608303001ef807878000184041010003280a5ee2021408006e60005e2840428006ee008de2050808007160115e0000b40001c005cca04041000db40003c202083800d7c0003c00014214080800dc4031fc0000e050808007160001e0000bc10104003550000f080820e0035f0041f008550850202003710099f013230808202000650146d1c18304003a9038bf241810a0041b055ef05a21 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t885 : (Cell.mk ![3,19,113,863] ![3,19,113,1291] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x600043000030000100295005370000100001c000940059c10a041800fd40003c01b84302140800fec020be80018800028015b8214083001fa801ff80000800008604281001fd8055f8077980000e0004a002ce0830418007ca0001e00006010422810608007e2012de2830214007fa068de000020000b83041c007720001e008061820e0c007660001e20306080078e0131e01b820000a1820c0c007be0209e0000600003c000c400004306082000e840003c01bcc0000608142000e3c0003c0100c01504304102800e5c01a3c40a101000e2c0003f800198808502001b9800bf8a1010a001bb802df8814202001c5804ff80718813f28428101001b880007d020208006da0001e000034000dc704041000d54005fc016c4202083800d7c01bfc00014214080800dc40477c0584e8101040036d0000f080820e0035f0000f00005085020200371009af0000300f211c18304003a90551f241810a0041b0ab7f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t886 : (Cell.mk ![3,19,107,863] ![3,19,113,1291] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 30855317684327 (by decide +kernel) t884 t885
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t887 : (Cell.mk ![3,19,107,1297] ![3,19,109,1499] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0xe0000b80013800b28208203002cc801578604104002cf8042f800018c0c082002d3806ef8a18181002d58090fe182020800b1e0001e1070a2400aca0001e104060800b2a0115e046620000b0183220052f0000f0041100003e191060400a4e0007e008e200b66183220c00a5200dfe00002883021800a360001e000020310a484060c00aa20339e00006000030001700001041070a005770000f00001080820e005810081f000010c101040058f00d9f000018e14484002ae8000780000841c289002b2802cf8410182002ca80e778000081132c41810c0051b0000f0043100575242030600551006bf02e93a24203002ab80007802098e14484002ae802af841c289002b2804cf8410182002ca806ef8090a9210183002a880007d08082060050b0000f0410302005090000f181010400511008bf441810c0051b00cff000052420306005510127f016b302f810808202000650609d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t888 : (Cell.mk ![3,19,107,1511] ![3,19,109,1723] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x180013800b0c000040054f00021000010000100003005270000100a3508203040060d00e1f0000100001101040600611014df00003000011c104040061f01b9fc0009c005943040c30017ec00abc01b842061820017cc0003f80018c0001c0000400a540000430c10300179c0003c000042061820017cc0303c0410c00006060c0c00baa0001e00007c00014005cc60c0c100174400afc0310460818300176c0363c40608180181c0c3bc00004304041801904158fc000140000c0000683020c00c9a0001e00826505060400ca600abe601040c00cf20133e01ba2182020c00c820001e026abc000d4005c43020c10019240003f820c101003238001f80002860418200324802df804f88a0c08300326809178000094141810032980bd798041030033c80df780000c70410100187c0003c40608180181c0003c000043040418019040277c000140c2cf80019800ba84041820031e8000786083820031580007f000050838208006230017f0c107040062b005bf009f31c104040061f0000f1018206006070000f0c101060064101eef0000500003025a108082020006506d6d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t889 : (Cell.mk ![3,19,107,1297] ![3,19,109,1723] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 26491897251279 (by decide +kernel) t887 t888
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t890 : (Cell.mk ![3,19,107,1297] ![3,19,109,1723] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t891 : (Cell.mk ![3,19,107,1297] ![3,19,109,1723] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t890 t889
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t892 : (Cell.mk ![3,19,113,1297] ![3,19,113,1723] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t893 : (Cell.mk ![3,19,107,1297] ![3,19,113,1723] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 30855317684327 (by decide +kernel) t891 t892
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t894 : (Cell.mk ![3,19,107,863] ![3,19,113,1723] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 13229308773631 (by decide +kernel) t886 t893
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t895 : (Cell.mk ![3,19,107,1733] ![3,19,113,0] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x80003800a982081810042880007d0000700173041030200851002bf006f1c000840001c0000c1040c080214400fbc00004025940000450208180214c06bbc000040000f80019800b88015a86044010041f80007d00033000070000300005e000660880218010660001e00b6a18110040107e00dfe020c24010c14010520001f00430500414800078021080001840c088004208125f80000f00035001711408202008210000f182810400823006ff0000100c738606140100a0001e007ea1010c0c0101e00a7e3030a1c00fee0001e01b6201de608202180102a0207f800028614385003f6800078c0c287003fb802d78000182080860040a80597807b082182810041381967d02141801f6c0003c70a042801f840107c0214c10a0c2001f4c0003c03744202081801f0c0003c50e140801fac04d7c0000400017800198224183003b680007f0000304483060076d0017f005b500003c30502007550000f0c1860a007570040f00843241830c007610098f1828104007510000f01fe1202060a007090000f8c041030037880007f000330410312006df0017f0818906006d90000f1808206006f1009ff00e31000031430104006f70150f0000180000920c1830036680007802c9860c1840036280007f000030c1840a006bb0000f0c20502006b90000f000030c18308006c500b3f00f710c48306006d301bcf00001202060a0070903bcf04005200890600773066af000030000108082020006510a4d24205020085d10e8f2008616009fd112cf000011c10104000671184d080820800d7911c8f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t896 : (Cell.mk ![3,19,107,863] ![3,19,113,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 22026213394083 (by decide +kernel) t894 t895
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t897 : (Cell.mk ![3,19,107,863] ![3,19,113,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t898 : (Cell.mk ![3,19,107,863] ![3,19,113,0] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t897 t896
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t899 : (Cell.mk ![3,19,97,863] ![3,19,113,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 4467038617697 (by decide +kernel) t883 t898
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t900 : (Cell.mk ![3,19,97,431] ![3,19,113,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 8831004312391 (by decide +kernel) t810 t899
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t901 : (Cell.mk ![3,19,97,431] ![3,19,113,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x5000310000700001000010c08502001a30000f00001081810a001a500abf00005000011018206001b10117f1810104001c9015bf0000104104060005301b3d2408606001f701f7f080850c0026b023bf000010410104000610293d080820e0034702d7f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t902 : (Cell.mk ![3,19,97,431] ![3,19,113,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t901 t900
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t903 : (Cell.mk ![3,19,127,431] ![3,19,139,0] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0xe000061820808003ce002fe00b620000a3030410003d60107e0000600003c000c60000e0000200526000022020818003a60001e000020180b8818101000e68000780230802d28410302000e780377f00031000011030202001cd002bf00001000050820604001cf0097f00db3e0000620604040039a002fe0000a1040c080039e00dfe00006018e21040410003be06a1e1820e08000da0907b4000c4005df8001880211800008410182000db803578208203000dd8057780000800028000180000f000030c10302001af0000f005b1e00066002e218206040035e0057e000020106b810a04003460001e0080200a8a10302140034a00d1f4000c4000040001c0000410a042800664014fc0000430214080068c02afc0000400014206042800694045fc056cc000044060818006c40cd7f800188404104000e0800bf8208203000dd80007800008059a80639f000330808208001c10017f0410406001bb0000f009f50000300c71c10302001af0000f00005c08502001a30000f00405081810a001a50054f00ec3010011018206001b10114f0c107040006d030ed1810104001c9080df00001041820e000710d2cd2408606001f70d70f080850c0026b0db4f00001080820e003470e0cf00003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t904 : (Cell.mk ![3,19,97,431] ![3,19,139,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 2 9037150158955 (by decide +kernel) t902 t903
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t905 : (Cell.mk ![3,19,97,431] ![3,19,139,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t906 : (Cell.mk ![3,19,97,431] ![3,19,139,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t905 t904
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t907 : (Cell.mk ![3,19,97,211] ![3,19,139,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 22025942860177 (by decide +kernel) t807 t906
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t908 : (Cell.mk ![3,19,149,211] ![3,19,167,257] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x180013800b080152d000310c28106000e90000f8000bf0003100005000010c28106000e90054f00983a00062185020c001d20001e00b66182060c0012e00dfbc0001430a0418003a4005fc0000f80002861408300074800bf802d986081830004b8037e80910c18202000e30000f003f5005330c10306000970000d00ab11408304000e500bffc0009c10608080038c0003f000270418202000e30016f005a5000030c103060009700dcd1408304000e50120f01641c28106000e90000f000031408304000e50000f0c1810a0008b0000d00dc108183020009500f0de0000a1010418001a60001e00007c0001420208300034c0003c016cc3040c180025c01bf60c1808003140003c0100c3040c180025c0003410418300031c0263c60c0410003040003c090842060c08002540003430404100037c0a6bf80002841830100062800bf860428100044802de800018208306000638059f860c08500045807bed0c08502000890000d004730c1810a0008b005bd1830104000c1009ff081830200095021ed0c10104000df0262f02a61 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t909 : (Cell.mk ![3,19,173,211] ![3,19,193,257] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x40001c0001410608080038c00a7c000040204f00007000050418202000e3002af00003008210418304000a3012bd1408304000e5016ff000010428106000ad01c7d80000800ab80002800008404281000598028e804a9f000050808502000b30017d00003006f11830104000c1012cf000018000980000800038000280000e00042002ce0054b8001380002801508a0418300053803e6e0000e002ca00542281060c0014e0001a1010418001a60105f000010000700005000011408306000a70051d080820c000d30095f00d930000180003800aa800008a0418300053801eec0005c0055780002800b88a041830005380006841830100062804c780ae9e0000e002ca281060c0014e0055b80013800b28a0418300053800068418301000628037780001809a0820830600063815cff00035080820c000d30017f005b3006f1041060c000c70000f0418304000a300c7d1830104000c10000fc0001c0001420c18080031400abc0000c10418300031c020bc1060c100028c031b700007000051408306000a70000d000030418304000a30000d1830104000c100c6f021410428106000ad0960d0c10104000df0b28f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t910 : (Cell.mk ![3,19,149,211] ![3,19,193,257] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 13297761910941 (by decide +kernel) t908 t909
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t911 : (Cell.mk ![3,19,149,263] ![3,19,157,313] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x20002700001000030029700001c0009c005841041c280046c00abc00014000070002700161002a5a000621070a040023200abf8000382083850008d80007802d280370841c2810008c8000786042810004480636d000070017100005000010838502001190053f0c08502000890097d00db3e0000a1070a0400232002fe1810a040011200b7a00006016634000c430214080022400034016ce8604281000448001e80239802d88e140820008a806f7860c0850004582bbe80000e0000e08206040021a0001e00b4a00dc2103020c0020e0001fc000c4000140000420604180041c00ffc020ce840c083000838001f80001802d8e0c185000788000780201802a086041830008080347f04103020010d0000f004750818106001070000f0c08502000890000d00e3300f710c08306001010000f0c1810a0008b014fdc0001c1040c0800434005bc000170000300003002a7003e50818106001070052f0c08502000890104d00003c0001c1060c18003ec0003c01694302140800224000343060c28003c40003e0c1830007d80007800028604281000448029ed0c08502000890000d0c1830a000f10047f012230c0830600101022cf0c1810a0008b03ccd0410114082060010f082ff (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t912 : (Cell.mk ![3,19,163,263] ![3,19,167,313] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x180013e0000e002c2083060c001f60001f0001300007000010418306000fb003df00815000010c1830a000f10000f000030c10306000970185d000010c083060010101ddf0000114082060010f0235f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t913 : (Cell.mk ![3,19,149,263] ![3,19,167,313] ![6,2,1,1] ![false,false,false,false]).safe := primePair 2 8899979640981 (by decide +kernel) t911 t912
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t914 : (Cell.mk ![3,19,149,263] ![3,19,167,313] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t915 : (Cell.mk ![3,19,149,263] ![3,19,167,313] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t914 t913
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t916 : (Cell.mk ![3,19,173,263] ![3,19,193,313] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t917 : (Cell.mk ![3,19,149,263] ![3,19,193,313] ![5,2,1,1] ![false,false,false,false]).safe := primePair 2 13297761910941 (by decide +kernel) t915 t916
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t918 : (Cell.mk ![3,19,149,211] ![3,19,193,313] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 13298563023087 (by decide +kernel) t910 t917
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t919 : (Cell.mk ![3,19,149,317] ![3,19,193,421] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x80001800ab80000801eaf00005001710c0850200089007cd00003000011c101040013300e8f0c1810a0008b012cd1418704001390170f0000108183020009501c8d0c203040015d020cf000010c182060009d0264d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t920 : (Cell.mk ![3,19,149,211] ![3,19,193,421] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 8831004311845 (by decide +kernel) t918 t919
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t921 : (Cell.mk ![3,19,149,211] ![3,19,193,421] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t922 : (Cell.mk ![3,19,149,211] ![3,19,193,421] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t921 t920
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t923 : (Cell.mk ![3,19,149,211] ![3,19,193,421] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t924 : (Cell.mk ![3,19,149,211] ![3,19,193,421] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t923 t922
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t925 : (Cell.mk ![3,19,149,431] ![3,19,193,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t926 : (Cell.mk ![3,19,149,211] ![3,19,193,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 22025942860177 (by decide +kernel) t924 t925
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t927 : (Cell.mk ![3,19,97,211] ![3,19,193,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 4570119929987 (by decide +kernel) t907 t926
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t928 : (Cell.mk ![3,19,97,101] ![3,19,193,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 26423177773247 (by decide +kernel) t790 t927
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t929 : (Cell.mk ![3,19,197,199] ![3,19,0,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x40004c000040001c00014000046020808002fc019740000c00007000211808202000bf0016f000011830104000c1013ff0830602000c50183d000011408304000e501dbf1c2810400115021ff0838502001190263d000030000108203040017b02cff08203040017b0313d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t930 : (Cell.mk ![3,19,97,101] ![3,19,0,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 4467044909237 (by decide +kernel) t928 t929
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t931 : (Cell.mk ![3,19,97,101] ![3,19,0,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t932 : (Cell.mk ![3,19,97,101] ![3,19,0,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t931 t930
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t933 : (Cell.mk ![3,19,47,53] ![3,19,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 8934341476431 (by decide +kernel) t785 t932
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t934 : (Cell.mk ![3,19,47,53] ![3,19,0,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t935 : (Cell.mk ![3,19,47,53] ![3,19,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t934 t933
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t936 : (Cell.mk ![3,19,23,29] ![3,19,43,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x601040c00cf20001e0000b41040c5001994000fc5060418019340003c104300801a0c0387c40c143001bf40497c2080c10018340003c000145020808020840707c20208180007c0817686041830011680007860c2830010e800078a0c48100104800078a0c083001198067f8000286080850013b8093f8e082020017a80b5fd02080800cd40003c502182800c4c0003c70a041000cdc0217c404281000dcc0327c04354704101000bd40003c20208180007c05974506042800ff40d63c1794c1040c080007400036c0c085000d2800078608181000d7802078604281000d1800078214202000c68000780862880c103000d88090784041030000f800068608183000b78000780f7982081810000e800068c0c104000f58123f86140830007480007848608e080820003380007840c0830000b80006860c1010001480007e0004e08206040021a0001e00b4a0000781060c002020001e0080a00a86103020c0020e00d1e083060c001f60001e281040c0021e02e5e382020800266036de0000a182060c002de041de000063030410003d604cdf40000f0604280022c0003c3040c180025c0103c000168604281000448001f806f98a04183000538079f86140830007480a77820c10100008821e6d0000500173002b7081810400043003ff00005e0006a181040c0007a002fe18106080002601e5a0000780013840c0830001a800b7800028604182000098000680001f04183040002b0000f004750c0830400013005bd009f30c083060002f00b3f04103020003b01bdf0c1030200047034bf0418202000110000d1c101040006703d3f0818106000170897de0006a101040c0003e002fe00007d04103020001d0000f0047308082060001f005bf04103020001d00a1d0c10104000250154f0818106000170000d0c182020002901dcf0afb1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t937 : (Cell.mk ![3,19,23,29] ![3,19,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639845 (by decide +kernel) t936 t935
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t938 : (Cell.mk ![3,23,29,31] ![3,31,53,61] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x380002f0003504183040002b0017f007230818106000170000b00ca10c18202000290000d0c18202000290000f0c08304000130000bc0009c005940000c0001c000141060c10000ac019bc0000c30404100009402fb420604180005c040ac3060808000a4051b78001a800b98608082000128015e840c0830000b8037d86080820001280007860c10100014807bf8604182000098000581848c183040002b0000f003f5000030818106000170067bc0009c1060c10000ac0003c016960c18200015800078000280299840c0830000b8000582081810000e808cef00035000030818106000170000b0c10104000250000f04103020001d0000d0c182020002900f7f0818106000170000d0c08304000130000b03cb108082060001f03dfd08082060001f0000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t939 : (Cell.mk ![3,37,41,43] ![3,43,53,61] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x70003500171002b30000100001000070000500001e0006bc00014005c41060c10000ac010bc0000c0000420208180007c0546c000060002e0000a00002083060800056007be0000618202080004a012b600003c000c4005d41060c10000ac0003c01bce820c1820001580007d04183040002b0003f0047300a210c10104000250139de0006a002e3c000d780002800b88021186080820001280005f00005001730c1010400025002bb006f10c10104000250000d0c1820200029018cfa0830608000560001e008e600b621830404000520001e18202080004a0001a101040c0003e01ef7c000140000c30404100009400af43060808000a401bff8001af00005001730c18202000290042fc0009c00017000270016504183040002b002afe0000a083060800056002fe00b67c1060c10000ac0003c011d4016cc20208180007c01bf43060808000a40003c30404100009407fb420208180007c0b22c0efc43060808000a4252343040410000940003f8001af000050017300007000050000308082060001f007ef08082060001f00c2b0c10104000250106f014a1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t940 : (Cell.mk ![3,23,29,31] ![3,43,53,61] ![3,1,1,1] ![false,false,false,false]).safe := primePair 1 4467573391389 (by decide +kernel) t938 t939
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t941 : (Cell.mk ![3,29,37,137] ![3,31,41,199] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x10c182060009d0001f00001000051408306000a7006df0000300001808502000b30000f0040180003800008214083000568014f800008404281000598040f80000806cae0c1030004e8000780200802a28a04183000538034780f69d1408306000a70000f00003005b10818106000170270be0000a0000a005660000e10306040012a00a7e1830214001160001e01b630c1810a0008b0001f000010059500003c0001c10a04180020c005bc0168401b945020c10001fc0003e800188000380000821408300041801ff800008000080002f041820e000710000f00471e00062000020000e083041c000e2007fe00002000020156a2810608000fe0235e043a61810a040011205eff45020c10001fc000fc0000c302140800224016fc027c6060c08002540003c30604280022c0003c000140260f821408300041800078023a8a041820003f80007804f98604281000448059f80d18840c0830000b80dbd86081830004b83acfc000545020c180029c0003c0164f8001982140830005680007840428100059802df804fa8a041830005380007d1408306000a70003f00473015210818106000170000bc1810a0008b0000f00405005430c08502000890000f00ac10818106000170000b0c10306000970104f04103020001d035fd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t942 : (Cell.mk ![3,29,37,211] ![3,31,41,271] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0xc28106000e90000f0c18502000ef0040f008410000586080820006f8000780000e0c0410003040003c0104420c1808003140157c03c945020c1000394041be3060208001820003e000021060c040018a00b3e0000a2810608001ca0163e01ea600002103020c0002e06277c00004005cc000043060c28003c400ffc000070a0418003a40003c010043061408003bc0153c00004050d40000f0404100037c0003c0100420c1808003140003c026178001a820c1010007180007802d88000086080820006f8000780000e0c0410003040003c0104420c1808003140157c000140620c5020c10003940923f80002800018208306000638015f8404106000698037f86080820006f8059f8418301000628000780002800018a041820007280b1f80d38d1408304000e50000f00473005b1081810600017006fb04103020001d0665d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t943 : (Cell.mk ![3,29,37,137] ![3,31,41,271] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 26423177773247 (by decide +kernel) t941 t942
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t944 : (Cell.mk ![3,29,37,137] ![3,31,41,271] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x2e0c1030004e80007802028a0418300053802a780001840c0830000b8057dd0003300007041820e000710000f14083040007f006ff00005000030c085020008900dbfa0000e10306040012a002fe1830214001160001e0000a016674083040007f0000f00415005530c08502000890069f0818106000170174b0c103060009702d7f04103020001d040ed1808202000bf0452f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t945 : (Cell.mk ![3,29,37,137] ![3,31,41,271] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t944 t943
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t946 : (Cell.mk ![3,29,37,557] ![3,29,37,1109] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x10104240085a0001e082120c0084e0001e18202080087e0109e0000a01b8601e024830214008360001e2830214007fa0001f45020c1000fc4000fc0000e880c182001e38001f802398c0c203001e8802df8a0c085001fe807d7809f0d1c18304003a90000f0047308205080038f0000f009f128101040036d0000f0c10706003b300f7f0000100005c0009c208081800bbc005bc016940000c704101000bd4020bc60a1c1000c04031bf840c202001718001f86101030016e8000780002804f988081830016b8000786102840015e80007880818400173809df814488a101820015080007e000430000300001002970428602002690000fe0850c04004d20007e008e2000022860208004ca0001e00006000021010a18004d602e5e301060c0050e036de0000383020c004a20001e1030604004ae0081e0108601302181060c004960001e00003418106002330000f000030c083060022d0000f009910c283020023900adf18082060025f01f5f000011420304002a1045bf049f51408202003350794f0000300001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t947 : (Cell.mk ![3,29,37,1117] ![3,29,37,0] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x280003800018000280001802988000280000800038000180000d0003100177002b3a0006e0000600562106080c0094600fde00002000020000b830a10009160001e2030614009260081e010830001700003000010c185080048b003df00001101830a004930095f0000100ed518203060049d0199f000030c10608004a903baf000018a102810023f8000780000802caf000331408b06004630000f005b1006f51028116004690083fe08b060c008ba0007e008e2281160c008c600b7e000020000a205022c008d2018fe021670c184060044f0000f0000100595006d32c18308004550081fc20306004490000f0c184060044f0040f00845000032c183080045500acf00f010c2840a00481041cf000011430302004cd0886f24203060055108caf300820600679090ef000010000520203040089b097af0000300001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t948 : (Cell.mk ![3,29,37,557] ![3,29,37,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 17696074761285 (by decide +kernel) t946 t947
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t949 : (Cell.mk ![3,31,37,557] ![3,31,37,0] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t950 : (Cell.mk ![3,29,37,557] ![3,31,37,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 1 8899446964247 (by decide +kernel) t948 t949
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t951 : (Cell.mk ![3,29,41,557] ![3,31,41,0] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t952 : (Cell.mk ![3,29,37,557] ![3,31,41,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 2 4467573391389 (by decide +kernel) t950 t951
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t953 : (Cell.mk ![3,29,37,277] ![3,31,41,547] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x70000504103020010d0000f005b3006f10818106001070000fe0006a00006103020c0020e0057e00de2281040c0021e0295e000020000a1070a0400232036de2830e080027203f5e000060000228404100030a04cde103020c0002e0555741041c280046c0003f8000282083850008d800bf802d9840410700092805b7807d08e08082000998087780000d04103020010d0000f004730818106001070000f14082060010f009ff00e3108385020011900f7f000050000314187040013902c9f000011420208001850321fe1040c080039e0007e008e62020818003a600b7e3030410003d6013fe01c6220604040039a0001e0276b00017e000621040c080039e0001f040c080039e0001e008020188a000022020818003a601d9e000023030410003d60289e000030406080036e0001e0080a082080c0037600a9e3020208003920131e01b82203040c003620001e0000220604040039a0291e0000a06787f00035081810a001a50000f005b30c10302001af006ff0c08502001a30000f1018206001b100f9f1030202001cd013df000050000301a91e0006a1040608002f60001e202080c002fe00b7e203040c002ea0001e183080c002c20001e024e30c1010a001510000f0000110182020015b0059f0c1840600161009df0000100f55820e14002360001e101041c0024a007fe3820208002660107e018e21070a04002320001e023ea2830e08002720267e07767780019861c1010009b800078e080820009980007841c2810008c800078071a8a0c3820009c807bff000351c28104001150017f14082060010f0000f083850200119009ff0000514187040013900f7f013b3028d11420208001850670f0818106000170d10b04103020001d10b9d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t954 : (Cell.mk ![3,29,37,277] ![3,31,41,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 22095729787401 (by decide +kernel) t953 t952
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t955 : (Cell.mk ![3,29,37,277] ![3,31,41,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t956 : (Cell.mk ![3,29,37,277] ![3,31,41,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t955 t954
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t957 : (Cell.mk ![3,29,37,137] ![3,31,41,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 13229310869761 (by decide +kernel) t945 t956
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t958 : (Cell.mk ![3,29,31,137] ![3,29,31,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x192143030026780017820c1010027e802378000182181010028a804f7f01830a004930000f18203060049d0041f008530c10608004a90099f0c2840a004810000f1430302004cd0123f2420306005510249f300820600679028df20203040089b02d1f0315500003a08502140081e0007e1810a0400832008fe2810a0c008120001e0000a48302140083601c7f408304003f10000f004151818406003d10000f141810a003fd0099f0c10706003b30000f1408202003350000f0000502a0310183040044502b4fc10404001e70000f101040c001d30000f1818208001eb0084f1030202001cd0000f010c5012031420208001850000f1418902002090178f07f110c08306001010000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t959 : (Cell.mk ![3,29,31,137] ![3,31,41,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 8899446964247 (by decide +kernel) t958 t957
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t960 : (Cell.mk ![3,23,29,137] ![3,23,41,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x103050c006fd0000f202060a007090041f000051c4040c007130099f14082020074f00ddfa189060c00da60001e183081400d760001e3050c0400df60117e581100400f1603e1e601040c00cf20001e0000a4040608011360519fc10104003550000f28101040036d0041f0c10706003b30085f00c951408202003350000f1018304004450121f0435304103020001d0000d1418902002090000f04d110c08306001010000f0818106000170000d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t961 : (Cell.mk ![3,23,29,137] ![3,31,41,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 1 13229308772371 (by decide +kernel) t960 t959
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t962 : (Cell.mk ![3,23,29,137] ![3,31,41,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x3000270016500003e0006a0820c180018e0001e00b661010418001a600dfe1820208001be01e3e1060c040018a0001e0000a2810608001ca031be0000608206040003a03cbb45020c10001fc000fc302140800224011fc0000c3040c180025c027ff82080850005a8001f8023984042810005980007804fa8a04183000538000780001e0c085000458000780002d020c10001fc0003c010543021408002240157c03b4c3040c180025c0407c1040c0800074094346020808002fc0ddfc3020c18004041793f1c104120244d0000f0c0820e0246b0046f1048502024410000f1c18b060247f00cef00003c08610023350000f1028302023510040f2008206023290000f186040a0235900c8f010c32008606024050120f182870602513028af18281060274d02cef205020202ba30312f1450206034630356f000030c08502045f503aefe00830c0148d0000f30101040146b0000f10107060141b0000f1c18310014a100caf2008502013910000f4028404015c10152f01963141810a01a2301aaf1828404022e101f0f24183040115f0000f20203040089b0000f06ae51018304004450000f830308003d70000f0c10606003df0040f1408304003f10084f00c851818406003d10000f141810a003fd0120f0c10706003b30000f1408202003350000f000051018304004450200f024430c08304000130000d820208001df0000f0c10404001e70040f101040c001d30000f1818208001eb00c8f1030202001cd0000f015051420208001850000f01a830c08304000130000d1418902002090200f0c08306001010000f0818106000170c2ad0c08304000131296b (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t963 : (Cell.mk ![3,23,29,137] ![3,31,41,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t962 t961
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t964 : (Cell.mk ![3,23,29,67] ![3,31,41,131] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x41c101000358000780200802a280341e0000e1070404000d60001e00b4a0000601042103020c0002e000163820208000ce0001e08206040003a0001b80013841c10100035800078000280001840c0830000b80415d0003300177041040600053002bf080820800059006ff000050000304101040006100dbfb010410000b20001e0080a0820208000c200a9e01366103020c0002e015f63820208000ce0425f40000c20604180005c0002e020808001940003c010140150c1040410001840003c20604180005c0002c70404100019c03c3c1040c0800074063f413bc680001d0c10302000470000f00473101820600049005bf0818106000170000b04103020001d0000d013e10818104000430000f08203040004f0196f0818106000170000d0c08304000130000be0820604000760007e008ea000074000cc2060418000d4005fc20604180005c032ac3020818000f4043bc1040c0800074054b420604100010c065bc2080c100013c076be020808001940003c010141040410001840003e80003840410100032800bf80002d0410104000610003f00b631c10104000670162fe0006a002e6203040c000920001e1030208000860001e10406080009e0167e103020c0002e053bbd000370808202000650000f00005808208000590000f004050410104000610054f010731c1010400067011bf04103020001d0000d08203040004f0000f0818106000170000d0c0830400013022db07701 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t965 : (Cell.mk ![3,23,29,67] ![3,31,41,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 13264742252653 (by decide +kernel) t964 t963
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t966 : (Cell.mk ![3,29,43,67] ![3,31,53,97] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x1c0000400014000078001a800b88608181000238015f8000180000880c10300024806b7f000310000500001003f3e000060000a000060000e0000a0000600f638206040008e0001e0080600a82203040c0009200d1e103020c0002e031d600003c00004005d780002800b8802b1d0000300171e0000a18206040008e0001e00b6600de2203040c000920107e18202080004a0001a103020c0002e0001743040c080011c0003f80002860818100023800bf802d9880c10300024805b7860808200012807d6f000350c10302000470000fa18206040008e0007e008e6203040c00092016df4000cc4060818001240003c304041000094016f420604180005c0666c0c6c43060808000a4144f60000e002abc00014005c40150f800028000180158840c0830000b80005f00005e0006a082060400076002fe00e46103020c0006a0001e01942103020c0002e00016181040c0007a0245f840c0830001a80007840c0830000b8023586041030001e8045780670e080820001280006840c0830000b80005f04103020003b0003f00005005b30818106000350000f0c10104000250000d0818106000170000b0c082060003d013bf020310c18202000290217d081810400043058ef (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t967 : (Cell.mk ![3,29,43,101] ![3,31,53,131] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x50000300177002b1080820200065003ff000050000180009e000420000e0000200a6a000030410180014c0003c00fd4014c4202082000164019fc104041000184049bc0000c0000420604180005c08f6c70404100019c0a07c000060e0808001ac0003c0100401516800188000380000841c10100035801ff80000800028055980000860808200012809dec20e0808001ac0007c000140000401b4c000060e0808001ac0003c010140150c01a0430404100009401f3420604180005c0556f0000100167000010808202000650000f000050000100003c000840059c0000400f9680018f0410406000530000f00475005b1080820800059006ffa00062000020056e00002082080c000a600a7e0000a000021010410000b2017fe020660820208000c20467e00003c2020808001940003c011c4016d401bcc1040410001840003fb0410180014c0003c00fd4202082000164014fc0268c10404100018402bbc03d04304041000094073f78404101000328001f80002d0808208000590000f0410104000610047f00e6300fa10c10104000250000d0818106000170152b1c101040006706f2fb80013800b284041040002c8000782080820003080377f0410406000530003f00005080820800059005bf041010400061009ff00e330c101040002501acd08181060001701f0b1c10104000670234f027810c18202000290cdad (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t968 : (Cell.mk ![3,29,43,67] ![3,31,53,131] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 8934341476431 (by decide +kernel) t966 t967
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t969 : (Cell.mk ![3,23,43,67] ![3,23,53,131] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t970 : (Cell.mk ![3,23,43,67] ![3,31,53,131] ![4,1,1,1] ![false,false,false,false]).safe := primePair 1 13229308772371 (by decide +kernel) t969 t968
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t971 : (Cell.mk ![3,23,43,67] ![3,31,53,131] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x5000070410406000530017f00005080820800059006ff04101040006100b3f00f730c1010400025010bd1c1010400067014ff0c18202000290193da203040c000920001f43040c080011c000fc406081800124011fc022ce880c103000248000780239860808200012802de860c1010001480c2ed00003818106000350000f004030c082060003d0054f0c18202000290000d08181040004300f3f08203040004f0300f0c0830400013051bb (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t972 : (Cell.mk ![3,23,43,67] ![3,31,53,131] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t971 t970
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t973 : (Cell.mk ![3,23,43,277] ![3,23,47,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x700033041830a002230000fe00006083061400446002fe00b6a1830a0c0043a0001e00006181060c0045a0245e18506040047202cde301040c004be0355e0000a2840608005420405e28104040066a048de20306080088a0515e00007940c106005fd800179a200850061280237880c3020063980457e18202005ee800078c10107005e78000780421841c104005e1800078a04701005cc800078c14203005ab800078c0c304005f080b2780001f840c0c013120001e107060c012d60001e383040c0124a0001e0190648d040c0134601b9e1810c140159e0245e3020c0401a0207e1e4830608022be0869e08f0a4040608011360001e20306080088a0001fc000d43061418008ec005fc3020c180092c016fc30a0c08008e40003c60208180097c038fc000145080c1000a8404efc502080800cd405ffc4060c1001114070fc081cc3040410000941cbf7120430007f40003c0100c9021818007dc0003c6060820007ac0003c000170c08502001a30000f1018206001b10046f008a51030202001cd009ef1420208001850000f00003b018206001b10000f004151030202001cd0055f1420208001850000f00e030c101040002500f4d1418902002090362f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t974 : (Cell.mk ![3,23,43,277] ![3,23,47,0] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x6020c10240dc0003c30c04302405c0003c5061c2823fbc0003c610041023ecc0003c4060c4823cb40003d6061450238040003cd041808241040657c7100c202525c0767db060c60274f40877ca0a18202bbd40987cb080c10348340a97cb0604104606c0ba7c0cb4460c041822fdc0003c3021408117d40003c00007c0820c01e3d0000f101030801df90000f140830401d710000f3c1820601c450000f181831801e71010ef141810a01a230000f019611828404022e101aaf24183040115f0000f060f5c0818300474800078e0c103004928020f9234103004d18042f8604305005678064f8c08301006808086f920c182008af80a8f80caa80d4890101820044d80007d000070c20306004490017f0c184060044f005bf000052c183080045500b3f0c2840a0048100f7f1430302004cd013bf242030600551017ff30082060067901c3f0000520203040089b021bf025f1c18202004430000f004050c101040043f0000f241810a0041b0000f141810a003fd0000f0c10706003b30000f00005818308002cf0000f0c1840a002c50000f1010306002d70084f0c20508002bd0000f1010308002e7010cf015051420304002a10000f14082020033501a8f036411018304004450378f0e5330c10104000250000d1418902002090000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t975 : (Cell.mk ![3,23,43,277] ![3,23,47,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t973 t974
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t976 : (Cell.mk ![3,23,53,26891] ![3,23,53,31357] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0x782030a0700f0000f2c186080701f0041f0000524303020704f0099fb81030606faf0000f0c1860606f9d0000f00855181030206fcb0099f101851206ffd00e0f2018a040708d0201f043050206f830000f241071006d3f0000f02cd30c58c0e0718702e1f03271840c50903c568000f80229e00006002ce10314240f15a0055e0000601043c000cc005c431424301e28400afc00004a1218281e25c0003c0000450214181e2140003c0000c000044040c501e2fc08dbc50214181e55c09ebc00006c20506078250000f00001102831e078070000f000013c38304077ef0000f00f23f0e0c101dfbc0003c0000c0158662048103bae8000780219802b88a1818303bd68035f8c1030203b8e80007d0312080ecde0001e482060c0ecc60001e18716040ec7a0001e0000658a06240ece601bde3040c080ee3a0245e02cc218b08140f05607bbe0000382030a075eb0000f1820b02075b90000f0085308183060758b0000f3030a06074e10000f012114430106073df0000fc143010390b800078a1808303908800078c0c187038f08000780001921030503912806ef8a04281039658090fa218083039ef80b2f80d488c2430403afd819b780001d8c0e080e3060001e60704340e2d20001e3821a0c0e2c60001e019467890c200e20a0001e40314080e11a0001e0860a040df060001e035424820e200da7e0001f281030806ca10000f0000180c1030364880007860818103647800078042886101820364b804cf82181830363b8000780000a0085020365780c7780000d0040c081b0a40007fc18c0806ac10000f3c4010406a8d0000f008614840902069e30000f181821206b1100def00001241071006d3f0361f03a530c58c0e0718705bbf0000110a85 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t977 : (Cell.mk ![3,23,53,31379] ![3,23,53,35851] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0xc18106085cd0000f004010c08316085b70000f000011418302085d300acf00001e0c1808215b40003c01084b0e08082168c015bc00014000045020838217ac071bc90a10482198c082bc0000608f820428480007801f8847c1090427b80007800008c0411f042868055f800008a0c301042a78081f80000df042418213c40007c0681400007821858f04257800078023a860430b04266802df8c2c7830425480007963c18a0424a800079e0c50204248800078000280bf8920c0860427180c9ff0848406084410003f24203060843b0000f0c18b02084230000f2008606083ff0000f01135012710c08512083b90000f241090808447017ff00001183010a085630576f142090a08785081cf000010874380e082020bc40003c2080c4020c2c010bc704104820b7c0003c00017820618104de0001e787040c104f60083e1860e241049e0001e0192a284043c1052601bbe3010c0c1043e0001e048624820c101020a0001e0000380830a07dad0000f0c2871007d8f0000f2008b0207d750000f0000580c10103e9c80007862c08903e8480007920c30503e76800078064a860c20303e9f806ef941430103ede80ff7b22020503e408000781430861830c03f5d814d782c6984180850419a82d0fe1828403e7280007800018c1420503e6d800078a1028303e6a80007920c30503e76806e78000280001860c20303e9f80a47941430103ede80c67e2870a040f8ce0005e385023c0f8920001e2050e140f8d20115e2811e240f86e0001e0224b1e24181f0c40003c00014f120c581f06c0003c5023c481f0dc025fc0001403bcec30a0407baf0000f00425005632c0890a07bfd006af0c40a0607b710000f644040a07c81031bf0c3061807ebb052ff00003083010a083350587f05cb100005 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t978 : (Cell.mk ![3,23,53,26891] ![3,23,53,35851] ![10,3,2,1] ![false,false,false,false]).safe := primePair 3 48722652199519 (by decide +kernel) t976 t977
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t979 : (Cell.mk ![3,23,53,26891] ![3,23,53,35851] ![9,3,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t980 : (Cell.mk ![3,23,53,26891] ![3,23,53,35851] ![9,3,2,1] ![false,false,false,false]).safe := powerPair 0 t979 t978
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t981 : (Cell.mk ![3,23,53,17929] ![3,23,53,26881] ![9,3,2,1] ![false,false,false,false]).safe := unpacked 0x28286060673f0000f3c1890c067c10042f241040c066b90000f00ca110106060648d0000f01223c412082019b14000bc508241019b34011bc70a104819b44022bc0000c4060c4019c0c038bca0a181819cfc049bcf06243019f0405abfa2418703326800078c144830332d8020f920c3830332380007806498a0430503339806ef860c18503318800078c18202032d08000792082060335c80d5f880830303246800078000181fa8829fae1430302ef5800078a1818702eee80007861c18202ee9800078c0c20602ed6800079c1818102eb2800078c1840302e6b80007860c28602ef880ca780ec1961860702dd18000781180812229c1030903008812c7f0003500003186070c05b970000f303861005b870000f000050000380e247016d2c0003c712380816d240003c02197891c040b6920001e0000a00aa63080e240b6ce0207f20c18302d8c8000780212802b18a1c10102d7d800079c0430902d9580577982418102d5080007920c40702cbd8000780001961860702dd181d87800029c10309030088204782260c850c180a9220001e0000b4f040428151840003c6023c10151b4011fc70c2428152a40387c5080c10150dc0003c40a0448154f405a7c06b4cf06105814bfc0003f200861204ee90000f342890804f250046f440851404fbb008af180850e050d500cef000033c18416052ff0126f016a5f808202049df0000f0c3861c049e70042f1878514049970000f202030c0492b0000f1850206048130000f015231c1890404a410166f01ac5183010404eaf01c0f05871181850c05761059bf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t982 : (Cell.mk ![3,23,53,17929] ![3,23,53,35851] ![9,3,2,1] ![false,false,false,false]).safe := primePair 3 22026741901549 (by decide +kernel) t981 t980
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t983 : (Cell.mk ![3,23,53,17929] ![3,23,53,35851] ![8,3,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t984 : (Cell.mk ![3,23,53,17929] ![3,23,53,35851] ![8,3,2,1] ![false,false,false,false]).safe := powerPair 0 t983 t982
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t985 : (Cell.mk ![3,23,53,38083] ![3,23,53,38629] ![12,4,3,1] ![false,false,false,false]).safe := unpacked 0x1240830a096c10000fc28c02096a70000f240830a096c10040f008411460106096a10000f00001a94020c12c6a0001e008621820e5412cca00afe03a0a03c86a01060812c620001f072a5012c7a0001e00006395280412c760001ea94020c12c6a0001e1820e5412cca01b9e0240b5280418258d40003c3041ca825994010fc00014026ce80019a80418204b18800bf811f0c0418204ad680007820c10704acf80007920808304ad880427841c10604ac780007861030b04aaf8000780a8280b21920820304a938000780de0942410104adb80e87d0c78710094a50000f004733c388060949f0000f3c18f0e094b5009ff0000500003241040609527010bf2848202095b7014ff01931 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t986 : (Cell.mk ![3,23,53,38639] ![3,23,53,39181] ![12,4,3,1] ![false,false,false,false]).safe := unpacked 0x1c000d4005c42022410261ac0003c01bcf822410d04c288000780002840448204c35802df804f980598920868804c2080007e4821a20130820005e008c3c00014005ccd100c30260bc0003c01bc421a2018260ec020fc0000780002862828104c0480007800018c0c50504c058037f941408204c0280007807b8900c30304c148085f8000280001a00808904c37821d780000c0000c0001c0000400004306143025edc0003c0000c0000780018800008a1818604bd28000780379f143030c097a50000fe286061812f4a0007e008e6014421850c0c12f620273e00002483061412f86049de0000386121812f0e0001e000063090c1012efe0001e01302486082012ede0001e000023030c2412f260209e07dcb18486080977f0001f00001e0006a208120412eb60001e304102412eba00b7e013e2486082012ede0167e000023030c2412f2602c9e0000a037878001380001920428404ba4800078a1018504b9c8000780590880c40304b878000780852d0c28104097330003f1018502097370047f14082080972b0000f142030a0973900cff0113110188060970f0000fe000020000200002305120412da2007fe4010c1412dca0107e00002088021812dde01b7e00002203100c12e1e0267e02eea05ec6409021412ea20851f80003821420304ba1800078000280001920428404ba480417d000331018502097370000f14082080972b0000f142030a09739009ff10188060970f0000f0000500003204810a097510215f025911c30906097d30cabf00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t987 : (Cell.mk ![3,23,53,38083] ![3,23,53,39181] ![12,4,3,1] ![false,false,false,false]).safe := primePair 3 22299744966347 (by decide +kernel) t985 t986
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t988 : (Cell.mk ![3,23,53,39191] ![3,23,53,40289] ![12,4,3,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t989 : (Cell.mk ![3,23,53,38083] ![3,23,53,40289] ![12,4,3,1] ![false,false,false,false]).safe := primePair 3 22299742869749 (by decide +kernel) t987 t988
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t990 : (Cell.mk ![3,23,53,38083] ![3,23,53,40289] ![11,4,3,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t991 : (Cell.mk ![3,23,53,38083] ![3,23,53,40289] ![11,4,3,1] ![false,false,false,false]).safe := powerPair 0 t990 t989
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t992 : (Cell.mk ![3,23,53,35863] ![3,23,53,38069] ![11,4,3,1] ![false,false,false,false]).safe := unpacked 0x280001d08142024fbc0003c508142024f740003c406204824ed40003c000140374d60a102824fdc03c7fc483020933b0000f004250056338184060930b0000f18401220937300aef023e118182060927d0000f3410602090410000fa185141411bee0001e0000628a0a0411bea0001e505022c11bbe0001e583061011b960001e0000a0000704821a08d410000f00413182090408d5b0055f183041208d5f0099f2410d0a08d370000f01215d0a1c182348c0003c9043428234dc010bc000140268c60a1830235e4078fe81010408ca70000f080820808c9f0000f305020208cab0086f00ca500de3141840608c7b0000f2c0850e08cf30136f581851408e0104f0f3410602090410534f05781 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t993 : (Cell.mk ![3,23,53,35863] ![3,23,53,40289] ![11,4,3,1] ![false,false,false,false]).safe := primePair 3 31062017217687 (by decide +kernel) t992 t991
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t994 : (Cell.mk ![3,23,53,35863] ![3,23,53,40289] ![11,3,3,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t995 : (Cell.mk ![3,23,53,35863] ![3,23,53,40289] ![11,3,3,1] ![false,false,false,false]).safe := powerPair 1 t994 t993
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t996 : (Cell.mk ![3,23,53,40343] ![3,23,53,44819] ![11,3,3,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t997 : (Cell.mk ![3,23,53,35863] ![3,23,53,44819] ![11,3,3,1] ![false,false,false,false]).safe := primePair 3 118851165527357 (by decide +kernel) t995 t996
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t998 : (Cell.mk ![3,23,53,35863] ![3,23,53,44819] ![10,3,3,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t999 : (Cell.mk ![3,23,53,35863] ![3,23,53,44819] ![10,3,3,1] ![false,false,false,false]).safe := powerPair 0 t998 t997
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1000 : (Cell.mk ![3,23,53,35863] ![3,23,53,44819] ![10,3,2,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1001 : (Cell.mk ![3,23,53,35863] ![3,23,53,44819] ![10,3,2,1] ![false,false,false,false]).safe := powerPair 2 t1000 t999
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1002 : (Cell.mk ![3,23,53,44839] ![3,23,53,53791] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1003 : (Cell.mk ![3,23,53,35863] ![3,23,53,53791] ![10,3,2,1] ![false,false,false,false]).safe := primePair 3 44153882849013 (by decide +kernel) t1001 t1002
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1004 : (Cell.mk ![3,23,53,53813] ![3,23,53,71719] ![10,3,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1005 : (Cell.mk ![3,23,53,35863] ![3,23,53,71719] ![10,3,2,1] ![false,false,false,false]).safe := primePair 3 48516760130061 (by decide +kernel) t1003 t1004
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1006 : (Cell.mk ![3,23,53,35863] ![3,23,53,71719] ![9,3,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1007 : (Cell.mk ![3,23,53,35863] ![3,23,53,71719] ![9,3,2,1] ![false,false,false,false]).safe := powerPair 0 t1006 t1005
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1008 : (Cell.mk ![3,23,53,71741] ![3,23,53,0] ![9,3,2,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1009 : (Cell.mk ![3,23,53,35863] ![3,23,53,0] ![9,3,2,1] ![false,false,false,false]).safe := primePair 3 48481863538715 (by decide +kernel) t1007 t1008
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1010 : (Cell.mk ![3,23,53,35863] ![3,23,53,0] ![8,3,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1011 : (Cell.mk ![3,23,53,35863] ![3,23,53,0] ![8,3,2,1] ![false,false,false,false]).safe := powerPair 0 t1010 t1009
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1012 : (Cell.mk ![3,23,53,17929] ![3,23,53,0] ![8,3,2,1] ![false,false,false,false]).safe := primePair 3 26594712259575 (by decide +kernel) t984 t1011
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1013 : (Cell.mk ![3,23,53,17929] ![3,23,53,0] ![8,2,2,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1014 : (Cell.mk ![3,23,53,17929] ![3,23,53,0] ![8,2,2,1] ![false,false,false,false]).safe := powerPair 1 t1013 t1012
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1015 : (Cell.mk ![3,23,53,8963] ![3,23,53,17923] ![8,2,2,1] ![false,false,false,false]).safe := unpacked 0x1e0c182019748000780002802a9e08601019678000780202802a1860c10c01968803479e1c18301976808af863c3830197980acf980410101964800078808202019ad80f0f80001f1018304030c70003f000050c20306030cb005bfa203100c061460001e18304100617e008fe3050610061ae0255e4030e08061220001e3030610062320365e03ec69060c0c0642e0415e0000b0a061405d860001e008065030a0405d820001e682140c05d9a0131e185021405d6e0001e383061405cde0001e00006583020805e0a02f1e0378b610403016748000794081840169d80217804318c085020165980007806f2a218301016e280797862c304017fc818379028101015d180007841488a2810301a31841efc0001c0000421420080905c00a7c00004000140000680018942008601205800bf8a0410a01214808278000088242810122080ae7800008e0c5830123f80da780000d181820c023e30000f0c30304023ef0047f008b10c10606023dd0000f181030e023b10000fc30c08023630000f0040524186180236b0054f0c4830c023830098f181030e023b100dcf01201186040a023590000f0000120086060240502b3f000051828706025130517f0000118281060274d056ff205020202ba305b3f00001145020603463060bf064f3 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1016 : (Cell.mk ![3,23,53,8963] ![3,23,53,0] ![8,2,2,1] ![false,false,false,false]).safe := primePair 3 13229843564021 (by decide +kernel) t1015 t1014
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1017 : (Cell.mk ![3,23,53,8963] ![3,23,53,0] ![7,2,2,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1018 : (Cell.mk ![3,23,53,8963] ![3,23,53,0] ![7,2,2,1] ![false,false,false,false]).safe := powerPair 0 t1017 t1016
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1019 : (Cell.mk ![3,23,53,4481] ![3,23,53,8951] ![7,2,2,1] ![false,false,false,false]).safe := unpacked 0x850212022390000f004051810a040224b0054f2810908022310000f1018304022210000f04302140224f0120f01641e0006200002186060c044060057e0000218206180441e0107e0000383080c043ea0001e008022030410043d20001e000023030610043f60159e2030608044420397e0000208604280449e0447e0000204f6b01028a010af800078e14088010c280217804309408085010a78000780000807928808203010eb80837e061c10081940003ca0608080809c0003c021440265430a101007e640003cf021420082c403c7f80002960c08800f9c800bff0440f0c01f0f0003f00475207860201f0d0000f0c0881e01f1b009ff1c5830201f49013ef3c3010c01f010000f000050c2840401f9901daf3c08508020b1021ef02621e3820c0403b4a0007e106020c03b3e0001e083060803b2a0001e487041803b4e019fe202061003bf20227e02aea281060803ae20001e035e2783040c0388a0001e303063003ce2040fe0000216b674502182806214000fc30a04300623c011fc4060c180629c022fc3020c280631c033fc10c1418061fc0003c00014b063020063d405aff040c2005e340003c206104805dec0003c706081805e540213c502141805ee40323c04314412085005d8c0003c802140805bac0003c50c102805fd406a3c0e6c500a1010057040003c0fccc50604280688c101ffe0006a101120802ace002fe302022402ad600b7e089040402aca0001e01c66682060402b1e01efe0000bc206101805444000fc0000c3080c180542c0003c4060c18054140003c1040c200545c038fc0000f0c7820e014d50002f018152c181040153d0195f1c18310014a10000f2008502013910000f4028404015c103b2f00003141810a01a23040af044e1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1020 : (Cell.mk ![3,23,53,4481] ![3,23,53,0] ![7,2,2,1] ![false,false,false,false]).safe := primePair 3 26561155703521 (by decide +kernel) t1019 t1018
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1021 : (Cell.mk ![3,23,53,4481] ![3,23,53,0] ![7,2,1,1] ![false,false,true,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1022 : (Cell.mk ![3,23,53,4481] ![3,23,53,0] ![7,2,1,1] ![false,false,false,false]).safe := powerPair 2 t1021 t1020
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1023 : (Cell.mk ![3,23,53,2237] ![3,23,53,4463] ![7,2,1,1] ![false,false,false,false]).safe := unpacked 0x28e140890076d8001fd83061001d0e0001e0084a202061c01cba0001e281062c01d360135e184060801c3a0001e182121001e5202d3e035a6038223020c0401a020001f104010c00a130000f000010000386160c013ee0001e007e20000200ce64010c2c013fa00f7e0000210410040143e0281e00003960c083004f78000780230820c104004f180007800008c2c181004fa805978a1c3020051c814778000080001e6820610013360001e1840c0c013120001e01142107060c012d60001e383040c0124a0001f80013821810300477800078000196043020047a80377862c0860047c80597f0818308008e10003f0c18404008dd0000f008b30c20202008db0000f0440404008bf0000f1810306008e90127f1c18206009250261f02a51000032468206009a303f3f0c0860a00acf0731f00001181060200d010789f07cd5 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1024 : (Cell.mk ![3,23,53,2237] ![3,23,53,0] ![7,2,1,1] ![false,false,false,false]).safe := primePair 3 39686307320159 (by decide +kernel) t1023 t1022
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1025 : (Cell.mk ![3,23,53,2237] ![3,23,53,0] ![6,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1026 : (Cell.mk ![3,23,53,2237] ![3,23,53,0] ![6,2,1,1] ![false,false,false,false]).safe := powerPair 0 t1025 t1024
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1027 : (Cell.mk ![3,23,53,1117] ![3,23,53,2221] ![6,2,1,1] ![false,false,false,false]).safe := unpacked 0x1c000c40000450208180214c0003c1040c08021440003e20086004198000786044010041f801ff8208181004288041f80638900430500414800078000088140820042c80f3780000e06143801fdc0003c30a1c2801fb40003c02144502141801f6c0003c0000450208080208403c7c0dcce008906007730000f241830c007610000f14082020074f0000f00ca11828602006fb0000f012232c088020078b0136fc0009c1040c3801cdc005bc202081801d14016bc0000f0818710007270002f1c4040c007130000f14082020074f013cf1828602006fb0000f000032c088020078b01d8f021c107315c08304006490000f2828302006530040f0c107040062b0000f00c83182060c005db0000f012012420306005510000f01785300820600679018cfa00066002ee000063030a1c00fee007fe0000b438502007eb0000f004131c2810a007e10000fc70a042801f84000bc0119430a1c2801fb403cff8214184003e98001f8a0c202003e780007804598610101003e6800078071a8404103003e1800078a04283003ed809df8a041010041081a6f80001d2418306006cd0003f0c48306006d30047f0c1840a006bb0000f1828602006fb00cff011332c088020078b0127f00005c30614200122c000bc4060c280124c011bc6080c1801274022bc3041820012a4033bc0000f0c2840a004810002f1430302004cd016cf24203060055101b0f01f453008206006790208f07701 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1028 : (Cell.mk ![3,23,53,1117] ![3,23,53,0] ![6,2,1,1] ![false,false,false,false]).safe := primePair 3 35322620545179 (by decide +kernel) t1027 t1026
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1029 : (Cell.mk ![3,23,53,1117] ![3,23,53,0] ![5,2,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1030 : (Cell.mk ![3,23,53,1117] ![3,23,53,0] ![5,2,1,1] ![false,false,false,false]).safe := powerPair 0 t1029 t1028
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1031 : (Cell.mk ![3,23,53,557] ![3,23,53,1109] ![5,2,1,1] ![false,false,false,false]).safe := unpacked 0x120c0850020d80007802118a0c085001fe800078608383001d980007806f2807908a041010019a80007d08142000aac0003c0000c308142000af40157c4040c2000b9c0267c000168418083001468001f8608301001498023f804598c0418300143800078c041030012f80007f00033041830a002230017f0c185060021d0000f000030c083060022d00b3f0c283020023900f7f18082060025f013bf017f51420304002a102baf14082020033503eff04331 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1032 : (Cell.mk ![3,23,53,557] ![3,23,53,0] ![5,2,1,1] ![false,false,false,false]).safe := primePair 3 17696074761285 (by decide +kernel) t1031 t1030
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1033 : (Cell.mk ![3,23,53,557] ![3,23,53,0] ![5,1,1,1] ![false,true,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1034 : (Cell.mk ![3,23,53,557] ![3,23,53,0] ![5,1,1,1] ![false,false,false,false]).safe := powerPair 1 t1033 t1032
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1035 : (Cell.mk ![3,23,53,277] ![3,23,53,547] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0xc4810c001fd0000f004032408606001f70000f1818208001eb0000f00dc51030202001cd0000f013411420208001850000fe000020000a0860608003e60057e00002000024810c0c003ee012fe00003820808003ce0001e008022020818003a60001e000023030410003d60159e0000a000030000100157e0000e002e20000210302140034a00d1e18206040035e0159e00002000031408508001910000f000010c08502001a30059f1018206001b101b5f01f95e0000a08508080031a0001e2810a100032200b7e1810a0400346013fe203040c0036201c7e0000a0276220604040039a06b9e000036030404002b60001e0082a183080c002c200abe013822830e08002720001fc28104001150000f14082060010f0000f000050838502001190099f14187040013900ddf012111420208001850229f08283 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1036 : (Cell.mk ![3,23,53,277] ![3,23,53,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 22095729787401 (by decide +kernel) t1035 t1034
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1037 : (Cell.mk ![3,23,53,277] ![3,23,53,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1038 : (Cell.mk ![3,23,53,277] ![3,23,53,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1037 t1036
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1039 : (Cell.mk ![3,23,43,277] ![3,23,53,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 13297757716521 (by decide +kernel) t975 t1038
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1040 : (Cell.mk ![3,23,43,137] ![3,23,53,271] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x60004a0000e0830404001c60001e000061820208001be0001e0000b830104000c10000f004150830602000c50055f1408304000e50173f00003e060c08002540003c00016860c085000458001f86042810004480007806f986081830004b8079f8c041010005f809cf81a40d1408304000e50000f004730c10104000250000d1808202000bf0000f00e310c182020002900f7d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1041 : (Cell.mk ![3,23,43,137] ![3,23,53,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 13229310869761 (by decide +kernel) t1040 t1039
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1042 : (Cell.mk ![3,29,43,137] ![3,31,53,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x700003001711830104000c1002bf00001000050830602000c50097f1408304000e500dbf00003000010c10104000250147d081810600017018bba0000e0000740001c005cc1040428002d400afc2021408002cc0003c037860002e002a7c0000c005c410a0418002b40003c000042021408002cc02b3c000040411780001820c18200051800bf860c1030004e80007804f88059a8a04183000538063fd000310000700001000010c182060009d0053f00001000051408306000a700bff01033000010c10104000250440d0818106000170484bc0009c1060838001c4005bc01684000145020c10001fc020bc0000c302140800224036bc0000430404100009404cb60000a0000200526007af80003800b082140830004180007e0000e085020c00106002de00b420000a0000380013820c1070003880007802d080372d0003114083040007f0099f000030c08502000890246f00001c1810a0008b0000f00401e00062000021830214001160057e000020106a01d670001514083040007f0000f005930c0850200089006dfc000940059e80003800b9840c1810004a80007860c08500045800078000280001d00037041820e000710000f0000514083040007f006ff00b330c085020008900c7f021010c101040002503d4d08181060001706b6b0c10306000970870f1808202000bf0d7cf000010c18202000290fa3d0c08306001010fe7f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1043 : (Cell.mk ![3,23,43,137] ![3,31,53,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 1 13229308772371 (by decide +kernel) t1041 t1042
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1044 : (Cell.mk ![3,23,43,137] ![3,31,53,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1045 : (Cell.mk ![3,23,43,137] ![3,31,53,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1044 t1043
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1046 : (Cell.mk ![3,23,43,67] ![3,31,53,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 13264742252653 (by decide +kernel) t972 t1045
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1047 : (Cell.mk ![3,23,29,67] ![3,31,53,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 8830995922975 (by decide +kernel) t965 t1046
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1048 : (Cell.mk ![3,37,41,67] ![3,43,53,0] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0xa00066002e20000e00002000020000a0000618206040008e011ff0000500003c0009c0058400a978001a800038015880002802998608181000238052f84041030000f8089680000880c10300024811ef8608082000128140e84041030000f8162d80000c0005c00004000140000c2060418000d40147c0000430404100009402a743020818000f403b7e0000e082060400076002be0000a0000200007c000d4005c6800188000080000801fb8000280000803d9840c0830001a805d78000086041030001e80d3fc0001c0000400a540000f80018800ba8015984041030000f801fed0000308082060001f0017d005b1820604000760001e007e200a6a00ce6101040c0003e0001a103020c0006a0001fc1040c08000ec000fc011d7800028000382081810001d8015f8000280419f04103020003b0000f00475005b308082060001f006fd0818106000350000f01e910c082060003d0300f0c10104000250487d08082060001f06b6b00001081810400043083ff0c18202000290ba0d08203040004f0be4f000010c107040006d0c3cf (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1049 : (Cell.mk ![3,23,29,67] ![3,43,53,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 1 4467573391389 (by decide +kernel) t1047 t1048
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1050 : (Cell.mk ![3,23,29,31] ![3,43,53,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 13229310869551 (by decide +kernel) t940 t1049
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1051 : (Cell.mk ![3,23,59,61] ![3,23,83,113] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0xa000021010404000ca0001fc00014202080800194005fc016c43040c080011c000378001a84041040002c80007802d8860818100023800068208082000308059ff000350808208000590017f0c1030200047005bd041010400061009ff00e310818104000430000d03403e0006a10406080009e002fe18206040008e0001a203040c000920001e01c621030208000860001a02766082080c000a6029ff800038000284041040002c8000782080820003080377840c082000218059680001e0004e002ca18206040008e0001a203040c0009200dde1030208000860001bc00014406081800124005fc20604100010c016f4027cc10410180014c06a7c0bdc70000700165080820200065002af04103020003b0000d0410104000610000f000038203040004f0000f04103020003b0040d1018206000490000f00c8304104060005300dcf0818106000350000d026e10c082060003d0282d818104000430000d0c082060003d0000f008430098104103020003b0000d04103020003b0000f0c10302000470134f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1052 : (Cell.mk ![3,23,89,97] ![3,23,109,113] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x1c00014005cc00ac4000040000c0001c000140000600026002af0001380001800ab801f2e0000e0000a005421010410000b20173a1010404000ca0341e000020820208000c203f1b000130015780000800a9c000040000c00a5c019970000700005002a1c0009c0059400a8420208200016400fb42020820001640003e020820001640003c0100410404100018407efc000040000e0002e002a60052bc000cf80001800ba8021080000e0004f80003800b28208082000308000780420840410100032804c784101820002780006e0000e002ca0820208000c20001e1010404000ca00dde10406080009e0165a01ec30406080009e0001a008021010410000b200a9fc000d780002800b8f0003500171041040600053002bf0000108203040004f0000f08203040004f0109d000010808208000590161f01a530410406000530522d00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1053 : (Cell.mk ![3,23,59,61] ![3,23,109,113] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 17695808421961 (by decide +kernel) t1051 t1052
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1054 : (Cell.mk ![3,29,59,61] ![3,31,79,83] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x1e0000a002e600562000020000e0000a0000380010800b380152f00005001710c083060002f0069d00003000010c082060003d0164f08181060003501a8de0006a002e20000600002181040c0007a00a7f4000cc005dc0001400fc43020c18000bc0003420604100010c0003e800188000080000800038000080002800008604183000178047ec0001c000140000780002800b88604183000178015e840c082000218056780e19f000350c083060002f0017d081810400043005bf0000300b31a181060c0005e0007a008e600b62181040c0007a00dfe103020c0006a0859a103020c0002e0a0f6000020820604000760e97b000010000300001000010051700655c0001c0001400a843020c18000bc000342060418000d40003e00002002ae0000a00003c000d4005c43020c18000bc00af42060418000d40303c0410f8001a860418300017800be840c0830001a802df8000180598840c0830001a818f6c000040001c00014000040144c000078000286041830001780006840c0830001a80007804f980598840c0830001a8063e840c0830000b80c2586041830001780007f0000500173081810600017002bb0c083060002f006ff00b3104103020003b0635f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1055 : (Cell.mk ![3,29,59,89] ![3,31,83,113] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x70000100175000010c083060002f003fd000031018206000490097f0000108181060001700efb0410406000530133f0818106000350177d000010c082060003d01cfd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1056 : (Cell.mk ![3,29,59,61] ![3,31,83,113] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 13263666413639 (by decide +kernel) t1054 t1055
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1057 : (Cell.mk ![3,29,89,97] ![3,31,109,113] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1058 : (Cell.mk ![3,29,59,61] ![3,31,109,113] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 17695808421961 (by decide +kernel) t1056 t1057
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1059 : (Cell.mk ![3,23,59,61] ![3,31,109,113] ![4,1,1,1] ![false,false,false,false]).safe := primePair 1 13229308772371 (by decide +kernel) t1053 t1058
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1060 : (Cell.mk ![3,23,59,61] ![3,31,109,113] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x2800038000280159800038000286041830001780006840c0830001a8055f80001840c0830001a8081ef00005001730c083060002f002bf04103020003b01b6f0c103020004701faf101820600049023ed0c08304000130282b (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1061 : (Cell.mk ![3,23,59,61] ![3,31,109,113] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1060 t1059
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1062 : (Cell.mk ![3,23,59,127] ![3,23,71,181] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x70418304000a30000f00473005b50c182060009d0000f00b3104103020003b0000d0c10306000970000f830608001460001e0000600a6a183040c0013a0001e0820604000760157bc0000c005d430604280022c00afc1040c08000ec000343040c180025c02cfc07986060c08002540003c0100780018840c1810004a800bf800008037a860c0850004580007d0c1810a0008b0003f0047104103020003b0176d0c103060009701baf0000102123e00002085020c00106002fe000020000a000020820604000760001b4000c43041c10001b40003c1040c08000ec000345020c10001fc027fe0c1070003880007800028608382000368000782081810001d804be8a041820003f806df808f8817898604281000448182ff0c182060009d0003f000050c083060002f0000d818302000950000f004050c1810a0008b0000f0c083060002f0000d0c103060009700dcf01bf101d330c08502000890000f081810600035022bd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1063 : (Cell.mk ![3,23,59,191] ![3,23,71,251] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x14000cc005dc00ac4000040000c0000680003820c10100071800bf802d9803788a04182000728041fc0001c10608080038c0057c000040000c000045020c10003940257c03654000061010418001a60001e008a7010418001a60001e0000600a83060c040018a0001e0080600a820820c180018e00d1e02dab4000dc0000c000140000c0001c20c1808003140003c0000c10418300031c02ffc00014045c430404100037c0ab3c1040c08000ec14cf782080850005a8000780239802d8c0005c000041040428002d40003e0000e0000208202140016a0053e00da6000020204bc10a0418002b4000fc011cc016c401bd42021408002cc020fc000046020808002fc0983c1040c08000ec0003460c0410003040ba3c000040000f1408304000e50002f004650c10104000df0000f0c083060002f0000d1830104000c10000f01261a00062000020056e000021060c040018a0001e000020820c180018e0157e0000a000021820208001be022ffc000c45020c10003940003e0c1010007180007801f8800008a04182000728033f8055a80000f080820c000d30000f041060c000c70000f00005009f10c10104000df00b3f0c083060002f0225d8000a80000c04281000598000780202802a08c041010005f80347860418300017800068c1808200060808cfc28106000ad0000f0808502000b3003ff000051808202000bf0097f0c083060002f00dbd1830104000c1011ff016310698308181060003507e6d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1064 : (Cell.mk ![3,23,59,127] ![3,23,71,251] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 22025403891879 (by decide +kernel) t1062 t1063
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1065 : (Cell.mk ![3,23,59,127] ![3,23,71,251] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0xa0000e002e610306040012a0057e0000bc0000c005d430604280022c00afc3020c18000bc03cb43040c180025c04dbc0000f80001f000330428106000830017f000050c083060002f0000d14083040007f0000f000030c08502000890122f08181060003502f4d1408306000a70338f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1066 : (Cell.mk ![3,23,59,127] ![3,23,71,251] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1065 t1064
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1067 : (Cell.mk ![3,23,73,127] ![3,23,83,251] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x14000cc005c4000040001c0000780018821408300056800bf800018000080002840428100059807f7800008c041010005f80ab78c180820006080cd780000840c0820002180f9680001f0003100173e00006002e300003000010000100007000010000300001008d50c1810a0008b00f7f000010c1030200047014fd0c10306000970193f00001e0830608001460001e0000600b6200dea183040c0013a0001f4306081800274000fc011c43040c180025c0003c0000420604100010c05eb40000f8001982140830004180007802d88037ad000030017700003042810600083003ff00005009710c1030200047012edc1060838001c40003c011940168780001820c10700038800bf800028037886081810002380006860838200036800078a041820003f80bcff0000300005e00066002ea1070404000d60057e18206040008e0135a1820e08000da01bde2810608000fe0245e02cc382140830004180007800028a041820003f80007804f0840c0820002180596c1820e000710000f003f180003820c10700038800af800008036a80000d08382020006b0000f004710c107040006d005bf14083040007f0187f0000108181040004301dfd022330c085020008907d6f1408306000a70bd7f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1068 : (Cell.mk ![3,23,59,127] ![3,23,83,251] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 13229042434109 (by decide +kernel) t1066 t1067
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1069 : (Cell.mk ![3,23,59,257] ![3,23,61,383] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x40c184000b38000780200860c203000b080007804c1e0000a0000e1030610002ce0055e183080c002c20001e00006018c340001c40608080056c0003c016cc01bc43080c1000574020fe2030404002b60003e00006000021840608002ba00dbe0162b010a0c002960001e0000200a86000038704040026e0001e0080600a822830e080027200d1e0250a1820214002a20279f8a0c3820009c80017800028608085000a8802d7804f0e0000e183080c002c2002de000070182020015b0000f004130c203040015d0055f010750c1010a001510000f015f10c083060002f0173dc0001c20e1408004640003c0000c1041c280046c01bbc70a0410004540003c03d94042843020c18000bc0003450208180043c0003c7040410004cc069bf8502080022a0001e0000a181060c0005e00abb860c2810007780017860c185000788023780002820c1830007d804f7e04183000808000780201840c08300083802a7804c2820c1830007d80007860418300017807868a0410300087810b78e08082000998179f819b8d00037001710c18502000ef002bf000010c1830a000f10083f000050418306000fb00dbf000010c083060002f0133d14082060010f0177f1c101040013301bbf0000102133 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1070 : (Cell.mk ![3,23,59,389] ![3,23,61,509] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x180013800028410104000ef800078608202000f3803778059080001d0820604001cf0000f0047100001006f3101040c001d30083f00001c0001c000140000f800028410182000db800078208203000dd802df804f98c08082000e48059f809a88818101000e680a4f800028000086041830001781b56c000040000400a4c00f570000500161a00006002e2000060000a0000200cee000021040608002f60001e00002203040c002ea0001f4000040001c00004000044060818005d4014fc025cc000044041018005fc0997c0001410a1010006340af7c000070002100003002a7c0001c00584000043040c08006bc0003f00027081810a001a50016f0c10302001af005af009e1000038000bf00031042810a001990000fe0850214003320007e008e2000022810a10003220001e024661810a0400346026ff800038a04284000c8800b7800018604281000d1803778059081e3ae00042202080c002fe0001e00b4a08508080031a00ddf420208001850000f0000310104060017f0000f0000504284040018d00adf00f110c083060002f0592d1018206001b108ebf0000100003 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1071 : (Cell.mk ![3,23,59,257] ![3,23,61,509] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 13263670608239 (by decide +kernel) t1069 t1070
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1072 : (Cell.mk ![3,23,67,257] ![3,23,71,509] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1073 : (Cell.mk ![3,23,59,257] ![3,23,71,509] ![5,1,1,1] ![false,false,false,false]).safe := primePair 2 8899446964277 (by decide +kernel) t1071 t1072
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1074 : (Cell.mk ![3,23,59,521] ![3,23,71,0] ![5,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1075 : (Cell.mk ![3,23,59,257] ![3,23,71,0] ![5,1,1,1] ![false,false,false,false]).safe := primePair 3 26491903541739 (by decide +kernel) t1073 t1074
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1076 : (Cell.mk ![3,23,59,257] ![3,23,71,0] ![4,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1077 : (Cell.mk ![3,23,59,257] ![3,23,71,0] ![4,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1076 t1075
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1078 : (Cell.mk ![3,23,73,257] ![3,23,83,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1079 : (Cell.mk ![3,23,59,257] ![3,23,83,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 13229042434109 (by decide +kernel) t1077 t1078
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1080 : (Cell.mk ![3,23,59,127] ![3,23,83,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 3 13366212952297 (by decide +kernel) t1068 t1079
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1081 : (Cell.mk ![3,23,89,127] ![3,23,113,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x280018800b9d000030017100001000010000700003000050000180003800a98014af0003300005002b108382020006b007cf000010c107040006d01a2f14083040007f01e6f08203040004f022ad00001000030c08502000890296f08082080005902dad1408306000a7031ef000010c28106000e90376f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1082 : (Cell.mk ![3,23,59,127] ![3,23,113,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 2 17695808421961 (by decide +kernel) t1080 t1081
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1083 : (Cell.mk ![3,29,59,127] ![3,31,113,0] ![4,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1084 : (Cell.mk ![3,23,59,127] ![3,31,113,0] ![4,1,1,1] ![false,false,false,false]).safe := primePair 1 13229308772371 (by decide +kernel) t1082 t1083
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1085 : (Cell.mk ![3,23,59,127] ![3,31,113,0] ![3,1,1,1] ![true,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1086 : (Cell.mk ![3,23,59,127] ![3,31,113,0] ![3,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1085 t1084
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1087 : (Cell.mk ![3,23,59,61] ![3,31,113,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 3 30855317684327 (by decide +kernel) t1061 t1086
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1088 : (Cell.mk ![3,23,127,131] ![3,31,0,0] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1089 : (Cell.mk ![3,23,59,61] ![3,31,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 9037150158955 (by decide +kernel) t1087 t1088
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1090 : (Cell.mk ![3,37,59,61] ![3,43,0,0] ![3,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1091 : (Cell.mk ![3,23,59,61] ![3,43,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 1 4467573391389 (by decide +kernel) t1089 t1090
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1092 : (Cell.mk ![3,23,29,31] ![3,43,0,0] ![3,1,1,1] ![false,false,false,false]).safe := primePair 2 4501935226923 (by decide +kernel) t1050 t1091
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1093 : (Cell.mk ![3,23,29,31] ![3,43,0,0] ![2,1,1,1] ![true,false,false,false]).safe := unpacked 0x504103020001d0003f00003c0009c1040c08000740003c01696081810000e800078000280299860418200009806aef00035001730c08304000130000d0c08304000130000f08181060001700b3f081810600017026bd0c083040001302afb08082060001f02f3f04103020001d0337b0c083060002f037bf04183040002b03bfd (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1094 : (Cell.mk ![3,23,29,31] ![3,43,0,0] ![2,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1093 t1092
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1095 : (Cell.mk ![3,47,53,59] ![3,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1096 : (Cell.mk ![3,23,29,31] ![3,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 1 13297757716521 (by decide +kernel) t1094 t1095
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1097 : (Cell.mk ![3,19,23,29] ![3,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 1 4501664694289 (by decide +kernel) t937 t1096
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1098 : (Cell.mk ![3,17,19,23] ![3,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 1 13263131639821 (by decide +kernel) t744 t1097
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1099 : (Cell.mk ![3,13,17,19] ![3,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 1 8830991728651 (by decide +kernel) t263 t1098
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1100 : (Cell.mk ![3,11,13,17] ![3,0,0,0] ![2,1,1,1] ![false,false,false,false]).safe := primePair 1 4467038617607 (by decide +kernel) t226 t1099
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1101 : (Cell.mk ![3,11,13,17] ![3,0,0,0] ![1,1,1,1] ![true,false,false,false]).safe := unpacked 0x60004e002ca0000618202080001a007de1810608000260105e101040c0003e018de1010404000160001e101040400016029da1010404000160325780013820c10100008800b7802d280001860808200006800078604182000098063784041030000f8085786080820000680a76d0003300005002b70000304103020001d0053f00005a103020c0002e0007e00007c000d40001c1060808000440003c00014020cc3040410000340003c3020c100004c036fc20208180007c0897c20208080002c0003c20208080002c0ab76860c0850004580007d000370428106000830000f0c0850200089005bf000050c1810a0008b00b3f00f730c10306000970152f14083040007f0000f00005000030808502000b30202fc3040c080011c000bc20604100010c0003c022968000382081810001d800bf8000286041030001e8037f840c082000218059f8000280859dc10104000250000f004050c18202000290054f009b308181060003500aff10182060004902b0f08082060001f0000f08082020000b0000f0410104000070000f0410104000070606d0410104000070acdb (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1102 : (Cell.mk ![3,11,13,17] ![3,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := powerPair 0 t1101 t1100
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1103 : (Cell.mk ![3,7,11,13] ![3,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 1 8830991728645 (by decide +kernel) t189 t1102
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1104 : (Cell.mk ![3,5,7,11] ![3,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 1 4467036520451 (by decide +kernel) t172 t1103
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1105 : (Cell.mk ![5,7,17,23] ![5,7,17,43] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x80002840c0830000b800af80000f0418202000110003f00005005b10c101040000d0000f0c083040001300b3f0164300001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1106 : (Cell.mk ![5,7,17,47] ![5,7,17,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x30002500161c000140000400a9c10a0418002b401a3c0000c0000400014000040000f0418304000a30000f00461005a50c182060009d0000fc0000c000140001c0000e80003800b9820c182000518015f80002e0004a183040c0013a002de025e34306081800274000fc00004016cc5020c180029c0993e8001b840c1810004a80007800028037880419860c085000458000786081830004b806df800008000180002c1820e000710000f00005005330c107040006d0000f00ab10000382080c000a60001e0000a10406080009e0001e1010410000b2012fe01b6201de63820208000ce0207f80010800b38000080001c000040000400a5c1040410001840003c000040254c20208080019402a7c2020820001640003f000070000308203040004f002af080820800059006ef00b21000031c1010400067025df02a1514083040007f04cff000010808502000b30a3af00003e0006218206040008e002fe0000381040c0007a0001e0080210302080008600a9e020e60236bc000141040c08000ec0003c016cc3020818000f401bfc20604100010c02cfc0000c00014047c7820c18200015800078604183000178023f80459f0000304183040002b0017f0c083060002f005bf0000300b35c10104000250000f00403005450c18202000290068f021210818106000350226f0000310182060004904e0f00001 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1107 : (Cell.mk ![5,7,17,23] ![5,7,17,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 3 8830995922975 (by decide +kernel) t1105 t1106
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1108 : (Cell.mk ![5,7,17,19] ![5,7,17,19] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x7000330017500003003f1 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1109 : (Cell.mk ![5,7,17,19] ![5,7,17,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 3 8830991728651 (by decide +kernel) t1108 t1107
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1110 : (Cell.mk ![5,7,19,23] ![5,7,19,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x70003500001002b30c1030200047003ff0000100005c082060003d0000f00401000050818104000430068f0000300001e00062002e600003c000cc1060c10000ac0003c016c43020c18000bc01bfc03c968001b800b8800008604183000178000780002804b9f000310c10104000250000f005b5006f30c18202000290083fc10104000250000f00005000030c18202000290068f00ac10818106000350338f00003101820600049050ff00001a00066103020c0002e0001e00b621810608000260001f4000c40001c0000780018820c10100008800bf8000280000f00035001710c101040000d002bf0c08304000130131f017530000108082060001f0250f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1111 : (Cell.mk ![5,7,23,29] ![5,7,0,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x50003300005002b100003005370000100005c000840000c00a9c000040149420208180007c019bc0000c3040410000940537c000041060808000440697600026002ae0052b80013e0004e00006000060000e00a4a00f820000618106080002601c3e00003c000c4005d420604180005c0003e0000bc000c4005d420604180005c00afc0210c0000780002f000350418202000110017f00723008610c0830400013009af04182020001101f9d04103020001d0376f08181060001705a3d000030c182020002905fbf000010c10104000250653d (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1112 : (Cell.mk ![5,7,19,23] ![5,7,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 2 13263131639821 (by decide +kernel) t1110 t1111
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1113 : (Cell.mk ![5,7,17,19] ![5,7,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 2 8830991728651 (by decide +kernel) t1109 t1112
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1114 : (Cell.mk ![5,7,13,17] ![5,7,13,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x3140860a003130002f1c28104003370046f28101040036d008af0c20306003cb00cef000030c185080048b0126f1c104040061f016afe082020017a800078020988081840017380007840c1840016780007880c1060014a80007e0c08300128800078a180820013280207880c1060014a804278064186141810011c800078a1c1040017c8120f80001f0418202000e30000f0c10104000df0000f080820c000d30000f1830104000c10000f1408304000e50113f1c28104001150157f019b310182060017501aff063a5064e10808502000b30000f8382020006b0000f00001000050c107040006d0068f00001e0820208000c20007e0000a1010404000ca00b7f0410180014c0003c00fd42080c100013c0003c202082000164025fc05e8470404100019c063bc5020c10001fc0a4bc00014000042021408002cc0bfbc0d08f80000f0003104103020003b0017f0c082060003d0072f0000108181040004300caf010e500001860418300017800078022a860c1010001480007f0003504183040002b0000f0c083060002f005bf00005a1830404000520007e01f42103020c0006a0357e064a6203040c000920673e0000380013820c10100008800b78000180372860808200006800078604182000098063780001808f084041030000f80997d000330017108082020000b002bf0410104000070000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1115 : (Cell.mk ![5,7,13,17] ![5,7,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 2 4467038617607 (by decide +kernel) t1114 t1113
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1116 : (Cell.mk ![5,7,11,13] ![5,7,11,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x29204303000fb800078c0c104000f5800078624086000fe8045f80002d101040c001d30003f0c2830200239012af1438208002f9016efc103060016f0000f0818308001670000f0c203040015d0000f042830e0013d0000f010c51c28104001150000f1018206001750164f035a182080c003760001e101041000382007fe0106210406080036e0001e30202080039201b7e00003420208001850000f10104060017f0000f04284040018d0085f00c910c10302001af00ddf101040c001d30254f0c28302002390298f000011438208002f902f0fc18306000fb0000f0c1830a000f10000f0c18502000ef0000f0c083060010100c7f010b11408304000e50000f1c28104001150163f10182060017501a8f00001053458203040004f0000f0808208000590040f1c10104000670084f14083040007f00c8f010c1012050808502000b30134f0a2e31018206000490000f820604000760001e007e78000382081810001d800b7800018037286041030001e806af840c08200021808cf8000180002f04183040002b0000f000050c083060002f005bf009f30c18202000290000f00005081810600035010bf0000310182060004902e8f032c1c20604180005c0003c011943020c100004c0003e80003820c10100008800bf80002f000350c101040000d0017f0c083040001300caf010e301c0108082060001f01d4f08082020000b0000f0410104000070000f0808202000050000f (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1117 : (Cell.mk ![5,7,11,13] ![5,7,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 2 8830991728645 (by decide +kernel) t1116 t1115
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1118 : (Cell.mk ![5,11,13,17] ![5,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0xa0000a002e600562007ee0000a000020000618202080001a011fe18106080002601a7e00002101040c0003e0257f4000c680000800b980000840410100005802b7f0000500171002b3000010410104000070053f04101040000702a0d04101040000702e4b (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1119 : (Cell.mk ![5,7,11,13] ![5,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 1 8830991728645 (by decide +kernel) t1117 t1118
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1120 : (Cell.mk ![7,11,13,17] ![0,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := unpacked 0x0 (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1121 : (Cell.mk ![5,7,11,13] ![0,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 0 8830991728645 (by decide +kernel) t1119 t1120
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1122 : (Cell.mk ![3,5,7,11] ![0,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 0 4467036520451 (by decide +kernel) t1104 t1121
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem t1123 : (Cell.mk ![2,3,5,7] ![0,0,0,0] ![1,1,1,1] ![false,false,false,false]).safe := primePair 0 8830722244610 (by decide +kernel) t163 t1122
theorem allCells : root.safe := normalize (c := root) t1123
theorem four_prime_sum (p a : Four) (hp : ∀ i, (p i).Prime)
    (ord : StrictMono p) (pos : ∀ i, 0 < a i) :
    ∀ z : ℤ, (∑ d ∈ (value p a).divisors, 1 / ((d : ℚ)+1)) ≠ z :=
  finish allCells p a hp ord pos
end ShiftedBoxes

theorem OMA.solution : OMA.R_mo_315770_R1_H2_R3_H2_R1_H2_R1.H1 :=
  ShiftedBoxes.four_prime_sum
