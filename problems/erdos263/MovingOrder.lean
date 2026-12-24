import AdaptiveOrder
import OriginCancellation

/-! Mixed backward-signed forward differences with moving orders and arbitrary lags. -/
namespace MovingOrder263
open Filter Topology ReducedSeries263 Seed263 Orbit263 OriginSignal263

def mixed {α : Type} [Sub α] (f : ℕ → α) : List ℕ → ℕ → α
  | [], i => f i
  | l::ls, i => mixed f ls i - mixed f ls (i+l)

theorem envelope {R : ℕ → ℝ} (pos : ∀ i, 0 < R i) (m r : ℕ)
    (down : ∀ i ≥ m, R (i+1) ≤ R i ∧ 2*(r:ℝ)*R (i+1) ≤ R i)
    (ls : List ℕ) (lags : ∀ l ∈ ls, 0 < l) (len : ls.length ≤ r)
    (i : ℕ) (mi : m ≤ i) :
    R i - ls.length*R (i+1) ≤ mixed R ls i ∧ mixed R ls i ≤ R i ∧
      R i ≤ 2*mixed R ls i := by
  induction ls generalizing i with
  | nil => simp [mixed]; linarith [pos i]
  | cons l ls ih =>
    have p : 0 < l := lags l (by simp)
    have h := ih (fun x hx => lags x (by simp [hx])) (by simp at len; omega)
    have a := h i mi
    have b := h (i+l) (by omega)
    have u : R (i+l) ≤ R (i+1) := by
      have t (j : ℕ) (hj : i+1 ≤ j) : R j ≤ R (i+1) := by
        induction j,hj using Nat.le_induction with
        | base => exact le_rfl
        | succ j hj ht => exact ((down j (by omega)).1).trans ht
      exact t _ (by omega)
    have z := mul_le_mul_of_nonneg_right
      (show ((l::ls).length:ℝ) ≤ r by exact_mod_cast len) (pos (i+1)).le
    simp only [mixed,List.length_cons,Nat.cast_add,Nat.cast_one] at z ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith [(down i mi).2,pos (i+l)]

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))

include o in
theorem decomposition (ls : List ℕ) (i : ℕ) :
    ((mixed (fun j => (X j:ℤ)) ls i : ℤ):ℝ) =
      q*mixed (scaledPrefix b) ls i + mixed R ls i := by
  induction ls generalizing i with
  | nil => simpa [mixed] using o.approx i
  | cons l ls ih =>
    simp only [mixed,Int.cast_sub,ih]
    ring

include o in
theorem lattice (ls : List ℕ) (i j : ℕ) (ij : i ≤ j) :
    (G i:ℤ) ∣ mixed (fun n => (X n:ℤ)) ls j := by
  induction ls generalizing j with
  | nil => rw [mixed]; exact_mod_cast o.dv i j ij
  | cons l ls ih => exact dvd_sub (ih j ij) (ih (j+l) (by omega))

include o hb lim

theorem fast : ∀ᶠ i in atTop, A i * R (i+1) ≤ 4*R i := by
  obtain ⟨n,p⟩ := OriginPath263.seed o hb lim
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 3] with i l k
  have a := (Radical263.data p l (by omega : 2 ≤ i)).band
  have c := (Radical263.data p (show n ≤ i+1 by omega) (by omega)).band
  rw [square] at c
  have g : A i*(b i:ℝ) ≤ 2*b (i+1) := by
    nlinarith [mul_le_mul_of_nonneg_left a.2 (ap i).le]
  have y : (X (i+2):ℝ) ≤ 2*X (i+1) := by
    exact_mod_cast (((p (i+1)).1.2 i l (by omega)).2.2.2.2.1.le)
  rw [OriginFloor263.remainder o hb lim,OriginFloor263.remainder o hb lim]
  have x := hb i
  have z := hb (i+1)
  unfold OriginFloor263.tailError
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right y (show 0 ≤ A i*(b i:ℝ) by have := ap i; positivity),
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) (X (i+1)))]

theorem uniform : ∀ᶠ i in atTop, ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) →
    8*(ls.length:ℝ) ≤ A i →
    ∃ z : ℤ, (G i:ℤ) ∣ z ∧ R i ≤ 2*((z:ℝ)-q*mixed (scaledPrefix b) ls i) ∧
      (z:ℝ)-q*mixed (scaledPrefix b) ls i ≤ R i := by
  have mono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro i
    unfold A
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i))
  have small : ∀ᶠ j in atTop, R (j+1) ≤ R j := by
    filter_upwards [OriginFloor263.shrink o hb lim] with j h
    rw [← OriginFloor263.remainder o hb lim,← OriginFloor263.remainder o hb lim] at h
    linarith [o.rp (j+1)]
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((fast o hb lim).and small)
  filter_upwards [eventually_ge_atTop m] with i mi
  intro ls lags len
  have d (j : ℕ) (ij : i ≤ j) : R (j+1) ≤ R j ∧ 2*(ls.length:ℝ)*R (j+1) ≤ R j := by
    have t := hm j (by omega)
    exact ⟨t.2,by linarith [mul_le_mul_of_nonneg_right (len.trans (mono ij)) (o.rp (j+1)).le]⟩
  have h := envelope o.rp i ls.length d ls lags le_rfl i le_rfl
  refine ⟨_,lattice o ls i i le_rfl,?_⟩
  rw [decomposition o]
  constructor <;> linarith [h.2.1,h.2.2]

#print axioms envelope
#print axioms decomposition
#print axioms lattice
#print axioms fast
#print axioms uniform

theorem separated : ∀ᶠ i in atTop, ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) →
    8*(ls.length:ℝ) ≤ A i → 0 ≤ mixed (scaledPrefix b) ls i →
    1 ≤ 2*(q:ℝ)*mixed (scaledPrefix b) ls i := by
  filter_upwards [uniform o hb lim,o.zero.eventually
    (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i h t
  intro ls lags len pos
  obtain ⟨z,_,e,u⟩ := h ls lags len
  have zp : (0:ℝ) < z := by linarith [o.rp i,mul_nonneg o.qp.le pos]
  have zpos : 0 < z := by exact_mod_cast zp
  have z1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  linarith

omit o in
theorem irrational (small : ∀ k : ℕ, ∃ᶠ i in atTop, ∃ ls : List ℕ,
    (∀ l ∈ ls, 0 < l) ∧ 8*(ls.length:ℝ) ≤ A i ∧
    0 ≤ mixed (scaledPrefix b) ls i ∧ k*mixed (scaledPrefix b) ls i < 1) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨k,Y,g,t,h⟩ := data b hb lim rat
  apply small (2*k)
  filter_upwards [separated h hb lim] with i p
  rintro ⟨ls,lags,len,pos,s⟩
  push_cast at s
  exact s.not_ge (p ls lags len pos)

#print axioms separated
#print axioms irrational
end MovingOrder263
