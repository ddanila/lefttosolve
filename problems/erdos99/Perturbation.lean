import StrictFarkas
import StressOrders

namespace Erdos99Local.Elimination

open Finset
noncomputable section

def history {A : Type*} (a : A) (f : ℕ → (ℕ → A) → A) : ℕ → A
  | 0 => a
  | n+1 => f n (fun i => if _h : i ≤ n then history a f i else a)
termination_by n => n

variable {W E : Type*} [AddCommGroup W] [Module ℝ W] [Fintype E]
variable (R : W →ₗ[ℝ] (E → ℝ)) (B : E → W →ₗ[ℝ] W →ₗ[ℝ] ℝ)

def energy (w : E → ℝ) (x y : W) : ℝ := ∑ e, w e * B e x y
def rhs (u : ℕ → W) (n : ℕ) (e : E) : ℝ :=
  ∑ i ∈ range (n+1), B e (u i) (u (n-i))

theorem pairing (u : ℕ → W) (n : ℕ) (w : E → ℝ) :
    ∑ e, w e * rhs B u n e = stressCoeff (energy B) u w n := by
  simp only [rhs, mul_sum, stressCoeff, energy]
  rw [sum_comm]

omit [Fintype E] in
theorem rhs_prefix (u v : ℕ → W) (n : ℕ) (h0 : u 0 = 0)
    (matchUp : ∀ i ≤ n, v i = u i) :
    rhs B v (n+1) = rhs B u (n+1) := by
  funext e
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  by_cases z : i = 0
  · simp [z, matchUp 0 (Nat.zero_le _), h0]
  by_cases last : i = n+1
  · simp [last, matchUp 0 (Nat.zero_le _), h0]
  rw [matchUp i (by omega), matchUp (n+1-i) (by omega)]

def ValidStep (S : Finset E) (b : E → ℝ) (p : Finset E × W) : Prop :=
  p.1 ⊆ S ∧
  (∀ w, Stress R p.1 w → ∑ i, w i * b i = 0) ∧
  (p.1.Nonempty → ∃ w, Stress R p.1 w ∧ 0 < energy B w p.2 p.2) ∧
  ((∀ w, Stress R S w → 0 ≤ ∑ i, w i * b i) →
    ∀ i ∈ S, 0 ≤ b i + R p.2 i ∧ (b i + R p.2 i = 0 ↔ i ∈ p.1))

theorem energy_line (sym : ∀ e x y, B e x y = B e y x)
    (w : E → ℝ) (x y : W) (t : ℝ) :
    energy B w (x + t • y) (x + t • y) =
      energy B w x x + 2*t*energy B w x y + t^2*energy B w y y := by
  simp only [energy, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sym i y x]
  ring

def Detects : Prop :=
  ∀ T : Finset E, T.Nonempty → (∀ i ∈ T, ∃ w, Stress R T w ∧ 0 < w i) →
    ∃ w v, Stress R T w ∧ (∀ i ∈ T, R v i = 0) ∧ 0 < energy B w v v

def Positive : Prop :=
  ∀ S w, Stress R S w → ∀ x, 0 ≤ energy B w x x

theorem step_exists (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) (S : Finset E) (b : E → ℝ) :
    ∃ p, ValidStep R B S b p := by
  classical
  by_cases test : ∀ w, Stress R S w → 0 ≤ ∑ i, w i * b i
  · obtain ⟨T,x,sub,ok,hp⟩ := choose_motion R S b test (fun w v => energy B w v v)
      (by intros; rw [energy_line B sym, energy_line B sym]; ring)
      (psd S) (fun T _ => det T)
    refine ⟨(T,x),sub,?_,hp,fun _ => ok⟩
    intro w hw
    rw [← add_zero (∑ i, w i * b i), ← hw.2.2 x, ← sum_add_distrib]
    rw [hw.2.2 x]
    apply sum_eq_zero
    intro i _
    by_cases h : i ∈ T
    · rw [← mul_add, (ok i (sub h)).2.mpr h, mul_zero]
    · simp [hw.2.1 i h]
  · refine ⟨(∅,0),empty_subset _,?_,by simp,fun t => (test t).elim⟩
    intro w hw
    exact sum_eq_zero fun i _ => by rw [hw.2.1 i (by simp), zero_mul]

theorem valid_series (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) :
    ∃ (S : ℕ → Finset E) (u : ℕ → W), S 0 = univ ∧ u 0 = 0 ∧
      ∀ n, ValidStep R B (S n) (rhs B u (n+1)) (S (n+1),u (n+1)) := by
  classical
  choose f hf using step_exists R B sym psd det
  let g := fun (n : ℕ) (v : ℕ → Finset E × W) =>
    f (v n).1 (rhs B (fun i => (v i).2) (n+1))
  let a : Finset E × W := (univ,0)
  let p := history a g
  have init : p 0 = a := by unfold p; rw [history]
  refine ⟨fun i => (p i).1,fun i => (p i).2,congrArg Prod.fst init,congrArg Prod.snd init,?_⟩
  intro n
  let v := fun i => if i ≤ n then p i else a
  have step : p (n+1) = g n v := by
    unfold p
    rw [history]
    rfl
  have pref (i) (hi : i ≤ n) : v i = p i := if_pos hi
  have eq := rhs_prefix B (fun i => (p i).2) (fun i => (v i).2) n
    (by rw [init]) (fun i hi => congrArg Prod.snd (pref i hi))
  change ValidStep R B (p n).1 _ (p (n+1))
  rw [step]
  have h := hf (v n).1 (rhs B (fun i => (v i).2) (n+1))
  unfold g
  rw [pref n le_rfl,eq] at h ⊢
  exact h

theorem finite_series (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) :
    ∃ (u : ℕ → W) (N : ℕ), u 0 = 0 ∧ N ≤ 2 ^ Fintype.card E ∧
      ∀ e, ∃ n ≤ N, 0 < rhs B u n e + R (u n) e ∧
        ∀ j < n, rhs B u j e + R (u j) e = 0 := by
  classical
  obtain ⟨S,u,full,init,h⟩ := valid_series R B sym psd det
  have nested : Antitone S := antitone_nat_of_succ_le fun n => (h n).1
  have sy (w : E → ℝ) (x y : W) : energy B w x y = energy B w y x := by
    unfold energy
    exact sum_congr rfl fun e _ => by rw [sym e x y]
  have z (w : E → ℝ) (y : W) : energy B w (u 0) y = 0 := by simp [energy,init]
  have res (n : ℕ) w (hw : Stress R (S (n+1)) w) : Stress R (S n) w :=
    ⟨hw.1,fun i hi => hw.2.1 i (mt (@(h n).1 i) hi),hw.2.2⟩
  have line (n : ℕ) w (hw : Stress R (S n) w) (x y : W) (t : ℝ) :
      0 ≤ energy B w x x + 2*t*energy B w x y + t^2*energy B w y y := by
    rw [← energy_line B sym]
    exact psd _ _ hw _
  have zero (n : ℕ) w (hw : Stress R (S (n+1)) w) :
      stressCoeff (energy B) u w (n+1) = 0 := by
    rw [← pairing]
    exact (h n).2.1 w hw
  have inv := stress_invariant (energy B) u S (fun w T => Stress R T w) sy z res line zero
  have done := stress_termination (energy B) u S (fun w T => Stress R T w) sy z res line zero
    nested (by rintro (_|n) hn ne; · omega
               exact (h n).2.2.1 ne)
  have ok (n) := (h n).2.2.2 (by
    intro w hw
    rw [pairing,stress_middle _ _ _ _ (sy w) (fun i hi => inv n w hw i (by omega))]
    split
    · exact psd _ _ hw _
    · exact le_rfl)
  let N := 2 ^ (S 1).card
  refine ⟨u,N,init,Nat.pow_le_pow_right (by decide) (card_le_univ _),?_⟩
  intro e
  have ex : ∃ n, e ∉ S n := ⟨N,by rw [show S N = ∅ from done]; simp⟩
  have before := fun j (hj : j < Nat.find ex) => not_not.mp (Nat.find_min ex hj)
  refine ⟨Nat.find ex,Nat.find_min' ex (show e ∉ S N by rw [show S N = ∅ from done]; simp),?_,?_⟩
  · have hn := Nat.find_spec ex
    cases he : Nat.find ex with
    | zero => simp [he,full] at hn
    | succ k =>
      rw [he] at hn
      have hh := ok k e (before k (by omega))
      exact hh.1.lt_of_ne (Ne.symm (mt hh.2.mp hn))
  · rintro (_|j) hj
    · simp [rhs,init]
    · exact (ok j e (before j (by omega))).2.mpr (before _ hj)

open Filter Topology

theorem leading_positive (a : ℕ → ℝ) (N n : ℕ) (hn : n ≤ N)
    (hp : 0 < a n) (hz : ∀ i < n, a i = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ∑ i ∈ range (N+1), t^i * a i := by
  let f := fun t : ℝ => ∑ i ∈ range (N+1), t^(i-n) * a i
  have cont : Continuous f := by unfold f; fun_prop
  have init : 0 < f 0 := by
    unfold f
    rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simpa using hp
    · intro i _ ne
      rcases lt_or_gt_of_ne ne with h|h
      · simp [hz i h]
      · simp [zero_pow (show i-n ≠ 0 by omega)]
  filter_upwards [self_mem_nhdsWithin,
    (cont.continuousAt.eventually (lt_mem_nhds init)).filter_mono nhdsWithin_le_nhds]
    with t ht hf
  have pos : 0 < t := ht
  apply lt_of_lt_of_eq (mul_pos (pow_pos pos n) (show 0 < f t from hf))
  symm
  unfold f
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rcases lt_or_ge i n with h|h
  · simp [hz i h]
  · rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem triangle_sum (N : ℕ) (f : ℕ → ℕ → ℝ)
    (zero : ∀ i j, 2*N < i+j → f i j = 0) :
    (∑ i ∈ range (2*N+1), ∑ j ∈ range (2*N+1), f i j) =
    ∑ k ∈ range (2*N+1), ∑ i ∈ range (k+1), f i (k-i) := by
  let s := range (2*N+1) ×ˢ range (2*N+1)
  let t := s.filter (fun p => p.1 + p.2 ≤ 2*N)
  rw [← sum_product', sum_sigma']
  have eq : ∑ p ∈ t, f p.1 p.2 = ∑ p ∈ s, f p.1 p.2 := by
    refine sum_subset (filter_subset _ _) ?_
    intro p hp h
    exact zero _ _ (lt_of_not_ge (fun hle => h (mem_filter.mpr ⟨hp,hle⟩)))
  rw [← eq]
  refine sum_bij' (fun p _ => ⟨p.1+p.2,p.1⟩) (fun p _ => (p.2,p.1-p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp [t,s] at h ⊢
    omega
  · rintro ⟨k,i⟩ h
    simp [t,s] at h ⊢
    omega
  · rintro ⟨i,j⟩ _
    simp
  · rintro ⟨k,i⟩ h
    simp at h
    simp [Nat.add_sub_of_le (show i ≤ k by omega)]
  · rintro ⟨i,j⟩ _
    simp

def path (u : ℕ → W) (N : ℕ) (t : ℝ) := ∑ i ∈ range (2*N+1), t^i • u i

omit [Fintype E] in
theorem expansion (u : ℕ → W) (N : ℕ) (tail : ∀ i > N, u i = 0) (e : E) (t : ℝ) :
    B e (path u N t) (path u N t) + R (path u N t) e =
    ∑ k ∈ range (2*N+1), t^k * (rhs B u k e + R (u k) e) := by
  have h := triangle_sum N (fun i j => t^j * (t^i * B e (u i) (u j))) (by
    intro i j hij
    rcases (show N < i ∨ N < j by omega) with hi|hj
    · simp [tail i hi]
    · simp [tail j hj])
  unfold path
  rw [map_sum (B e), LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_add, sum_add_distrib]
  rw [h]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [rhs,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [← mul_assoc, ← pow_add, Nat.add_comm (k-i), Nat.add_sub_of_le (show i ≤ k by omega)]

/-- Simultaneous strict improvement along one polynomial path from zero. -/
theorem perturb (sym : ∀ e x y, B e x y = B e y x)
    (psd : Positive R B) (det : Detects R B) :
    ∃ (u : ℕ → W) (N : ℕ), path u N 0 = 0 ∧ N ≤ 2 ^ Fintype.card E ∧
      (∀ i > N, u i = 0) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, 0 < B e (path u N t) (path u N t) + R (path u N t) e := by
  obtain ⟨v,N,h0,bound,lead⟩ := finite_series R B sym psd det
  let u := fun i => if i ≤ N then v i else 0
  have tail (i) (hi : N < i) : u i = 0 := if_neg (not_le.mpr hi)
  have pref (i) (hi : i ≤ N) : u i = v i := if_pos hi
  refine ⟨u,N,?_,bound,tail,?_⟩
  · apply sum_eq_zero
    intro i _
    by_cases h : i = 0
    · simp [h,pref 0 (Nat.zero_le _),h0]
    · simp [zero_pow h]
  rw [eventually_all]
  intro e
  obtain ⟨n,hn,hp,hz⟩ := lead e
  have same (i) (hi : i ≤ N) : rhs B u i e + R (u i) e = rhs B v i e + R (v i) e := by
    rw [pref i hi]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [pref j (by omega),pref (i-j) (by omega)]
  have strict := leading_positive (fun i => rhs B u i e + R (u i) e) (2*N) n
    (by omega) ((same n hn).symm ▸ hp) (fun i hi => (same i (by omega)).trans (hz i hi))
  exact strict.mono fun t ht => by rw [expansion R B u N tail]; exact ht

#print axioms perturb
end
end Erdos99Local.Elimination
