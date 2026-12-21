import PrimeCollapse

/-! Compare the two signs in the centered-orbit reduction of 263(i)
with the Sylvester inequality from the reduction of 243. -/
namespace SylvesterBridge263
open Filter Joint263 Topology JumpMass263

def gap (b : ℕ → ℕ) (i : ℕ) : ℤ := (b i:ℤ)^2-b i+1-b (i+1)
noncomputable def delta (b : ℕ → ℕ) (i : ℕ) : ℝ := rate b i - 1

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

lemma pos (i : ℕ) : 0 < u i :=
  Nat.pos_of_mul_pos_right (show 0 < u i*U i from h.flow.hp i)

theorem centered (i : ℕ) : delta b i = (b i:ℝ)-1-(v i:ℝ)/u i := by
  have t : (b i:ℝ)*u i = v i + (g i:ℝ)*u (i+1) := by exact_mod_cast (h.move i).2.1
  have p : 0 < (u i:ℝ) := by exact_mod_cast pos h i
  rw [h.ru] at t
  unfold delta
  field_simp
  linarith

theorem carry (i : ℕ) :
    gap b i * (g i * (u (i+1):ℤ)) + g i * ((g (i+1):ℤ)*u (i+2)-u (i+1)) =
      (b i:ℤ)^2 * ((g i:ℤ)*u (i+1)-u i) := by
  have e : (b i:ℤ)^2*u i + g i*(g (i+1):ℤ)*u (i+2) =
      (b i+(b (i+1):ℤ))*g i*u (i+1) := by
    exact_mod_cast Reduced263.consecutive (h.move i).2.1 (h.move i).2.2 (h.move (i+1)).2.1
  unfold gap
  linear_combination e

theorem defect (i : ℕ) :
    rate b i * ((gap b i : ℝ)+delta b (i+1)) = (b i:ℝ)^2*delta b i := by
  have eq := Reduced263.consecutive (h.move i).2.1 (h.move i).2.2 (h.move (i+1)).2.1
  have e : (b i:ℝ)^2*u i + g i*(g (i+1):ℝ)*u (i+2) =
      (b i+(b (i+1):ℝ))*g i*u (i+1) := by exact_mod_cast eq
  have p : 0 < (u i:ℝ) := by exact_mod_cast pos h i
  apply mul_right_cancel₀ p.ne'
  unfold gap delta
  push_cast
  linear_combination e + (b i + (b (i+1):ℝ) - rate b (i+1))*h.ru i -
    (g i:ℝ)*h.ru (i+1)

lemma escapeInput (big : ∀ᶠ i in atTop, 8 ≤ b i) :
    ∀ᶠ i in atTop, 2*u i < b i^2 := by
  obtain ⟨N,hn⟩ := eventually_atTop.1
    (big.and (h.limit.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))))
  have step (i : ℕ) (hi : N ≤ i) : u (i+1) ≤ 2*u i ∧ 3*b i ≤ b (i+1) := by
    have e := Reduced263.consecutive (h.move i).2.1 (h.move i).2.2 (h.move (i+1)).2.1
    have t : g i*u (i+1) ≤ 2*u i := by
      exact_mod_cast (show (g i:ℝ)*u (i+1) ≤ 2*u i by
        rw [h.ru]; exact mul_le_mul_of_nonneg_right (hn i hi).2.le (by positivity))
    have f := Nat.mul_le_mul_left (b i+b (i+1)) t
    rw [← mul_assoc,← mul_assoc,e.symm] at f
    have a : b i^2 ≤ (b i+b (i+1))*2 := Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans f) (pos h i)
    exact ⟨(Nat.le_mul_of_pos_left _ (h.move i).1).trans t,by nlinarith [(hn i hi).1]⟩
  have bound (k : ℕ) : (k+1)*u (N+k) ≤ u N * b (N+k)^2 := by
    induction k with
    | zero =>
      simp only [Nat.zero_add,Nat.add_zero,one_mul]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by have := (hn N le_rfl).1; omega) _)
    | succ k ih =>
      obtain ⟨x,y⟩ := step (N+k) (by omega)
      rw [← Nat.add_assoc N k 1]
      calc
        _ ≤ (2*(k+1))*(2*u (N+k)) := Nat.mul_le_mul (by omega) x
        _ = 4*((k+1)*u (N+k)) := by ring
        _ ≤ 4*(u N*b (N+k)^2) := Nat.mul_le_mul_left _ ih
        _ = u N*(2*b (N+k))^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  filter_upwards [eventually_ge_atTop (N+2*u N)] with i hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := u N)
  calc
    _ = (2*u N)*u (N+k) := by ring
    _ < (k+1)*u (N+k) := Nat.mul_lt_mul_of_pos_right (by omega) (pos h _)
    _ ≤ _ := bound k

theorem sign (big : ∀ᶠ i in atTop, 8 ≤ b i) :
    ∀ᶠ i in atTop, (0 < delta b i ∧ 0 < gap b i) ∨ (delta b i < 0 ∧ gap b i < 0) := by
  have near := h.limit.eventually (Ioo_mem_nhds
    (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num))
  filter_upwards [escapeInput h big,h.escape.eventually (eventually_gt_atTop 1),near,
    (tendsto_add_atTop_nat 1).eventually near] with i large ui close next
  obtain ⟨rp,rt⟩ := Set.mem_Ioo.mp close
  have nd : -1 < delta b (i+1) ∧ delta b (i+1) < 1 := by
    change 0 < rate b (i+1) ∧ rate b (i+1) < 2 at next
    unfold delta; constructor <;> linarith
  have up : 0 < (u i:ℝ) := by exact_mod_cast pos h i
  have ub : 2*(u i:ℝ) < (b i:ℝ)^2 := by exact_mod_cast large
  have e := defect h i
  have ne : g i*u (i+1) ≠ u i := by
    intro eq
    have f := (h.move i).2.1
    rw [eq] at f
    have dv : u i ∣ v i := (Nat.dvd_add_left (dvd_refl _)).mp (f ▸ dvd_mul_left _ _)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) ui)
      ((h.data i).1 ▸ Nat.dvd_gcd (dvd_refl _) dv)
  rcases ne.lt_or_gt with lo | hi
  · have l : (g i:ℝ)*u (i+1)+1 ≤ u i := by exact_mod_cast lo
    rw [h.ru] at l
    have d : 1 ≤ (-delta b i)*u i := by unfold delta; linarith
    have neg : 0 < -delta b i := pos_of_mul_pos_left (by linarith : 0 < -delta b i*u i) up.le
    right
    refine ⟨by linarith,?_⟩
    by_contra! no
    have t : (0:ℝ) ≤ gap b i := by exact_mod_cast no
    have z := mul_lt_mul_of_pos_left ub neg
    nlinarith [mul_nonneg rp.le t,mul_lt_mul_of_pos_left nd.1 rp]
  · have l : (u i:ℝ)+1 ≤ (g i:ℝ)*u (i+1) := by exact_mod_cast hi
    rw [h.ru] at l
    have d : 1 ≤ delta b i*u i := by unfold delta; linarith
    have dp : 0 < delta b i := pos_of_mul_pos_left (by linarith : 0 < delta b i*u i) up.le
    left
    refine ⟨dp,?_⟩
    by_contra! no
    have t : (gap b i:ℝ) ≤ 0 := by exact_mod_cast no
    have z := mul_lt_mul_of_pos_left ub dp
    nlinarith [mul_nonpos_of_nonneg_of_nonpos rp.le t,mul_lt_mul_of_pos_left nd.2 rp]

theorem split (big : ∀ᶠ i in atTop, 8 ≤ b i) :
    (∀ᶠ i in atTop, 0 < delta b i ∧ 0 < gap b i) ∨
    ((∀ N : ℕ, ∃ i ≥ N, 0 < delta b i ∧ 0 < gap b i) ∧
     (∀ N : ℕ, ∃ i ≥ N, delta b i < 0 ∧ gap b i < 0)) := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 (sign h big)
  by_cases neg : ∀ N : ℕ, ∃ i ≥ N, delta b i < 0 ∧ gap b i < 0
  · right
    refine ⟨fun N => ?_,neg⟩
    let m := max M N
    obtain ⟨j,hj,low⟩ := Budget263.late u m
    refine ⟨j,by omega,(hm j (by omega)).resolve_right ?_⟩
    intro t
    have v := low (j+1) (by omega)
    have l := v.trans (Nat.le_mul_of_pos_left _ (h.move j).1)
    have z : (u j:ℝ) ≤ (g j:ℝ)*u (j+1) := by exact_mod_cast l
    rw [h.ru] at z
    have d : 0 ≤ delta b j := by
      unfold delta
      have up : 0 < (u j:ℝ) := by exact_mod_cast pos h j
      exact sub_nonneg.mpr (le_of_mul_le_mul_right (by simpa using z :
        (1:ℝ)*u j ≤ rate b j*u j) up)
    exact d.not_gt t.1
  push Not at neg
  obtain ⟨n,hn⟩ := neg
  exact Or.inl (eventually_atTop.2 ⟨max M n,fun i hi =>
    (hm i (by omega)).resolve_right (fun t => (hn i (by omega) t.1).not_gt t.2)⟩)

#print axioms centered
#print axioms carry
#print axioms defect
#print axioms sign
#print axioms split
end SylvesterBridge263
