import OriginBudget

/-! All finite cluster values lie on one rational grid and are approached
strictly from above, even after dividing out prefix repetitions. -/
namespace OriginGrid263
open Filter Topology OriginSignal263 ReducedSeries263 Orbit263

def P (b : ℕ → ℕ) (n : ℕ) := ∏ j ∈ Finset.range n, b j
def L (b : ℕ → ℕ) (n : ℕ) := (Finset.range n).lcm b
noncomputable def value (b : ℕ → ℕ) (n : ℕ) := signal b n / repetition b n

lemma cancel {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (i : ℕ) :
    value b i = (L b i:ℝ)/b i * H b i := by
  have pp : 0 < P b i := Finset.prod_pos fun i _ => hb i
  have lp : 0 < L b i := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have := hb i
  change (((P b i:ℝ)/b i)*H b i)/((P b i:ℝ)/L b i) = _
  field_simp

lemma one {b : ℕ → ℕ} (hb : ∀ i, 0 < b i) (i : ℕ) : 1 ≤ repetition b i := by
  have lp : 0 < (Finset.range i).lcm b := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  unfold repetition
  apply (one_le_div (by exact_mod_cast lp : (0:ℝ) < (Finset.range i).lcm b)).mpr
  exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun j _ => hb j)
    (Finset.lcm_dvd fun j hj => Finset.dvd_prod_of_mem b hj)

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include o hb lim

theorem clearPrefix (n : ℕ) :
    (P b n:ℤ) ∣ (L b n:ℤ)*X n := by
  have aux (i : ℕ) (l : i ≤ n) : (P b i:ℤ) ∣ (L b n:ℤ)*X i := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      obtain ⟨z,h⟩ := ih (by omega)
      have d : b i ∣ L b n := Finset.dvd_lcm (f := b) (Finset.mem_range.mpr (by omega))
      obtain ⟨t,u⟩ := d
      have e := OriginFloor263.origin o i
      rw [OriginFloor263.exactOrigin o hb lim] at e
      change (b i:ℤ)*X i-X (i+1) = q*(P b i:ℤ) at e
      refine ⟨z-q*t,?_⟩
      rw [show P b (i+1) = P b i*b i from Finset.prod_range_succ _ _,Nat.cast_mul]
      have k : (L b n:ℤ) = (b i:ℤ)*t := by exact_mod_cast u
      linear_combination -(L b n:ℤ)*e + (b i:ℤ)*h - (q:ℤ)*P b i*k
  exact aux n le_rfl

theorem lattice (i : ℕ) : ∃ z : ℤ, (change X i:ℝ) / repetition b i = z := by
  have d (k : ℕ) : (P b i:ℤ) ∣ (L b i:ℤ)*X (i+k) := by
    induction k with
    | zero => exact clearPrefix o hb lim i
    | succ k ih =>
      have e := OriginFloor263.origin o (i+k)
      rw [OriginFloor263.exactOrigin o hb lim] at e
      have a : P b i ∣ P b (i+k) :=
        Finset.prod_dvd_prod_of_subset _ _ b (Finset.range_mono (by omega))
      have c : (P b i:ℤ) ∣ (P b (i+k):ℤ) := by exact_mod_cast a
      have v := dvd_sub (dvd_mul_of_dvd_right ih (b (i+k):ℤ))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right c (q:ℤ)) (L b i:ℤ))
      convert v using 1 <;> try rfl
      unfold P
      linear_combination -(L b i:ℤ)*e
  have a : (P b i:ℤ) ∣ (L b i:ℤ)*change X i := by
    unfold change Plateau263.E Plateau263.D
    simp only [mul_sub]
    exact dvd_sub (dvd_sub (dvd_sub (d 3) (d 2)) (dvd_sub (d 2) (d 1)))
      (dvd_sub (dvd_sub (d 2) (d 1)) (dvd_sub (d 1) (d 0)))
  obtain ⟨z,w⟩ := a
  refine ⟨z,?_⟩
  have pp : 0 < P b i := Finset.prod_pos fun j _ => hb j
  have lp : 0 < L b i := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  change (change X i:ℝ)/((P b i:ℝ)/L b i) = _
  field_simp
  have e : (L b i:ℝ)*change X i = (P b i:ℝ)*z := by exact_mod_cast w
  linarith

theorem cluster {f : ℕ → ℕ} (sub : Tendsto f atTop atTop) {a : ℝ}
    (conv : Tendsto (fun j => value b (f j)) atTop (𝓝 a)) :
    (∃ z : ℤ, (q:ℝ)*a = z) ∧ ∀ᶠ j in atTop, a < value b (f j) := by
  choose z hz using lattice o hb lim
  have close : Tendsto (fun i => (z i:ℝ)-q*value b i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp (error o hb))
    filter_upwards with i
    rw [← hz,Real.norm_eq_abs,Real.norm_eq_abs,value,← mul_div_assoc,← sub_div,abs_div,
      abs_of_pos (weightPos hb i)]
    exact div_le_self (abs_nonneg _) (one hb i)
  have w := (close.comp sub).add (conv.const_mul (q:ℝ))
  have t : Tendsto (fun j => (z (f j):ℝ)) atTop (𝓝 ((q:ℝ)*a)) := by
    rw [zero_add] at w
    exact w.congr' (Eventually.of_forall fun j => sub_add_cancel _ _)
  obtain ⟨v,e⟩ := Real.isClosed_range_intCast.mem_of_tendsto t
    (Eventually.of_forall fun j => Set.mem_range_self (z (f j)))
  refine ⟨⟨v,e.symm⟩,?_⟩
  filter_upwards [sub.eventually (OriginFloor263.floor o hb lim),
    t.eventually (lt_mem_nhds (show (v:ℝ)-1 < q*a by linarith))] with j h u
  change (v:ℝ)-1 < z (f j) at u
  have l : v-1 < z (f j) := by exact_mod_cast u
  have k : (v:ℝ) ≤ z (f j) := by exact_mod_cast (show v ≤ z (f j) by omega)
  apply lt_of_mul_lt_mul_left _ o.qp.le
  rw [← e]
  apply k.trans_lt
  rw [← hz,value,← mul_div_assoc]
  exact div_lt_div_of_pos_right h.1 (weightPos hb _)

omit o in
theorem necessary (rat : ¬ Irrational (∑' n, (1:ℝ) / b n)) :
    ∃ k : ℕ, 0 < k ∧ ∀ f : ℕ → ℕ, Tendsto f atTop atTop → ∀ a : ℝ,
      Tendsto (fun j => value b (f j)) atTop (𝓝 a) →
      (∃ z : ℤ, (k:ℝ)*a = z) ∧ ∀ᶠ j in atTop, a < value b (f j) := by
  obtain ⟨k,Y,g,r,h⟩ := data b hb lim rat
  exact ⟨k,by exact_mod_cast h.qp,fun _ t _ u => cluster h hb lim t u⟩

omit o in
theorem irrational {f : ℕ → ℕ} (sub : Tendsto f atTop atTop) {a : ℝ}
    (conv : Tendsto (fun j => value b (f j)) atTop (𝓝 a))
    (below : ∃ᶠ j in atTop, value b (f j) ≤ a) :
    Irrational (∑' n, (1:ℝ) / b n) := by
  by_contra rat
  obtain ⟨_,_,h⟩ := necessary hb lim rat
  exact below ((h f sub a conv).2.mono fun _ t => not_le.mpr t)

#print axioms cancel
#print axioms one
#print axioms clearPrefix
#print axioms lattice
#print axioms cluster
#print axioms necessary
#print axioms irrational
end OriginGrid263
