import PlateauBound

/-! Quadratic upper growth forces an exact quadratic on the positive branch. -/
namespace PlateauTail263
open Filter Topology Plateau263 PlateauBound263 DefectLimit263

variable {X : ℕ → ℕ} {m i : ℕ}

lemma lower (g : ∀ j ≥ m, Good X j) (hi : 4*m+4 ≤ i) :
    (i:ℤ)^2 ≤ 144*X (i/2) := by
  have a := CurveGrowth263.quadratic (g m le_rfl).1
    (fun j l => ⟨(g j l).2.1,(g j l).2.2.2.2.2.2⟩) (i/2-m)
  rw [Nat.add_sub_of_le (by omega : m ≤ i/2)] at a
  exact_mod_cast (show i^2 ≤ 144*X (i/2) by
    nlinarith [Nat.pow_le_pow_left (show i ≤ 4*(i/2-m+2) by omega) 2])

lemma travel (g : ∀ j ≥ m, Good X j) (hi : m ≤ i) :
    ((i-m:ℕ):ℤ)*X m*D X i ≤ (X i:ℤ)^2 := by
  have dec (k : ℕ) (mk : m ≤ k) (ki : k ≤ i) : rise X i ≤ rise X k := by
    clear hi
    induction i,ki using Nat.le_induction with
    | base => exact le_rfl
    | succ i ki ih =>
      have x := (g i (by omega)).1
      have y := (g (i+1) (by omega)).1
      refine le_trans ?_ ih
      unfold rise
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (show X (i+2)*X i ≤ X (i+1)*X (i+1) by
        rw [mul_comm,← sq]; exact (g i (by omega)).2.2.2.1.le)
  have dp : 0 ≤ D X i := by
    have := (g i hi).2.1
    unfold D
    omega
  have t (k : ℕ) (mk : m ≤ k) (ki : k ≤ i) :
      ((k-m:ℕ):ℤ)*X m*D X i ≤ ((X k:ℤ)-X m)*X i := by
    induction k,mk using Nat.le_induction with
    | base => simp
    | succ k mk ih =>
      have a := (g k mk).1
      have b := (g i hi).1
      have r := (div_le_div_iff₀ (by positivity : 0 < (X i:ℝ))
        (by positivity : 0 < (X k:ℝ))).mp (dec k mk (by omega))
      have v : (X (i+1):ℤ)*X k ≤ (X (k+1):ℤ)*X i := by exact_mod_cast r
      have w : (X m:ℤ) ≤ X k := by have := grows g mk; omega
      have u := mul_le_mul_of_nonneg_right w dp
      rw [Nat.succ_sub mk,Nat.cast_succ]
      specialize ih (by omega)
      unfold D at u ih ⊢
      linarith
  linarith [t i hi le_rfl,show 0 ≤ (X m:ℤ)*X i by positivity]

lemma linear (g : ∀ j ≥ m, Good X j) (hi : 4*m+4 ≤ i) {C : ℤ}
    (cap : (X i:ℤ) ≤ C*i^2) : D X i ≤ 288*C^2*i := by
  have u := lower g hi
  have a := travel (m := i/2) (fun j l => g j (by omega)) (show i/2 ≤ i by omega)
  have v : (i:ℤ) ≤ 2*((i-i/2:ℕ):ℤ) := by omega
  have dp : 0 ≤ D X i := by
    have := (g i (by omega)).2.1
    unfold D
    omega
  have ip : 0 < (i:ℤ) := by omega
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (i:ℤ)^3 by positivity)
  have w := mul_le_mul_of_nonneg_right (mul_le_mul v u (by positivity) (by positivity)) dp
  linarith [pow_le_pow_left₀ (by positivity) cap 2]

lemma freeze {f : ℕ → ℤ} {B : ℤ} (h : ∀ᶠ i in atTop, f i ≤ f (i+1) ∧ f i ≤ B) :
    ∃ n, ∀ j ≥ n, f j = f n := by
  classical
  obtain ⟨m,l⟩ := eventually_atTop.1 h
  have q : ∃ k : ℕ, ∃ i ≥ m, (B-f i).toNat = k := ⟨_,m,le_rfl,rfl⟩
  obtain ⟨n,mn,a⟩ := Nat.find_spec q
  refine ⟨n,fun j nj => ?_⟩
  have r := Nat.find_min' q (show ∃ i ≥ m, (B-f i).toNat = (B-f j).toNat from
    ⟨j,by omega,rfl⟩)
  have t : f n ≤ f j := by
    clear r
    induction j,nj using Nat.le_induction with
    | base => exact le_rfl
    | succ j nj ih => exact ih.trans (l j (by omega)).1
  have := (l j (by omega)).2
  omega

theorem rigid (h : ∀ᶠ i in atTop, Good X i) {C : ℤ}
    (cap : ∀ᶠ i in atTop, (X i:ℤ) ≤ C*i^2) :
    ∃ n, ∀ k : ℕ, 2*(X (n+k):ℤ) = E X n*k^2+(2*D X n-E X n)*k+2*X n := by
  obtain ⟨m,g⟩ := eventually_atTop.1 h
  let K := 288*C^2
  have kp : 0 ≤ K := by unfold K; positivity
  have bounds : ∀ᶠ i in atTop, 82*D X i^3 ≤ (X i:ℤ)^2 ∧ E X i ≤ 144*K^2 := by
    filter_upwards [cap,eventually_ge_atTop (4*m+4),
      eventually_ge_atTop (82*144^2*K^3).toNat] with i c hi l
    have t : D X i ≤ K*i := linear g hi c
    have d : 0 ≤ D X i := by
      have := (g i (by omega)).2.1
      unfold D
      omega
    have a : (i:ℤ)^2 ≤ 144*X i := by
      have w := grows (m := i/2) (i := i) (fun j u => g j (by omega)) (by omega)
      have := lower g hi
      omega
    have b : 82*144^2*K^3 ≤ (i:ℤ) := by omega
    constructor
    · linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (i:ℤ)^3 by positivity),
        pow_le_pow_left₀ d t 3,pow_le_pow_left₀ (by positivity) a 2]
    · have f := (g i (by omega)).2.2.2.1
      have z : (X i:ℤ)*X (i+2) < (X (i+1):ℤ)^2 := by exact_mod_cast f
      have u : E X i*X i ≤ D X i^2 := by unfold E D; linarith
      apply le_of_mul_le_mul_right _ (show 0 < (X i:ℤ) by exact_mod_cast (g i (by omega)).1)
      linarith only [u,pow_le_pow_left₀ d t 2,mul_le_mul_of_nonneg_left a (sq_nonneg K)]
  have e := stable h (bounds.mono fun _ a => a.1)
  obtain ⟨n,w⟩ := freeze ((e.and bounds).mono fun _ a => ⟨a.1.1,a.2.2⟩)
  refine ⟨n,fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have u := (run (m := n) (L := k+1) (fun j _ => w (n+j) (by omega)) k (by omega)).2
    rw [← Nat.add_assoc]
    push_cast
    unfold D at u ih ⊢
    linarith

#print axioms lower
#print axioms travel
#print axioms linear
#print axioms freeze
#print axioms rigid
end PlateauTail263
