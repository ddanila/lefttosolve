import Reduced

/-! Accounting across a whole prefix. A square is charged once even if
the same factor is hit in several overlapping windows. -/
namespace Cumulative263
open Finset

private theorem combine (S : Finset ℕ) (d : ℕ → ℕ) (W : ℕ)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d i).Coprime (d j))
    (each : ∀ i ∈ S, d i ∣ W) : (∏ i ∈ S, d i) ∣ W := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have sub := subset_insert i S
    have cp : (d i).Coprime (∏ j ∈ S, d j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj =>
        pair i (mem_insert_self _ _) j (sub hj) (by rintro rfl; contradiction)
    exact cp.mul_dvd_of_dvd_of_dvd (each i (mem_insert_self _ _))
      (ih (fun a ha b hb => pair a (sub ha) b (sub hb)) (fun a ha => each a (sub ha)))

/-- All but fewer than K blocks of the starting denominator must be
paid for. B bounds the product of any fewer than K blocks. -/
theorem accumulated (b u v g d : ℕ → ℕ) (m n K B : ℕ) (mn : m ≤ n)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (vp : 0 < v m) (gp : ∀ i, 0 < g i)
    (gain : u m + v m ≤ u n)
    (slow : ∀ j, m ≤ j → j < n → u (j+1) ≤ u j + K)
    (S : Finset ℕ) (prodS : ∏ i ∈ S, d i = v m)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d i).Coprime (d j))
    (cap : ∀ T : Finset ℕ, T ⊆ S → T.card < K → (∏ i ∈ T, d i) ≤ B) :
    (v m)^2 ≤ B^2 * ∏ j ∈ Ico m n, g j := by
  classical
  let G := ∏ j ∈ Ico m n, g j
  let T := S.filter fun i => ¬ d i ^ 2 ∣ G
  have sub : T ⊆ S := filter_subset _ _
  have dv (i : ℕ) (hi : i ∈ S) : d i ∣ v m :=
    prodS ▸ dvd_prod_of_mem d hi
  have card : T.card < K := by
    by_contra! h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin K) ≤ Fintype.card T by simpa using h)
    let p (i : ℕ) := if hi : i < K then d (f ⟨i,hi⟩).val else 1
    have inc (i : ℕ) (hi : i < K) : p i ∣ v m := by
      rw [show p i = _ from dif_pos hi]
      exact dv _ (sub (f ⟨i,hi⟩).property)
    have pc (i : ℕ) (hi : i < K) (j : ℕ) (hj : j < K) (ij : i ≠ j) :
        (p i).Coprime (p j) := by
      unfold p
      rw [dif_pos hi, dif_pos hj]
      exact pair _ (sub (f ⟨i,hi⟩).property) _ (sub (f ⟨j,hj⟩).property)
        (fun e => ij (congrArg Fin.val (f.injective (Subtype.ext e))))
    have total := combine (range K) p (v m)
      (fun i hi j hj => pc i (mem_range.mp hi) j (mem_range.mp hj))
      (fun i hi => inc i (mem_range.mp hi))
    obtain ⟨i,hi,cost⟩ := Reduced263.budget b u v g p m n K mn cop num den
      (fun i hi => Nat.pos_of_dvd_of_pos (inc i hi) vp) inc pc
      ((Nat.add_le_add_left (Nat.le_of_dvd vp total) _).trans gain) slow
    unfold p at cost
    rw [dif_pos hi] at cost
    exact (mem_filter.mp (f ⟨i,hi⟩).property).2 cost
  have good : (∏ i ∈ S \ T, d i ^ 2) ∣ G := by
    apply combine
    · intro i hi j hj ij
      exact ((pair i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 ij).pow_left 2).pow_right 2
    · intro i hi
      obtain ⟨ins,out⟩ := mem_sdiff.mp hi
      by_contra bad
      exact out (mem_filter.mpr ⟨ins,bad⟩)
  rw [prod_pow] at good
  have bound := Nat.le_of_dvd (show 0 < G from prod_pos fun i _ => gp i) good
  have eq := prod_sdiff sub (f := d)
  rw [← prodS, ← eq, mul_pow, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (cap T sub card) _) bound

/-- Assign each prime power of V to one input having that power.
The split works without factoring any of the inputs numerically. -/
theorem splitLCM (S : Finset ℕ) (f : ℕ → ℕ) (fp : ∀ i, 0 < f i) (V : ℕ)
    (div : V ∣ S.lcm f) :
    ∃ d : ℕ → ℕ, (∏ i ∈ S, d i) = V ∧ (∀ i ∈ S, d i ∣ f i) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (d i).Coprime (d j) := by
  induction S using Finset.induction_on generalizing V with
  | empty =>
    have : V = 1 := Nat.eq_one_of_dvd_one (by simpa using div)
    exact ⟨fun _ => 1,by simp [this]⟩
  | @insert i S hi ih =>
    have lp : S.lcm f ≠ 0 := lcm_ne_zero_iff.mpr fun j _ => (fp j).ne'
    rw [lcm_insert] at div
    change V ∣ Nat.lcm (f i) (S.lcm f) at div
    rw [← Nat.factorizationLCMLeft_mul_factorizationLCMRight (fp i).ne' lp] at div
    obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul div
    have xy : x.Coprime y :=
      ((Nat.coprime_factorizationLCMLeft_factorizationLCMRight _ _).coprime_dvd_left hx).coprime_dvd_right hy
    obtain ⟨d,dy,df,pair⟩ := ih y (hy.trans (Nat.factorizationLCMRight_dvd_right _ _))
    let e := fun j => if j = i then x else d j
    have ei : e i = x := by simp [e]
    have old (j : ℕ) (hj : j ∈ S) : e j = d j := if_neg (by rintro rfl; contradiction)
    have cp (j : ℕ) (hj : j ∈ S) : x.Coprime (d j) :=
      xy.coprime_dvd_right (dy ▸ dvd_prod_of_mem d hj)
    refine ⟨e,?_,?_,?_⟩
    · rw [prod_insert hi,ei,prod_congr rfl old,dy]
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · rw [ei]; exact hx.trans (Nat.factorizationLCMLeft_dvd_left _ _)
      · rw [old j h]; exact df j h
    · intro j hj k hk jk
      rcases mem_insert.mp hj with rfl | a <;> rcases mem_insert.mp hk with rfl | b
      · contradiction
      · rw [ei,old _ b]; exact cp _ b
      · rw [old _ a,ei]; exact (cp _ a).symm
      · rw [old _ a,old _ b]; exact pair _ a _ b jk

private theorem topProduct (S T H : Finset ℕ) (f : ℕ → ℕ) (A : ℕ)
    (sub : T ⊆ S) (card : T.card ≤ H.card) (pos : 0 < A)
    (low : ∀ i ∈ S, i ∉ H → f i ≤ A) (high : ∀ i ∈ H, A ≤ f i) :
    (∏ i ∈ T, f i) ≤ ∏ i ∈ H, f i := by
  have cnt : (T \ H).card ≤ (H \ T).card := by
    rw [card_sdiff,card_sdiff,inter_comm T H]
    omega
  have le : (∏ i ∈ T \ H, f i) ≤ ∏ i ∈ H \ T, f i := by
    calc
      _ ≤ ∏ _i ∈ T \ H, A := prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi =>
        low i (sub (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2)
      _ ≤ ∏ _i ∈ H \ T, A := by simp only [prod_const]; exact Nat.pow_le_pow_right pos cnt
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => high i (mem_sdiff.mp hi).1
  have eq : T \ (T ∩ H) = T \ H := by ext; simp
  have eq' : H \ (T ∩ H) = H \ T := by ext; simp
  have a := prod_sdiff (inter_subset_left (s₁ := T) (s₂ := H)) (f := f)
  have b := prod_sdiff (inter_subset_right (s₁ := T) (s₂ := H)) (f := f)
  rw [eq] at a
  rw [eq'] at b
  rw [← a,← b]
  exact Nat.mul_le_mul_right _ le

/-- Only the K-1 largest prefix inputs may escape the square charge. -/
theorem prefixCost (b u v g f : ℕ → ℕ) (m n K A : ℕ) (mn : m ≤ n)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (vp : 0 < v m) (gp : ∀ i, 0 < g i)
    (gain : u m + v m ≤ u n)
    (slow : ∀ j, m ≤ j → j < n → u (j+1) ≤ u j + K)
    (S H : Finset ℕ) (fp : ∀ i, 0 < f i) (dv : v m ∣ S.lcm f)
    (size : K ≤ H.card + 1) (pos : 0 < A)
    (low : ∀ i ∈ S, i ∉ H → f i ≤ A) (high : ∀ i ∈ H, A ≤ f i) :
    (v m)^2 ≤ (∏ i ∈ H, f i)^2 * ∏ j ∈ Ico m n, g j := by
  obtain ⟨d,eq,df,pair⟩ := splitLCM S f fp (v m) dv
  apply accumulated b u v g d m n K _ mn cop num den vp gp gain slow S eq pair
  intro T sub card
  exact (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => Nat.le_of_dvd (fp i) (df i (sub hi)))).trans
    (topProduct S T H f A sub (by omega) pos low high)

def inputs (v₀ : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => v₀
  | i+1 => b i

theorem prefixDiv (b u v g : ℕ → ℕ) (m : ℕ)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1)) (gp : ∀ i, 0 < g i) :
    v m ∣ (range (m+1)).lcm (inputs (v 0) b) := by
  let L := (range (m+1)).lcm (inputs (v 0) b)
  have div : ∀ i ≤ m, v i ∣ L := by
    intro i
    induction i with
    | zero =>
      intro _
      exact dvd_lcm (f := inputs (v 0) b) (b := 0) (mem_range.mpr (by omega))
    | succ i ih =>
      intro im
      have db : b i ∣ L :=
        dvd_lcm (f := inputs (v 0) b) (b := i+1) (mem_range.mpr (by omega))
      obtain ⟨k,hk⟩ := ih (by omega)
      obtain ⟨l,hl⟩ := db
      have eq : L*u (i+1) + v (i+1)*l = v (i+1)*k*u i := by
        apply Nat.eq_of_mul_eq_mul_left (gp i)
        calc
          _ = L*(g i*u (i+1)) + b i*v i*l := by rw [den]; ring
          _ = L*(v i + g i*u (i+1)) := by rw [hl]; ring
          _ = _ := by rw [← num,hk,← mul_assoc,← mul_assoc,← mul_assoc,← den]; ring
      apply (cop (i+1)).symm.dvd_of_dvd_mul_right
      apply (Nat.dvd_add_left (dvd_mul_right (v (i+1)) l)).mp
      rw [eq]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact div m le_rfl

def dy (n : ℕ) : ℕ := 2^2^n

private theorem productBound (b : ℕ → ℕ) (q s m : ℕ) (sm : s ≤ m)
    (up : ∀ i ≥ s, b i ≤ 2*dy i) :
    (∏ i ∈ Ico (s+1) (m+1), inputs q b i)*dy s ≤ 2^(m-s)*dy m := by
  induction m, sm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have sq : dy (m+1) = dy m ^ 2 := by unfold dy; rw [pow_succ 2 m,pow_mul]
    rw [prod_Ico_succ_top (Nat.succ_le_succ hm),inputs, mul_right_comm,
      show m+1-s = m-s+1 by omega, pow_succ _ (m-s),sq]
    exact (Nat.mul_le_mul ih (up m hm)).trans_eq (by ring)

/-- With K = m-s+1, the forced cancellation on [m,n) is at least
(2^(2^s)/2^(K-1))^2. The threshold A separates the last K-1 inputs. -/
theorem dyadic (b u v g : ℕ → ℕ) (s m n A : ℕ) (sm : s ≤ m) (mn : m ≤ n)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (bp : ∀ i, 0 < b i) (gp : ∀ i, 0 < g i)
    (v0 : 0 < v 0) (vm : dy m ≤ v m)
    (gain : u m + v m ≤ u n)
    (slow : ∀ j, m ≤ j → j < n → u (j+1) ≤ u j + (m-s+1))
    (ap : 0 < A) (early : ∀ i ≤ s, inputs (v 0) b i ≤ A)
    (late : ∀ i ≥ s, A ≤ b i) (up : ∀ i ≥ s, b i ≤ 2*dy i) :
    (dy s)^2 ≤ (2^(m-s))^2 * ∏ j ∈ Ico m n, g j := by
  let f := inputs (v 0) b
  let H := Ico (s+1) (m+1)
  have fp : ∀ i, 0 < f i := by rintro (_|i); exact v0; exact bp i
  have pos : 0 < dy m := by unfold dy; positivity
  have cost := prefixCost b u v g f m n (m-s+1) A mn cop num den (pos.trans_le vm)
    gp gain slow (range (m+1)) H fp (prefixDiv b u v g m cop num den gp)
    (by simp [H]) ap (by
      intro i hi h
      simp only [H,mem_range,mem_Ico] at hi h
      exact early i (by omega))
    (by
      rintro (_|i) h
      · simp [H] at h
      · exact late i (Nat.le_of_succ_le_succ (mem_Ico.mp h).1))
  let G := ∏ j ∈ Ico m n, g j
  apply le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    _ ≤ (dy s)^2 * (v m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vm _)
    _ ≤ (dy s)^2 * ((∏ i ∈ H, f i)^2 * G) := Nat.mul_le_mul_left _ cost
    _ = ((∏ i ∈ H, f i)*dy s)^2 * G := by ring
    _ ≤ (2^(m-s)*dy m)^2 * G := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (productBound b (v 0) s m sm up) 2)
    _ = _ := by unfold G; ring

#print axioms prefixCost
#print axioms dyadic
end Cumulative263
