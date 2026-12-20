import Scale

/-! Localized record version of Cook's CRT argument for Erdős 243.
Each step is charged at most the number of new heights below the cutoff. -/
namespace Records263
open Finset Filter

def peak (U : ℕ → ℕ) : ℕ → ℕ
  | 0 => U 0
  | n+1 => max (peak U n) (U (n+1))

def credit (U : ℕ → ℕ) (B Y i : ℕ) :=
  min (min Y (peak U (i+1)) - min Y (peak U i)) (U (i+1) - U i - B)

def score (U : ℕ → ℕ) (B Y m n : ℕ) := ∑ i ∈ Ico m n, credit U B Y i

theorem under (U : ℕ → ℕ) (n : ℕ) : U n ≤ peak U n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

/-- Only new heights count. Each selected progression point requires
a jump above B, including the first after a long fall. -/
theorem localBound (U : ℕ → ℕ) (B P S Y m n : ℕ) (mn : m ≤ n) (bp : B < P)
    (start : peak U m ≤ S+B)
    (bar : ∀ i ≥ m, ∀ t : ℕ, t ≡ S [MOD P] →
      t ≤ U i → U i ≤ t+B → U i < U (i+1) → U i+B < U (i+1)) :
    min Y (peak U n) ≤ S+B+P*score U B Y m n := by
  induction n, mn using Nat.le_induction with
  | base => simpa [score] using (min_le_right Y (peak U m)).trans start
  | succ i hi ih =>
    let t := S+P*score U B Y m i
    have old : min Y (peak U i) ≤ t+B := by unfold t; omega
    have z : score U B Y m (i+1) = score U B Y m i + credit U B Y i := by
      unfold score
      rw [sum_Ico_succ_top hi]
    rw [z,mul_add]
    suffices min Y (peak U (i+1)) ≤ t+B+P*credit U B Y i by unfold t at this; omega
    by_cases stop : min Y (peak U (i+1)) ≤ t+B
    · omega
    have h := under U i
    have next : t+B < U (i+1) := by rw [peak] at stop; omega
    have big : U i+B < U (i+1) := by
      by_cases low : t ≤ U i
      · exact bar i hi t (by simp [t,Nat.ModEq]) low (by omega) (by omega)
      · omega
    have unit : 0 < U (i+1) - U i - B := by omega
    have high := Nat.mul_le_mul_right (U (i+1)-U i-B) bp
    rw [Nat.succ_mul] at high
    have b := Nat.le_mul_of_pos_right B unit
    have pay := Nat.le_mul_of_pos_left
      (min Y (peak U (i+1))-min Y (peak U i)) (show 0 < P by omega)
    unfold credit
    have both : ∀ a c : ℕ, P * min a c = min (P*a) (P*c) := by
      intro a c
      rcases le_total a c with h | h
      · rw [min_eq_left h,min_eq_left (Nat.mul_le_mul_left P h)]
      · rw [min_eq_right h,min_eq_right (Nat.mul_le_mul_left P h)]
    rw [both]
    rw [peak] at pay ⊢
    omega

theorem progression (L U b : ℕ → ℕ) (m B : ℕ) (A : Finset ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1)) (pos : B < L m)
    (early : ∀ i ∈ A, i < m)
    (good : ∀ i ∈ A, B < b i ∧ (L i).Coprime (b i)) (many : B < A.card)
    (preserve : ∀ n ≥ m, U n < U (n+1) → ∀ d, d ∣ L n → d ∣ U n → d ∣ U (n+1)) :
    ∀ a ≥ m, ∀ n ≥ a, ∀ Y,
      min Y (peak U n) ≤ peak U a + L m + B + L m * score U B Y a n := by
  obtain ⟨r,block⟩ := TailScale.run L b B chain inc m A early good
  intro a ha n hn Y
  let S := peak U a + ((r + L m - peak U a % L m) % L m)
  have st : peak U a ≤ S := Nat.le_add_right _ _
  have top : S ≤ peak U a + L m := Nat.add_le_add_left (Nat.mod_lt _ (by omega)).le _
  have eq : S ≡ r [MOD L m] := by
    have x : peak U a ≡ peak U a % L m [MOD L m] := by simp [Nat.ModEq]
    have y := x.add (show (r + L m - peak U a % L m) % L m ≡
      r + L m - peak U a % L m [MOD L m] by simp [Nat.ModEq])
    rw [Nat.add_sub_of_le (by have := Nat.mod_lt (peak U a) (show 0 < L m by omega); omega)] at y
    exact y.trans (by simp [Nat.ModEq])
  apply le_trans (localBound U B (L m) S Y a n hn pos (by omega) _)
  · omega
  intro i hi t ht l h rise
  obtain ⟨d,big,v,x⟩ := block t (ht.trans eq) (U i-t) (by omega)
  rw [Nat.add_sub_of_le l] at x
  have y := preserve i (by omega) rise d (v.trans (chain m i (by omega))) x
  have := Nat.le_of_dvd (show 0 < U (i+1)-U i by omega) (Nat.dvd_sub y x)
  omega

theorem nearLast (L U b : ℕ → ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1)) (pos : ∀ i, 0 < L i)
    (large : Tendsto b atTop atTop) (grow : Tendsto U atTop atTop)
    (rise : ∀ᶠ i in atTop, U i < U (i+1) →
      (L i).Coprime (b i) ∧ ∀ d, d ∣ L i → d ∣ U i → d ∣ U (i+1)) (B : ℕ) :
    (∃ C : ℕ, ∀ᶠ N in atTop, ∃ i ≥ N, U i ≤ U N+C ∧ U i+B < U (i+1) ∧ ∀ j > i, U i < U j) ∧
    ∃ m P, B < P ∧ (∀ a ≥ m, ∀ n ≥ a, ∀ Y,
      min Y (peak U n) ≤ peak U a + P + B + P * score U B Y a n) ∧
      ∀ a ≥ m, ∀ n ≥ a, U n ≤ U a + P+B +
        P * score (fun i => U (max a i)) B (U n) a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (rise.and (large.eventually (eventually_gt_atTop B)))
  have many (k : ℕ) : ∃ m ≥ N, ∃ A : Finset ℕ, k ≤ A.card ∧
      (∀ i ∈ A, i < m) ∧ (∀ i ∈ A, B < b i ∧ (L i).Coprime (b i)) := by
    induction k with
    | zero => exact ⟨N,le_rfl,∅,by simp⟩
    | succ k ih =>
      obtain ⟨m,hm,A,size,earlier,ok⟩ := ih
      have ex : ∃ i ≥ m, U i < U (i+1) := by
        by_contra! h
        have upper (i : ℕ) (hi : m ≤ i) : U i ≤ U m := by
          induction i, hi using Nat.le_induction with
          | base => exact le_rfl
          | succ i hi ih => exact (h i hi).trans ih
        obtain ⟨i,l,r⟩ := ((eventually_ge_atTop m).and
          (grow.eventually (eventually_gt_atTop (U m)))).exists
        exact r.not_ge (upper i l)
      obtain ⟨i,hi,e⟩ := ex
      have ni : i ∉ A := fun h => hi.not_gt (earlier i h)
      obtain ⟨d,q⟩ := hN i (hm.trans hi)
      refine ⟨i+1,by omega,insert i A,by rw [card_insert_of_notMem ni]; omega,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | v
        · omega
        · exact (earlier j v).trans_le (by omega)
      · intro j hj
        rcases mem_insert.mp hj with rfl | v
        · exact ⟨q,(d e).1⟩
        · exact ok j v
  obtain ⟨m,hm,A,h,early,ok⟩ := many (B+1)
  have l := Nat.le_of_dvd (pos _) (inc m)
  have p := (hN m hm).2.trans_le l
  have past := fun i hi => (early i hi).trans (Nat.lt_succ_self m)
  constructor
  · obtain ⟨r,block⟩ := TailScale.run L b B chain inc (m+1) A past ok
    let P := L (m+1)
    have pp : 0 < P := pos _
    refine ⟨P+B,?_⟩
    filter_upwards [eventually_ge_atTop (m+1)] with a ha
    let t := U a + ((r + P - U a % P) % P)
    have ta : U a ≤ t := Nat.le_add_right _ _
    have top : t ≤ U a + P := Nat.add_le_add_left (Nat.mod_lt _ pp).le _
    have eq : t ≡ r [MOD P] := by
      have x : U a ≡ U a % P [MOD P] := by simp [Nat.ModEq]
      have y := x.add (show (r + P - U a % P) % P ≡ r + P - U a % P [MOD P] by simp [Nat.ModEq])
      rw [Nat.add_sub_of_le (by have := Nat.mod_lt (U a) pp; omega)] at y
      exact y.trans (by simp [Nat.ModEq])
    have ex : ∃ k, ∀ j ≥ k, t+B < U j := eventually_atTop.1
      (grow.eventually (eventually_gt_atTop (t+B)))
    classical
    have start := Nat.find_spec ex
    have z : a < Nat.find ex := lt_of_not_ge fun ge => (start a ge).not_ge (by omega)
    have fail := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    push Not at fail
    obtain ⟨i,lo,up⟩ := fail
    have ie : i < Nat.find ex := lt_of_not_ge fun ge => (start i ge).not_ge up
    have pastI (j : ℕ) (ji : i < j) : t+B < U j := start j (by omega)
    have im : m < i := by omega
    refine ⟨i,by omega,by omega,?_,fun j ji => up.trans_lt (pastI j ji)⟩
    have hi := pastI (i+1) (by omega)
    by_cases small : U i < t
    · omega
    obtain ⟨d,big,v,x⟩ := block t eq (U i-t) (by omega)
    rw [Nat.add_sub_of_le (by omega : t ≤ U i)] at x
    have y := ((hN i (by omega)).1 (show U i < U (i+1) by omega)).2 d
      (v.trans (chain (m+1) i im)) x
    have := Nat.le_of_dvd (show 0 < U (i+1)-U i by omega) (Nat.dvd_sub y x)
    omega
  refine ⟨m+1,L (m+1),p,progression L U b _ B A chain inc p past ok h
    (fun i hi e => ((hN i (by omega)).1 e).2),?_⟩
  intro a ha n hn
  let V := fun i => U (max a i)
  have pres (i : ℕ) (hi : m+1 ≤ i) (e : V i < V (i+1)) :
      ∀ d, d ∣ L i → d ∣ V i → d ∣ V (i+1) := by
    have l : a ≤ i := by
      by_contra! h
      simp [V,max_eq_left h.le,max_eq_left (show i+1 ≤ a by omega)] at e
    simp only [V,max_eq_right l,max_eq_right (show a ≤ i+1 by omega)] at e ⊢
    exact ((hN i (by omega)).1 e).2
  have peakA (i : ℕ) (l : i ≤ a) : peak V i = U a := by
    induction i with
    | zero => simp [peak,V]
    | succ i ih => rw [peak,ih (by omega)]; simp [V,max_eq_left l]
  have z := progression L V b _ B A chain inc p past ok h pres a ha n hn (U n)
  have vv : U n ≤ peak V n := by simpa [V,max_eq_right hn] using under V n
  rw [min_eq_left vv,peakA a le_rfl] at z
  exact z

theorem withLast (L U b : ℕ → ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1)) (pos : ∀ i, 0 < L i)
    (large : Tendsto b atTop atTop) (grow : Tendsto U atTop atTop)
    (rise : ∀ᶠ i in atTop, U i < U (i+1) →
      (L i).Coprime (b i) ∧ ∀ d, d ∣ L i → d ∣ U i → d ∣ U (i+1)) (B : ℕ) :
    (∀ N : ℕ, ∃ i ≥ N, U i + B < U (i+1) ∧ (∀ j > i, U i < U j)) ∧
    ∃ m P, B < P ∧ (∀ a ≥ m, ∀ n ≥ a, ∀ Y,
      min Y (peak U n) ≤ peak U a + P + B + P * score U B Y a n) ∧
      ∀ a ≥ m, ∀ n ≥ a, U n ≤ U a + P+B +
        P * score (fun i => U (max a i)) B (U n) a n := by
  obtain ⟨⟨_,near⟩,other⟩ := nearLast L U b chain inc pos large grow rise B
  refine ⟨fun n => ?_,other⟩
  obtain ⟨a,ha,i,hi,_,jump,last⟩ := ((eventually_ge_atTop n).and near).exists
  exact ⟨i,ha.trans hi,jump,last⟩

theorem density (L U b : ℕ → ℕ)
    (chain : ∀ i j, i ≤ j → L i ∣ L j)
    (inc : ∀ i, b i ∣ L (i+1)) (pos : ∀ i, 0 < L i)
    (large : Tendsto b atTop atTop) (grow : Tendsto U atTop atTop)
    (rise : ∀ᶠ i in atTop, U i < U (i+1) →
      (L i).Coprime (b i) ∧ ∀ d, d ∣ L i → d ∣ U i → d ∣ U (i+1)) (B : ℕ) :
    ∃ m P, B < P ∧ (∀ a ≥ m, ∀ n ≥ a, ∀ Y,
      min Y (peak U n) ≤ peak U a + P + B + P * score U B Y a n) ∧
      ∀ a ≥ m, ∀ n ≥ a, U n ≤ U a + P+B +
        P * score (fun i => U (max a i)) B (U n) a n := by
  exact (withLast L U b chain inc pos large grow rise B).2

#print axioms nearLast
#print axioms withLast
#print axioms localBound
#print axioms progression
#print axioms density
end Records263
