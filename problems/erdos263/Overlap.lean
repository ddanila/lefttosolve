import WordTest
import Ancestors

/-! Compactness for overlapping clean-rise tests, in reverse chronological order. -/
namespace Overlap263
open Filter Topology Finset Joint263 Corridor263

def past (w : ℕ → ℕ) (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => w (a+k+1) :: past w a k

@[simp] lemma length_past (w : ℕ → ℕ) (a k : ℕ) : (past w a k).length = k := by
  induction k <;> simp_all [past]

def Many (ds : List ℕ) (e : ℕ) : Prop :=
  ∀ B : ℕ, ∃ p > B, ∃ hp : Fact p.Prime, @WordTest263.check p hp ds e = true

def Flat (w : ℕ → ℕ) (a R : ℕ) := ∀ j ≤ R, w (a+j) = w a

/-- N is the largest index. R counts equalities, hence R+1 rises. -/
def Live (J R : ℕ) (w : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ a ≤ N, 0 < w a ∧ w a ≤ J) ∧
  (∀ a < N, IsSquare (w (a+1)*w a)) ∧
  (∀ a k, a+k ≤ N → ¬ Many (past w a k) (w a)) ∧
  (∀ a, a+R ≤ N → ¬ Flat w a R)

lemma agree {w z : ℕ → ℕ} {a k : ℕ} (same : ∀ i ≤ a+k, w i = z i) :
    past w a k = past z a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [past,past,same _ (by omega),ih (fun i hi => same i (by omega))]

lemma restrict {J R N M : ℕ} {w z : ℕ → ℕ} (old : Live J R w M)
    (le : N ≤ M) (same : ∀ i ≤ N, w i = z i) : Live J R z N := by
  obtain ⟨size,square,test,flat⟩ := old
  refine ⟨fun a ha => ?_,fun a ha => ?_,fun a k h => ?_,?_⟩
  · rw [← same _ ha]; exact size a (by omega)
  · rw [← same _ (by omega),← same _ (by omega)]; exact square a (by omega)
  · rw [← agree (w := w) (z := z) (a := a) (k := k) (fun i hi => same i (by omega)),
        ← same a (by omega)]
    exact test a k (by omega)
  intro a ha f
  apply flat a (by omega)
  intro j hj
  rw [same _ (by omega),same a (by omega),f j hj]

theorem compactness {J R : ℕ} (all : ∀ n, ∃ w, Live J R w n) :
    ∃ w, ∀ n, Live J R w n := by
  choose v hv using all
  let seq (n i : ℕ) : Fin (J+1) := ⟨min (v n i) J,by omega⟩
  obtain ⟨z,f,hf,conv⟩ := CompactSpace.tendsto_subseq seq
  refine ⟨fun i => (z i).val,fun n => ?_⟩
  have evt : ∀ᶠ m in atTop, ∀ i ∈ range (n+1), seq (f m) i = z i := by
    apply (eventually_all_finset _).2
    intro i _
    exact (tendsto_pi_nhds.mp conv i).eventually (show ∀ᶠ x in 𝓝 (z i), x = z i by simp [nhds_discrete])
  obtain ⟨m,hm,eq⟩ := ((hf.tendsto_atTop.eventually (eventually_ge_atTop n)).and evt).exists
  apply restrict (hv (f m)) hm
  intro i hi
  have t := congrArg Fin.val (eq i (mem_range.mpr (by omega)))
  exact (min_eq_left ((hv (f m)).1 i (by omega)).2).symm.trans t

def Lift (w : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ A x : ℕ → ℤ, A 0 = 0 ∧ x 0 = -(w a : ℤ) ∧
    (∀ k, A (k+1) = A k + w (a+k+1)) ∧
    (∀ k, A (k+1)*x k = x (k+1)*(A k-x (k+1)))

theorem integerObstruction {J R a : ℕ} {w : ℕ → ℕ}
    (live : ∀ n, Live J R w n) (lifted : Lift w a) : False := by
  obtain ⟨A,x,base,init,height,path⟩ := lifted
  have size (i : ℕ) := (live i).1 i le_rfl
  have stable := Ancestors263.constantTail A (fun k => w (a+k+1)) x J base
    (by have := size a; omega) (by intro k; have := size (a+k+1); omega) height path
  let b := a+J*J+1
  apply (live (b+R)).2.2.2 b le_rfl
  intro j _
  induction j with
  | zero => rfl
  | succ j ih =>
    have t : w (b+(j+1)) = w (b+j) := by
      unfold b
      rw [show a+J*J+1+(j+1) = a+(J*J+j+1)+1 by omega,
        show a+J*J+1+j = a+(J*J+j)+1 by omega]
      exact_mod_cast stable (J*J+j) (by omega)
    exact t.trans (ih (by omega))

theorem finiteExclusion {J R : ℕ} (stop : ∀ w, (∀ n, Live J R w n) → False) :
    ∃ n, ∀ w, ¬ Live J R w n := by
  by_contra! h
  obtain ⟨w,hw⟩ := compactness h
  exact stop w hw

def words (J : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] ((words J n).biUnion fun l => (range (J+1)).image fun d => d::l)

lemma mem {w : ℕ → ℕ} {a k J N : ℕ} (size : ∀ i ≤ a+k, w i ≤ J) (le : k ≤ N) :
    past w a k ∈ words J N := by
  induction N generalizing k with
  | zero => simp [show k=0 by omega,past,words]
  | succ N ih =>
    cases k with
    | zero => simp [words,past]
    | succ k =>
      rw [words,past]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,ih (fun i hi => size i (by omega))
        (by omega),mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (size (a+k+1)
        (by omega))),rfl⟩⟩)

def Shield (u g : ℕ → ℕ) (J N y : ℕ) :=
  ∀ ds ∈ words J N, ∀ e ∈ range (J+1), Many ds e →
    ∀ i, u (i+ds.length) = y → ¬ WordTest263.Run u g 1 e ds i

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)

include h in
lemma shield (J N : ℕ) : Supply (Shield u g J N) := by
  unfold Shield
  apply Corridor263.finite
  intro ds _
  apply Corridor263.finite
  intro e _
  by_cases t : Many ds e
  · simpa only [t,true_implies] using WordTest263.supply h (c := 1) (by decide)
      (ds := ds) (e := e) t
  exact fun B _ => ⟨1,by decide,Nat.coprime_one_right _,fun _ _ bad => (t bad).elim⟩

def Constant (u g : ℕ → ℕ) (J R m n : ℕ) :=
  ∃ s ≥ m, s+R+1 ≤ n ∧ ∃ d : ℕ, 0 < d ∧ d ≤ J ∧ ∀ j ≤ R,
    g (s+j) = 1 ∧ u (s+j+1) = u (s+j)+d

include h in
theorem constantRuns {J R N : ℕ} (ban : ∀ w, ¬ Live J R w N) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, u m+C ≤ u n →
      (∀ j, m ≤ j → j < n → u (j+1) ≤ u j+J) → Constant u g J R m n := by
  obtain ⟨C,hC⟩ := corridor h (shield h J N) J (N+1)
  refine ⟨C,?_⟩
  filter_upwards [hC] with m hm
  intro n mn gain cap
  obtain ⟨i,mi,lim,step⟩ := hm n mn gain cap
  let l := i+(N+1)
  let w (a : ℕ) := u (l-a+1)-u (l-a)
  have size (a : ℕ) (ha : a ≤ N) : 0 < w a ∧ w a ≤ J := by
    have := (step (l-a) (by omega) (by omega)).2.1
    have := cap (l-a) (by omega) (by omega)
    unfold w
    omega
  have move (a : ℕ) (ha : a ≤ N) : g (l-a) = 1 ∧ u (l-a+1) = u (l-a)+w a := by
    obtain ⟨x,y,_⟩ := step (l-a) (by omega) (by omega)
    exact ⟨x,by unfold w; omega⟩
  by_contra fail
  apply ban w
  refine ⟨size,?_,?_,?_⟩
  · intro a ha
    have t := (step (l-(a+1)) (by omega) (by omega)).2.2.2 (by omega)
    unfold w
    rw [show l-(a+1)+2 = l-a+1 by omega,show l-(a+1)+1 = l-a by omega] at t
    rw [show l-(a+1)+1 = l-a by omega]
    exact t
  · intro a k le test
    have sh := (step (l-a-1) (by omega) (by omega)).2.2.1
    apply sh _ (mem (w := w) (a := a) (k := k) (fun j hj => (size j (by omega)).2)
      (by omega)) _ (mem_range.mpr (Nat.lt_succ_of_le (size a (by omega)).2))
      test (l-(a+k)) (by rw [length_past]; congr 1; omega)
    clear sh test
    induction k with
    | zero => simp only [past,WordTest263.Run,one_mul,Nat.add_zero]; exact move _ le
    | succ k ih =>
      rw [past,WordTest263.Run,one_mul,← Nat.add_assoc]
      refine ⟨move _ le,?_⟩
      rw [show l-(a+k+1)+1 = l-(a+k) by omega]
      exact ih (by omega)
  intro a le flat
  apply fail
  refine ⟨l-(a+R),by omega,by omega,w a,(size a (by omega)).1,(size a (by omega)).2,?_⟩
  intro j hj
  have t := move (a+(R-j)) (by omega)
  rw [flat _ (by omega),show l-(a+(R-j)) = l-(a+R)+j by omega] at t
  exact t

/- The outstanding hypothesis asks for one lifted tail on a surviving branch. -/
include h in
theorem universal {J R : ℕ}
    (bridge : ∀ w, (∀ n, Live J R w n) → ∃ a, Lift w a) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, u m+C ≤ u n →
      (∀ j, m ≤ j → j < n → u (j+1) ≤ u j+J) → Constant u g J R m n := by
  obtain ⟨_,ban⟩ := finiteExclusion (J := J) (R := R) (by
    intro w live
    obtain ⟨a,lifted⟩ := bridge w live
    exact integerObstruction live lifted)
  exact constantRuns h ban

#print axioms compactness
#print axioms integerObstruction
#print axioms finiteExclusion
#print axioms constantRuns
#print axioms universal
end Overlap263
