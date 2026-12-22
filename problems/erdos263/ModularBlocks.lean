import SkipWindows
import ResiduePath

/-! Local reset failures may use different primes and different phases.
They cannot occur with bounded gaps throughout arbitrarily late doubling intervals. -/
namespace ModularBlocks263
open Filter Finset Joint263 SkipWindows263 SkipCost263 HistoryDecode263
  ResiduePath263 Topology ReducedSeries263

def failure (u : ℕ → ℕ) (m L : ℕ) :=
  ∃ (p t : ℕ) (a : ℕ → ZMod p), p.Prime ∧ m ≤ t ∧ t+p+1 ≤ m+L ∧
    a 0 = 0 ∧ a p = a 0 ∧ a (p+1) = a 1 ∧ ¬ walk a ∧
    ∀ j ≤ p+1, (u (t+j) : ZMod p) = a j

theorem block {u : ℕ → ℕ} {m L : ℕ} (f : failure u m L) : blocked u m (m+L) := by
  obtain ⟨p,t,a,pr,lo,hi,z,r,s,bad,align⟩ := f
  refine ⟨p,pr,?_⟩
  rintro ⟨v,c,eq⟩
  apply bad
  have step (j : ℕ) (l : j ≤ p) :
      c (t+j)*a j = v (t+j)+a (j+1) ∧ c (t+j)*v (t+j) = v (t+(j+1)) := by
    obtain ⟨x,y,_⟩ := eq (t+j) (mem_Ico.mpr (by omega))
    rw [add_assoc] at x y
    rw [← align j (by omega),← align (j+1) (by omega)]
    exact ⟨x,y⟩
  refine ⟨fun j => v (t+j),fun j => c (t+j),?_,?_,fun j hj => step j hj.le⟩
  · have x := (step 0 (Nat.zero_le _)).1
    have y := (step p le_rfl).1
    rw [z,mul_zero] at x
    rw [r,z,mul_zero,s] at y
    exact add_right_cancel (y.symm.trans x)
  exact (eq (t+0) (mem_Ico.mpr (by omega))).2.2 ((align 0 (by omega)).trans z)

theorem width (S : Finset ℕ) (i L : ℕ) :
    depth S id (fun j => j+L) i ≤ L := by
  have s : (S.filter fun j => i ∈ Ico (id j) (j+L)) ⊆ Ico (i+1-L) (i+1) := by
    intro j hj
    have t := mem_Ico.mp (mem_filter.mp hj).2
    simp only [id_eq] at t
    exact mem_Ico.mpr (by omega)
  have := card_le_card s
  rw [Nat.card_Ico] at this
  exact this.trans (by omega)

theorem irrational (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) (L : ℕ) (lp : 0 < L)
    (often : ∃ᶠ N in atTop, ∀ j ∈ Ico N (2*N), failure (num b) j L) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  apply SkipWindows263.irrational hb lim (3*L)
  intro M neg
  apply often
  filter_upwards [(show Tendsto (fun n : ℕ => 3*n) atTop atTop from
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id).eventually neg,
    eventually_ge_atTop (max M L)] with N no big
  intro all
  apply no
  refine ⟨Ico N (2*N),id,fun j => j+L,L,lp,?_,fun i _ => width _ i L,
    fun j hj => block (all j hj),?_⟩
  · intro j hj
    have := mem_Ico.mp hj
    simp only [id_eq]
    omega
  rw [Nat.card_Ico,show 2*N-N=N by omega]
  exact le_of_eq (by ring)

theorem periodic (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
    {p : ℕ} (pr : p.Prime) (a : ℕ → ZMod p)
    (root : a 0 = 0) (rep : ∀ j, a (p+j) = a j) (bad : ¬ walk a)
    (s : ℕ) (shadow : ∀ᶠ i in atTop, (num b (s+i) : ZMod p) = a i) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  obtain ⟨M,ok⟩ := eventually_atTop.1 shadow
  have shift (k j : ℕ) : a (k*p+j) = a j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,add_comm (k*p) p,add_assoc,rep,ih]
  apply ModularBlocks263.irrational b hb lim (2*p+1) (by omega)
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (s+M)] with N mn i hi
  have l := (mem_Ico.mp hi).1
  let k := (i-s)/p+1
  have e := Nat.div_add_mod (i-s) p
  have lt := Nat.mod_lt (i-s) pr.pos
  have kp : k*p = p*((i-s)/p)+p := by unfold k; rw [Nat.succ_mul,mul_comm ((i-s)/p)]
  refine ⟨p,s+k*p,a,pr,by omega,by omega,root,by simpa using rep 0,rep 1,bad,?_⟩
  intro j _
  rw [add_assoc s,ok _ (by omega),shift]

#print axioms block
#print axioms width
#print axioms irrational
#print axioms periodic
end ModularBlocks263
