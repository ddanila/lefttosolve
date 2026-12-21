import Excursion
import Permanent
import Support

/-! No prescribed old primes are needed in the growth criterion. -/
namespace FloorGrowth263
open Filter Finset Joint263 Density263 RecordSeries263 Retained263 Budget263
  ReducedSeries263 Topology Frequency263 EntryBudget263

variable {b u v g U p : ℕ → ℕ} {K N : ℕ}

theorem group (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1))
    (rat : ¬ Irrational (∑' i, (1:ℝ)/b i)) (K : ℕ) :
    ∃ p N, Group b p K N := by
  have big : Tendsto A atTop atTop := by
    unfold A
    simp only [Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have large : ∀ᶠ i in atTop, 1 < b i := by
    filter_upwards [lim.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num)),
      big.eventually (eventually_ge_atTop 2)] with i l r
    have pb : (0:ℝ) < b i := by exact_mod_cast hb i
    exact_mod_cast (show (1:ℝ) < b i by linarith [(div_lt_iff₀ pb).mp l])
  obtain ⟨M,hM⟩ := eventually_atTop.1 large
  obtain ⟨_,_,g,_,_,thin⟩ := Density263.necessary b hb lim rat
  obtain ⟨n,d,e⟩ := ((thin 2).and (eventually_ge_atTop (2*(M+2*K+1)))).exists
  have a := Support263.fresh b hb hM n
  let T := (lcmB b n).primeFactors \ range (K+1)
  have size : K ≤ T.card := by
    unfold T
    rw [card_sdiff,inter_comm]
    have z : ((lcmB b n).primeFactors ∩ range (K+1)).card ≤ (range (K+1)).card :=
      card_le_card inter_subset_right
    rw [card_range] at z
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin K) ≤ Fintype.card T by simpa using size)
  let p (i : ℕ) := if hi : i < K then (f ⟨i,hi⟩).val else 1
  have q (i : ℕ) (hi : i < K) : p i ∈ (lcmB b n).primeFactors ∧ p i ∉ range (K+1) := by
    rw [show p i = _ from dif_pos hi]
    exact mem_sdiff.mp (f ⟨i,hi⟩).property
  refine ⟨p,n,fun i hi => Nat.prime_of_mem_primeFactors (q i hi).1,?_,?_,
    fun i hi => Nat.dvd_of_mem_primeFactors (q i hi).1⟩
  · intro i hi
    have := mt mem_range.mpr (q i hi).2
    omega
  intro i hi j hj ne eq
  rw [show p i = _ from dif_pos hi,show p j = _ from dif_pos hj] at eq
  exact ne (congrArg Fin.val (f.injective (Subtype.ext eq)))

/-- A high future minimum forces large retained jumps in the prefix,
even if the minimum is attained much later than n. -/
theorem mass (o : Orbit b u v g U) (hb : ∀ i, 0 < b i)
    (kp : 0 < K) (h : Group b p K N) (D : ℕ) :
    ∀ᶠ n in atTop, n ≤ D * low U n →
      n ≤ 32*D*C p K*excess U K 0 n := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and
    (duration o hb h (32*D*C p K)))
  obtain ⟨j,hj⟩ := eventually_atTop.1 (doubling o hb kp (extend h (ha a le_rfl).1))
  obtain ⟨r,hr⟩ := eventually_atTop.1 (o.escU.eventually (eventually_ge_atTop (2*j+4)))
  filter_upwards [eventually_ge_atTop r] with n rn high
  obtain ⟨t,nt,e⟩ := attains U n
  have big := hr t (rn.trans nt)
  let s := (low U n - 1)/2
  have lo : 2*s < low U n := by unfold s; omega
  have hi : low U n ≤ 4*s := by unfold s; omega
  obtain ⟨m,k,am,mk,_,y,l,_,z⟩ := hj s (by unfold s; omega)
  have kn : k < n := lt_of_not_ge fun nk => lo.not_ge ((below U nk).trans y.1)
  have time := (ha m am).2 l k mk.le
  have sub : excess U K m k ≤ excess U K 0 n :=
    sum_le_sum_of_subset (Ico_subset_Ico (Nat.zero_le m) kn.le)
  have bnd := high.trans (Nat.mul_le_mul_left D (hi.trans (Nat.mul_le_mul_left 4
    (z.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right sub _))))))
  have two := Nat.mul_le_mul_left 2 bnd
  rw [show 2*(D*(4*(4*C p K*(excess U K 0 n + total U p K m k)))) =
    32*D*C p K*excess U K 0 n + total U p K m k*(32*D*C p K) by ring] at two
  omega

theorem irrational (hb : ∀ i, 0 < b i)
    (lim : Tendsto (fun i => A i / b i) atTop (𝓝 1)) (c : ℝ)
    (small : ∀ᶠ i in atTop, ∃ j > i, W b j ≤ W b i + c)
    (D : ℕ) (high : ∃ᶠ n : ℕ in atTop, ∀ j ≥ n, (n:ℝ) ≤ D * W b j) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨u,v,g,U,o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨K,kp,bd⟩ := Permanent263.transfer o hb lim rat c small
  obtain ⟨p,N,h⟩ := group hb lim rat K
  obtain ⟨q,qp,e⟩ := Permanent263.close o hb lim rat
  obtain ⟨a,ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp e 1 one_pos)
  obtain ⟨n,hn,an,sl⟩ := (high.and_eventually ((eventually_ge_atTop a).and
    (sublinear o hb kp h bd (2*D)))).exists
  obtain ⟨j,nj,eq⟩ := attains U n
  have x := ha j (an.trans nj)
  rw [Real.dist_eq,sub_zero,abs_lt] at x
  have up : 1 ≤ U j := Nat.pos_of_mul_pos_left (show 0 < u j*U j from o.flow.hp _)
  have wp : 0 ≤ W b j := by unfold W; positivity
  have w : W b j ≤ 2 * U j := by
    linarith [le_mul_of_one_le_left wp (by exact_mod_cast qp : (1:ℝ) ≤ q),
      (by exact_mod_cast up : (1:ℝ) ≤ U j)]
  rw [← eq] at sl
  apply sl.not_ge
  exact_mod_cast (show (n:ℝ) ≤ 2*D*U j by
    linarith [hn j nj,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) D)])

#print axioms group
#print axioms mass
#print axioms irrational
end FloorGrowth263
