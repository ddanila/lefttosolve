import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R3
import Mathlib

-- Credit: @ddanila
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/00d8df809767a9a347deeeb4b90f00b479a04221/proofs/Erdos5.erdos_5.variants.banks_freiberg_maynard.R3.H4.lean
-- Adapted from the nine-block proof by kent234535 (https://lefttosolve.com/r/156201).
-- Banks, Freiberg and Maynard, Theorem 1.1, https://arxiv.org/abs/1404.5094

/- 以下相邻素数选择和取子列论证改编自本题 R2.H1.R1.H1.R1 和 R2.H1.R1
（@bigdegenenergy，基于 @strantalis 的工作）。 -/
open Filter Real Erdos5 Finset
open scoped Topology
namespace NineBlocks

def Hits : Prop := ∀ (B : ℝ), 2 ≤ B → ∀ (J : ℕ) (T : Finset (Fin J)), T.card = 9 →
    ∀ᶠ X : ℕ in Filter.atTop,
      let h := ⌊100 / B ^ 2 * Real.log X⌋₊
      ∃ m ∈ Finset.Ioc X (2 * X),
        (∀ b : Fin J, ∀ u : Fin h, Nat.Prime (m + (b.val * h + u.val)) → b ∈ T) ∧
        ∃ b c : Fin J, b ≠ c ∧ (∃ u : Fin h, Nat.Prime (m + (b.val * h + u.val))) ∧
          ∃ v : Fin h, Nat.Prime (m + (c.val * h + v.val))

lemma adjacent_blocks {K : ℕ} (h : Fin 9 × Fin K → ℕ) (n z : ℕ)
    (bounds : ∀ a, h a < z) (order : ∀ a b, a.1 < b.1 → h a < h b)
    (exhaust : ∀ u : ℕ, 0 < u → u < z → (n + u).Prime → ∃ a, h a = u)
    (occupied : ∃ a b, a.1 < b.1 ∧ (n + h a).Prime ∧ (n + h b).Prime) :
    ∃ (a b : Fin 9 × Fin K) (t : ℕ), a.1 < b.1 ∧
      Nat.nth Nat.Prime t = n + h a ∧ Nat.nth Nat.Prime (t + 1) = n + h b := by
  classical
  let P (l : ℕ) := ∃ (a b : Fin 9 × Fin K), a.1 < b.1 ∧ (n + h a).Prime ∧
    (n + h b).Prime ∧ h b - h a = l
  have ex : ∃ l, P l := by
    obtain ⟨a, b, lt, pa, pb⟩ := occupied
    exact ⟨_, a, b, lt, pa, pb, rfl⟩
  obtain ⟨a, b, lt, pa, pb, gap⟩ := Nat.find_spec ex
  have ab := order a b lt
  have bt := bounds b
  let t := Nat.count Nat.Prime (n + h a)
  let q := Nat.nth Nat.Prime (t + 1)
  have first : Nat.nth Nat.Prime t = n + h a := Nat.nth_count pa
  have lower : n + h a < q := first ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime t.lt_succ_self
  have upper : q ≤ n + h b := by
    by_contra! off
    have le := Nat.le_nth_of_lt_nth_succ off pb
    omega
  refine ⟨a, b, t, lt, first, le_antisymm upper ?_⟩
  by_contra! mid
  have eq : n + (q - n) = q := by omega
  obtain ⟨u, hu⟩ := exhaust (q - n) (by omega) (by omega)
    (by rw [eq]; exact Nat.prime_nth_prime (t + 1))
  have pu : (n + h u).Prime := by rw [hu, eq]; exact Nat.prime_nth_prime _
  by_cases ub : u.1 < b.1
  · have shorter : h b - h u < Nat.find ex := by omega
    exact (Nat.find_min ex shorter) ⟨u, b, ub, pu, pb, rfl⟩
  · have au : a.1 < u.1 := lt_of_lt_of_le lt (le_of_not_gt ub)
    have shorter : h u - h a < Nat.find ex := by omega
    exact (Nat.find_min ex shorter) ⟨a, u, au, pa, pu, rfl⟩

lemma bound_grid (J : ℕ) (hj : 0 < J) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (J:ℝ)*δ*log N ≤ N := by
    have hjd : 0 < (J:ℝ)*δ := mul_pos (by exact_mod_cast hj) hd
    have ht := tendsto_natCast_atTop_atTop.eventually
      (isLittleO_log_id_atTop.bound (one_div_pos.mpr hjd))
    filter_upwards [ht,eventually_ge_atTop 2] with N hn hN
    have hp : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
    simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg hp.le,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)] at hn
    rw [one_div,le_inv_mul_iff₀ hjd] at hn
    exact hn

set_option maxHeartbeats 500000 in
lemma round_block {η δ : ℝ} (hd : 0 < δ) (hsmall : 10 * δ ≤ η)
    (β : Fin 9 → ℝ) (pos : ∀ i, 0 ≤ β i) (r : Fin 9 → ℕ)
    (hr : ∀ i, r i = ⌊β i / δ⌋₊ + i.val) (J : ℕ) (hrj : ∀ i, r i < J)
    (N K : ℕ) (hlogN : 0 < log (N:ℝ)) (hlarge : (J:ℝ)/δ ≤ log N)
    (hK : (K:ℝ) ≤ δ*log N) (hK' : δ*log N < (K:ℝ)+1)
    (a : Fin 9 × Fin K) :
    |((r a.1 * K + a.2.val : ℕ):ℝ)/log N - β a.1| ≤ η := by
    let h := fun a : Fin 9 × Fin K => r a.1 * K + a.2.val
    let i := a.1
    have hlo : β i ≤ ((r i:ℝ)+1)*δ := by
      have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (β i / δ))
      rw [hr]
      push_cast
      linarith only [h,hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hd.le]
    have hhi : ((r i:ℝ)+1)*δ ≤ β i + η := by
      have h := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (pos i) hd.le))
      have hi : (i.val:ℝ) ≤ 8 := by exact_mod_cast (by omega : i.val ≤ 8)
      rw [hr]
      push_cast
      linarith only [h,hsmall,hd,mul_le_mul_of_nonneg_right hi hd.le]
    have hrJ : (r i : ℝ) ≤ J := by exact_mod_cast (hrj i).le
    have hJ : (J:ℝ) ≤ δ*log N := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hlarge
    have he1 : (r i:ℝ)*K ≤ h a := by exact_mod_cast (Nat.le_add_right (r i*K) a.2.val)
    have he2 : (h a:ℝ) ≤ ((r i:ℝ)+1)*K := by
      have ha : h a ≤ (r i+1)*K := by rw [Nat.succ_mul]; exact Nat.add_le_add_left a.2.isLt.le _
      exact_mod_cast ha
    change |(h a:ℝ)/log N - β i| ≤ η
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hlogN,div_le_iff₀ hlogN]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right hlo hlogN.le,he1,
        mul_le_mul_of_nonneg_left hK'.le (Nat.cast_nonneg (α:=ℝ) (r i)),hrJ,hJ,
        mul_le_mul_of_nonneg_right hsmall hlogN.le, mul_pos hd hlogN]
    · nlinarith only [he2,mul_le_mul_of_nonneg_right hhi hlogN.le,
        mul_le_mul_of_nonneg_left hK (show (0:ℝ) ≤ r i + (1:ℝ) by positivity)]

lemma choose_prime_pair (β : Fin 9 → ℝ) (η : ℝ)
    (J K N n : ℕ) (e : Fin 9 → Fin J) (hr : StrictMono e)
    (hlt : N < n) (hle : n ≤ 2*N) (hz : J*K ≤ N)
    (ex : ∀ b : Fin J, ∀ u : Fin K, (n + (b.val * K + u.val)).Prime → b ∈ univ.image e)
    (blocks : ∃ b c : Fin J, b ≠ c ∧ (∃ u : Fin K, (n + (b.val * K + u.val)).Prime) ∧
          ∃ v : Fin K, (n + (c.val * K + v.val)).Prime)
    (hap : ∀ a : Fin 9 × Fin K, |(((e a.1).val*K + a.2.val : ℕ):ℝ)/log N - β a.1| ≤ η) :
    ∃ (i j : Fin 9) (t : ℕ), i < j ∧ N ≤ Nat.nth Nat.Prime t ∧ Nat.nth Nat.Prime t ≤ 3 * N ∧
      |(primeGap t : ℝ) / log N - (β j - β i)| ≤ 2 * η := by
  classical
  let r (i) := (e i).val
  let h := fun a : Fin 9 × Fin K => r a.1 * K + a.2.val
  have bounds (a : Fin 9 × Fin K) : h a < J*K := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right K (e a.1).isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left a.2.isLt _
  have order (a b : Fin 9 × Fin K) (hab : a.1 < b.1) : h a < h b := by
    apply lt_of_lt_of_le _ (Nat.le_add_right (r b.1*K) b.2.val)
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right K (hr hab))
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left a.2.isLt _
  have exhaust (u : ℕ) (_ : 0 < u) (uz : u < J*K) (pu : (n+u).Prime) : ∃ a, h a = u := by
    have hk : 0 < K := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt uz)
    let b : Fin J := ⟨u/K,(Nat.div_lt_iff_lt_mul hk).mpr uz⟩
    let i : Fin K := ⟨u%K,Nat.mod_lt _ hk⟩
    have hu : b.val*K + i.val = u := by exact Nat.div_add_mod' u K
    have hb := ex b i (by rw [hu]; exact pu)
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact ⟨(j,i),by change (e j).val*K + i.val = u; rw [hj,hu]⟩
  have occupied : ∃ a b : Fin 9 × Fin K, a.1 < b.1 ∧ (n+h a).Prime ∧ (n+h b).Prime := by
    obtain ⟨b,c,hbc,⟨i,hi⟩,⟨j,hj⟩⟩ := blocks
    obtain ⟨p,_,rfl⟩ := mem_image.mp (ex b i hi)
    obtain ⟨q,_,rfl⟩ := mem_image.mp (ex c j hj)
    rcases lt_or_gt_of_ne (show p ≠ q from fun e => hbc (by rw [e])) with l|l
    · exact ⟨(p,i),(q,j),l,hi,hj⟩
    · exact ⟨(q,j),(p,i),l,hj,hi⟩
  have approx (a : Fin 9 × Fin K) : |(h a:ℝ)/log N - β a.1| ≤ η := hap a
  obtain ⟨a, b, t, ab, first, second⟩ := adjacent_blocks h n (J*K) bounds order exhaust occupied
  have hle := order a b ab
  refine ⟨a.1, b.1, t, ab, by omega, by have := bounds a; omega, ?_⟩
  have value : primeGap t = h b - h a := by unfold primeGap; rw [first, second]; omega
  rw [value, Nat.cast_sub hle.le, sub_div]
  have ea := abs_le.mp (approx a)
  have eb := abs_le.mp (approx b)
  apply abs_le.mpr
  constructor <;> linarith

set_option maxHeartbeats 650000 in
lemma finite_scale (grid : Hits) (β : Fin 9 → ℝ)
    (pos : ∀ i, 0 ≤ β i) (mono : Monotone β) (η : ℝ) (tol : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ (i j : Fin 9) (t : ℕ), i < j ∧
      N ≤ Nat.nth Nat.Prime t ∧ Nat.nth Nat.Prime t ≤ 3 * N ∧
      |(primeGap t : ℝ) / log N - (β j - β i)| ≤ 2 * η := by
  classical
  obtain ⟨B,hB⟩ := exists_gt (max (2:ℝ) (1000/η))
  have h2 : 2 < B := (le_max_left _ _).trans_lt hB
  let δ := 100/B^2
  have hd : 0 < δ := by unfold δ; positivity
  have hsmall : 10 * δ ≤ η := by
    have hl : 1000/η < B := (le_max_right _ _).trans_lt hB
    rw [div_lt_iff₀ tol] at hl
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [hl,mul_le_mul_of_nonneg_right (show B ≤ B^2 by nlinarith) tol.le]
  let r (i : Fin 9) := ⌊β i / δ⌋₊ + i.val
  have hr : StrictMono r := by
    intro i j hij
    exact Nat.add_lt_add_of_le_of_lt
      (Nat.floor_mono (div_le_div_of_nonneg_right (mono hij.le) hd.le)) hij
  let J := r (Fin.last 8) + 1
  have hj : 0 < J := Nat.succ_pos _
  let e (i : Fin 9) : Fin J := ⟨r i,Nat.lt_succ_of_le (hr.monotone (Fin.le_last i))⟩
  have he : StrictMono e := fun _ _ ij => hr ij
  let T := univ.image e
  have hT : T.card = 9 := by
    unfold T
    rw [card_image_of_injective _ he.injective,card_univ,Fintype.card_fin]
  have hg := grid B h2.le J T hT
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsize := bound_grid J hj δ hd
  filter_upwards [hg,hsize,hlog.eventually (eventually_ge_atTop ((J:ℝ)/δ)),
    eventually_ge_atTop 2] with N hits hsize hlarge hN
  let K := ⌊δ * log N⌋₊
  obtain ⟨n,hn,ex,blocks⟩ := hits
  obtain ⟨hlt,hle⟩ := mem_Ioc.mp hn
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN)
  have hK : (K:ℝ) ≤ δ*log N := Nat.floor_le (by positivity)
  have hK' : δ*log N < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have hz : J*K ≤ N := by
    have hl := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α:=ℝ) J)
    rw [← mul_assoc] at hl
    exact_mod_cast hl.trans hsize
  exact choose_prime_pair β η J K N n e he hlt hle hz ex blocks
    (round_block hd hsmall β pos r (fun _ => rfl) J (fun i => (e i).isLt) N K hlogN hlarge hK hK')

/-- On a linear size interval, replacing log N by the logarithm of the
lower prime has asymptotically no effect. -/
lemma log_ratio (N p : ℕ → ℕ) (big : Tendsto N atTop atTop) (two : ∀ k, 2 ≤ N k)
    (lo : ∀ k, N k ≤ p k) (hi : ∀ k, p k ≤ 3 * N k) :
    Tendsto (fun k => log (p k : ℝ) / log (N k : ℝ)) atTop (𝓝 1) := by
  have diverge : Tendsto (fun k => log (N k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp big)
  have err : Tendsto (fun k => log (3 : ℝ) / log (N k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop diverge
  have ub := (tendsto_const_nhds (x := (1 : ℝ))).add err
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ub)
  · intro k
    have nk : (1 : ℝ) < N k := by exact_mod_cast (two k)
    exact (le_div_iff₀ (log_pos nk)).mpr (by simpa using log_le_log (by linarith) (by exact_mod_cast lo k))
  · intro k
    have nk : (1 : ℝ) < N k := by exact_mod_cast (two k)
    have pk : (0 : ℝ) < p k := lt_of_lt_of_le (by linarith : (0 : ℝ) < N k) (by exact_mod_cast lo k)
    have q : (p k : ℝ) ≤ 3 * (N k : ℝ) := by exact_mod_cast hi k
    have v := log_le_log pk q
    rw [log_mul (by norm_num) (by linarith)] at v
    have logs := log_pos nk
    apply (div_le_iff₀ logs).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ logs.ne']
    linarith

lemma sampled (grid : Hits) (β : Fin 9 → ℝ) (pos : ∀ i, 0 ≤ β i) (mono : Monotone β) :
    ∃ i j, i < j ∧ ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun k => (primeGap (n k) : ℝ) / log (Nat.nth Nat.Prime (n k)))
        atTop (𝓝 (β j - β i)) := by
  classical
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have samples (k : ℕ) : ∃ (N : ℕ) (i j : Fin 9) (t : ℕ), 2 ≤ N ∧ k ≤ N ∧ k ≤ t ∧ i < j ∧
      N ≤ Nat.nth Nat.Prime t ∧ Nat.nth Nat.Prime t ≤ 3 * N ∧
      |(primeGap t : ℝ) / log N - (β j - β i)| ≤ 2 * δ k := by
    have evt := finite_scale grid β pos mono (δ k) (by dsimp [δ]; positivity)
    obtain ⟨N, h⟩ := (evt.and (eventually_ge_atTop (max 2 (max k (Nat.nth Nat.Prime k))))).exists
    obtain ⟨i, j, t, ij, lo, hi, error⟩ := h.1
    have bigger := h.2
    have bound : Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime t := by omega
    exact ⟨N, i, j, t, by omega, by omega, (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp bound,
      ij, lo, hi, error⟩
  choose N i j t two Nk tk ij lower upper error using samples
  let pair (k : ℕ) := (i k, j k)
  obtain ⟨v, inf⟩ := Finite.exists_infinite_fiber pair
  have infiniteFiber : {k | pair k = v}.Infinite := Set.infinite_coe_iff.mp inf
  let φ := Nat.nth (fun k => pair k = v)
  have monoφ : StrictMono φ := Nat.nth_strictMono infiniteFiber
  have fixed (k : ℕ) : pair (φ k) = v := Nat.nth_mem_of_infinite infiniteFiber k
  have fixed_i (k : ℕ) : i (φ k) = v.1 := congrArg Prod.fst (fixed k)
  have fixed_j (k : ℕ) : j (φ k) = v.2 := congrArg Prod.snd (fixed k)
  have incr : v.1 < v.2 := by simpa only [fixed_i, fixed_j] using ij (φ 0)
  have vanishes : Tendsto (fun k => 2 * δ (φ k)) atTop (𝓝 0) := by
    simpa only [δ, Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp monoφ.tendsto_atTop)
  have gap : Tendsto (fun k => (primeGap (t (φ k)) : ℝ) / log (N (φ k))) atTop (𝓝 (β v.2 - β v.1)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ vanishes
    intro k
    simpa only [Real.dist_eq, fixed_i, fixed_j] using error (φ k)
  have big := tendsto_atTop_mono Nk tendsto_id
  have scale := (log_ratio N (fun k => Nat.nth Nat.Prime (t k)) big two lower upper).comp monoφ.tendsto_atTop
  have limit := gap.div scale (by norm_num : (1 : ℝ) ≠ 0)
  have normalized : Tendsto (fun k => (primeGap (t (φ k)) : ℝ) /
      log (Nat.nth Nat.Prime (t (φ k)))) atTop (𝓝 (β v.2 - β v.1)) := by
    rw [div_one] at limit
    apply limit.congr
    intro k
    have hn : (1 : ℝ) < N (φ k) := by exact_mod_cast two (φ k)
    change (_ / log (N (φ k))) / (_ / log (N (φ k))) = _
    field_simp [ne_of_gt (log_pos hn)]
  obtain ⟨ψ, monoψ, monoIndex⟩ := strictMono_subseq_of_id_le (u := fun k => t (φ k))
    (fun k => (monoφ.id_le k).trans (tk (φ k)))
  exact ⟨v.1, v.2, incr, _, monoIndex, normalized.comp monoψ.tendsto_atTop⟩

-- Credit: @bigdegenenergy
end NineBlocks

-- Sampling already uses log p_n. The final change of scale from the source
-- is unnecessary for this step.
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R3.H4 := by
  intro grid β nonneg mono
  exact NineBlocks.sampled grid β nonneg mono
