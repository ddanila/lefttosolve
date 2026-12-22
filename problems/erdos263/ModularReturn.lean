import HistoryDecode
import Support

/-! No large downward steps and recurring zeros modulo almost all primes
are incompatible with the reduced rational orbit. -/
namespace ModularReturn263
open Filter Finset Joint263 HistoryDecode263 ReducedSeries263 Topology Polynomial

/-- Eventual signs from vanishing finite differences, including the zero case. -/
lemma sign (d : ℕ) (F : ℤ → ℤ) (vanish : (fwdDiff (1:ℤ))^[d] F = 0) :
    (∀ᶠ n : ℕ in atTop, 0 ≤ F n) ∨ (∀ᶠ n : ℕ in atTop, F n ≤ 0) := by
  induction d generalizing F with
  | zero =>
    change F = 0 at vanish
    left
    simp [vanish]
  | succ d ih =>
    rw [Function.iterate_succ_apply] at vanish
    rcases ih _ vanish with up|down
    · obtain ⟨N,ok⟩ := eventually_atTop.1 up
      by_cases pos : ∃ n : ℕ, N ≤ n ∧ 0 ≤ F n
      · obtain ⟨m,hm,a⟩ := pos
        left
        refine eventually_atTop.2 ⟨m,?_⟩
        intro n l
        induction n,l using Nat.le_induction with
        | base => exact a
        | succ i le prev =>
          have := ok i (hm.trans le)
          simp only [fwdDiff] at this
          rw [Nat.cast_succ]
          omega
      right
      filter_upwards [eventually_ge_atTop N] with n hn
      exact le_of_not_ge (fun e => pos ⟨n,hn,e⟩)
    obtain ⟨N,ok⟩ := eventually_atTop.1 down
    by_cases neg : ∃ n : ℕ, N ≤ n ∧ F n ≤ 0
    · obtain ⟨m,hm,a⟩ := neg
      right
      refine eventually_atTop.2 ⟨m,?_⟩
      intro n l
      induction n,l using Nat.le_induction with
      | base => exact a
      | succ i le prev =>
        have := ok i (hm.trans le)
        simp only [fwdDiff] at this
        rw [Nat.cast_succ]
        omega
    left
    filter_upwards [eventually_ge_atTop N] with n hn
    exact le_of_not_ge (fun e => neg ⟨n,hn,e⟩)

theorem monotone {u : ℕ → ℕ} (escape : Tendsto u atTop atTop)
    (P : ℤ[X]) (eq : ∀ᶠ i in atTop, (u i:ℤ) = P.eval (i:ℤ)) :
    ∀ᶠ i in atTop, u i ≤ u (i+1) := by
  have vanish := P.fwdDiff_iter_degree_add_one_eq_zero
  rw [Function.iterate_succ_apply] at vanish
  obtain ⟨M,ok⟩ := eventually_atTop.1 eq
  rcases sign _ _ vanish with a|a
  · filter_upwards [a,eventually_ge_atTop M] with i hi mi
    simp only [fwdDiff] at hi
    have e := ok i mi
    have f := ok (i+1) (by omega)
    rw [Nat.cast_succ] at f
    omega
  obtain ⟨N,dn⟩ := eventually_atTop.1 a
  let m := max M N
  have bound (j : ℕ) (l : m ≤ j) : u j ≤ u m := by
    induction j,l using Nat.le_induction with
    | base => exact le_rfl
    | succ i le ih =>
      have t := dn i ((le_max_right M N).trans le)
      simp only [fwdDiff] at t
      have mi := (le_max_left M N).trans le
      have e := ok i mi
      have f := ok (i+1) (by omega)
      rw [Nat.cast_succ] at f
      omega
  obtain ⟨j,l,w⟩ := ((eventually_ge_atTop m).and
    (escape.eventually (eventually_gt_atTop (u m)))).exists
  exact False.elim (w.not_ge (bound j l))

theorem residue (p m : ℕ) (hp : 0 < p) (j : ℤ) :
    ∃ n : ℕ, m ≤ n ∧ (p:ℤ) ∣ (n:ℤ)-j := by
  let n := m*p + (j % (p:ℤ)).toNat
  refine ⟨n,(Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_right _ _),?_⟩
  have hh := Int.emod_nonneg j (show (p:ℤ) ≠ 0 by omega)
  unfold n
  rw [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hh,add_sub_assoc]
  exact dvd_add (dvd_mul_left _ _) (by rw [Int.emod_def]; exact ⟨-(j/p),by ring⟩)

def returns (u : ℕ → ℕ) (B : ℕ) :=
  ∀ p ≥ B, Nat.Prime p → ∀ m, ∃ n ≥ m, p ∣ u n

theorem polyReturns {u : ℕ → ℕ} (P : ℤ[X]) (eq : ∀ᶠ i in atTop, (u i:ℤ) = P.eval (i:ℤ))
    (B : ℕ) (roots : ∀ p : ℕ, B ≤ p → p.Prime → ∃ t : ℤ, (p:ℤ) ∣ P.eval t) :
    returns u B := by
  obtain ⟨M,ok⟩ := eventually_atTop.1 eq
  intro p l pr m
  obtain ⟨t,rt⟩ := roots p l pr
  obtain ⟨n,hn,nd⟩ := residue p (max M m) pr.pos t
  refine ⟨n,by omega,?_⟩
  have a := (dvd_sub_left rt).mp (nd.trans (sub_dvd_eval_sub _ _ P))
  rw [← ok n (by omega)] at a
  exact_mod_cast a

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem stable (slow : ∀ᶠ i in atTop, 2*u i ≤ 3*u (i+1)) :
    ∀ᶠ i in atTop, g i = 1 := by
  filter_upwards [PrimeCollapse263.rateBound h,slow] with i bd e
  have := (h.move i).1
  by_contra no
  have t := Nat.mul_le_mul_right (u (i+1)) (show 2 ≤ g i by omega)
  have := bd i le_rfl
  omega

theorem avoids (slow : ∀ᶠ i in atTop, 2*u i ≤ 3*u (i+1)) :
    ∀ᶠ m in atTop, ∀ n ≥ m, (u n).Coprime (v m) := by
  obtain ⟨N,ok⟩ := eventually_atTop.1 (stable h slow)
  filter_upwards [eventually_ge_atTop N] with m l n mn
  apply (h.data n).1.coprime_dvd_right
  induction n,mn using Nat.le_induction with
  | base => exact dvd_refl _
  | succ i mi ih =>
    have e := (h.move i).2.2
    rw [ok i (l.trans mi),one_mul] at e
    rw [← e]
    exact dvd_mul_of_dvd_right ih _

theorem exclude (hb : ∀ i, 0 < b i) (large : ∀ᶠ i in atTop, 1 < b i)
    (slow : ∀ᶠ i in atTop, 2*u i ≤ 3*u (i+1)) (B : ℕ) (hit : returns u B) : False := by
  obtain ⟨m,hm,avoid,big⟩ := ((Support263.active h hb large 2).and
    ((avoids h slow).and (eventually_gt_atTop (2*B)))).exists
  have ex : ∃ p ∈ (v m).primeFactors, B ≤ p := by
    by_contra! fail
    have := card_le_card (show (v m).primeFactors ⊆ range B from fun p hp =>
      mem_range.mpr (fail p hp))
    rw [card_range] at this
    omega
  obtain ⟨p,hp,bp⟩ := ex
  have pr := Nat.prime_of_mem_primeFactors hp
  obtain ⟨n,mn,d⟩ := hit p bp pr m
  have e := Nat.dvd_gcd d (Nat.dvd_of_mem_primeFactors hp)
  rw [(avoid n mn).gcd_eq_one] at e
  exact pr.not_dvd_one e

omit h
variable (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

theorem irrational (slow : ∀ᶠ i in atTop, 2*num b i ≤ 3*num b (i+1))
    (B : ℕ) (hit : returns (num b) B) : Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨a,d,f,A',o⟩ := Joint263.necessary b hb lim rat
  obtain ⟨M,ok⟩ := eventually_atTop.1 (decoded hb lim o)
  have large : ∀ᶠ i in atTop, 1 < b i := by
    obtain ⟨N,band⟩ := HistoryWindow263.existsBand hb lim
    filter_upwards [eventually_ge_atTop (max N 1)] with i hi
    have e := (band i (by omega)).1
    have w := HistoryWindow263.grow (show 1 ≤ i by omega)
    norm_num [HistoryWindow263.scale] at e w
    omega
  refine exclude o hb large ?_ B ?_
  · filter_upwards [slow,eventually_ge_atTop M] with i hi mi
    rwa [← (ok i mi).1,← (ok (i+1) (by omega)).1]
  · intro p l pr m
    obtain ⟨n,hn,t⟩ := hit p l pr (max M m)
    rw [(ok n (by omega)).1] at t
    exact ⟨n,by omega,t⟩

theorem polynomial (P : ℤ[X]) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval (i:ℤ))
    (B : ℕ) (roots : ∀ p : ℕ, B ≤ p → p.Prime → ∃ t : ℤ, (p:ℤ) ∣ P.eval t) :
    Irrational (∑' i, (1:ℝ)/b i) := by
  by_contra rat
  obtain ⟨a,d,f,A',o⟩ := Joint263.necessary b hb lim rat
  have escape : Tendsto (num b) atTop atTop :=
    o.escape.congr' ((decoded hb lim o).mono (fun _ x => x.1.symm))
  apply rat
  refine irrational hb lim ?_ B (polyReturns P eq B roots)
  filter_upwards [monotone escape P eq] with i hi
  omega

theorem root (P : ℤ[X]) (eq : ∀ᶠ i in atTop, (num b i:ℤ) = P.eval (i:ℤ))
    (j : ℤ) (zero : P.eval j = 0) : Irrational (∑' i, (1:ℝ)/b i) :=
  polynomial hb lim P eq 0 fun p _ _ => ⟨j,by rw [zero]; exact dvd_zero _⟩

#print axioms monotone
#print axioms residue
#print axioms polyReturns
#print axioms stable
#print axioms avoids
#print axioms exclude
#print axioms irrational
#print axioms polynomial
#print axioms root
end ModularReturn263
