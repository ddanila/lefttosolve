import CriticalOrder

/-! Prime-power order and arbitrary fixed stride, including characteristic two. -/
namespace CriticalPrime263
open Filter Topology ReducedSeries263 Orbit263 OriginSignal263 MovingOrder263
open OriginCancellation263 OriginGrid263

theorem collapse (p : ℕ) [Fact p.Prime] (a l i : ℕ) (X : ℕ → ℤ) :
    ((mixed X (List.replicate (p^a) l) i : ℤ) : ZMod p) =
      X i - (X (i+p^a*l) : ZMod p) := by
  let V := ℕ → ZMod p
  let S : Module.End (ZMod p) V :=
    { toFun := fun x j => x (j+l)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let _ : CharP (Module.End (ZMod p) V) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      have e : (p : Module.End (ZMod p) V) = (p : ZMod p) • (1 : Module.End (ZMod p) V) := by
        simp only [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
      rw [e, ZMod.natCast_self, zero_smul])
  let x : V := fun j => X j
  have shift (n j : ℕ) : (S^n) x j = x (j+n*l) := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change (S^n) x (j+l) = _
      rw [ih,Nat.succ_mul]
      congr 1
      omega
  have diff (n j : ℕ) : ((mixed X (List.replicate n l) j : ℤ) : ZMod p) =
      ((1-S)^n) x j := by
    induction n generalizing j with
    | zero => simp [mixed,x]
    | succ n ih =>
      rw [List.replicate_succ,mixed,Int.cast_sub,ih,ih,pow_succ']
      rfl
  rw [diff,sub_pow_char_pow_of_commute p a (Commute.one_left S),one_pow]
  change x i - (S^(p^a)) x i = _
  rw [shift]

variable {b X G : ℕ → ℕ} {R : ℕ → ℝ} {q : ℕ} (o : Data b q X G R)
    (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include o hb lim

theorem tiny : ∀ᶠ i in atTop, ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) →
    8*(ls.length:ℝ) ≤ A i →
    0 < mixed R ls i ∧ mixed R ls i < 1/2 := by
  have mono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro i
    unfold A
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ i))
  have small : ∀ᶠ j in atTop, R (j+1) ≤ R j := by
    filter_upwards [OriginFloor263.shrink o hb lim] with j h
    rw [← OriginFloor263.remainder o hb lim,← OriginFloor263.remainder o hb lim] at h
    linarith [o.rp (j+1)]
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((fast o hb lim).and small)
  filter_upwards [eventually_ge_atTop m,o.zero.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with i mi t
  intro ls lags len
  have d (j : ℕ) (ij : i ≤ j) : R (j+1) ≤ R j ∧ 2*(ls.length:ℝ)*R (j+1) ≤ R j := by
    have t := hm j (by omega)
    exact ⟨t.2,by linarith [mul_le_mul_of_nonneg_right (len.trans (mono ij)) (o.rp (j+1)).le]⟩
  have h := envelope o.rp i ls.length d ls lags le_rfl i le_rfl
  constructor <;> linarith [o.rp i,h.2.1,h.2.2]

theorem rounded : ∀ᶠ i in atTop, ∀ ls : List ℕ, (∀ l ∈ ls, 0 < l) →
    8*(ls.length:ℝ) ≤ A i →
    ⌈(q:ℝ)*mixed (scaledPrefix b) ls i⌉ = mixed (fun j => (X j:ℤ)) ls i := by
  filter_upwards [tiny o hb lim] with i h
  intro ls lags len
  apply Int.ceil_eq_iff.mpr
  rw [decomposition o]
  constructor <;> linarith [(h ls lags len).1,(h ls lags len).2]

theorem retained : ∀ᶠ i in atTop, ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ P b i →
    ∀ a l : ℕ, 0 < l → 8*((p^a:ℕ):ℝ) ≤ A i →
      (⌈(q:ℝ)*mixed (scaledPrefix b) (List.replicate (p^a) l) i⌉ : ZMod p) =
      (1-(stride b i (i+p^a*l):ZMod p))*X i := by
  filter_upwards [rounded o hb lim] with i h
  intro p hp dv a l lp len
  rw [h _ (by intro x hx; exact (List.mem_replicate.mp hx).2.symm ▸ lp) (by simpa using len),collapse]
  have d : (p:ℤ) ∣ modulus b q i := by
    unfold modulus
    rw [← Nat.cast_prod]
    exact dvd_mul_of_dvd_right (by exact_mod_cast dv) _
  have t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (d.trans (transport o hb lim i (i+p^a*l) (by omega)))
  push_cast at t ⊢
  rw [← sub_eq_zero.mp t]
  ring

#print axioms collapse
#print axioms tiny
#print axioms rounded
#print axioms retained
end CriticalPrime263
