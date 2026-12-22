import ModularCost

/-! The next cancellation is forced without observing any denominator.
A divisor of the preceding input is a useful adaptive modulus. -/
namespace HiddenCost263
open Filter Finset Joint263 HistoryDecode263 ModularCost263 Topology ReducedSeries263

def fits (M t w a c : ℕ) :=
  0 < a ∧ 0 < c ∧ a*t ≡ a*(c*w) [MOD M]

theorem unique {M t w a c d e : ℕ} (wp : 0 < w)
    (x : fits M t w a c) (y : fits M t w d e)
    (bound : (a*c*w)*(d*e*w) < M) : c = e := by
  obtain ⟨ap,cp,l⟩ := x
  obtain ⟨dp,ep,r⟩ := y
  have eq := (l.symm.mul_left d).trans (show d*(a*t) ≡ a*(d*(e*w)) [MOD M] by
    rw [mul_left_comm d a t]; exact r.mul_left a)
  have short : d*(a*(c*w)) < M := by
    rw [← mul_assoc a]
    exact (Nat.mul_le_mul_right (a*c*w)
      (Nat.le_mul_of_pos_right d (Nat.mul_pos ep wp))).trans_lt
        (by rwa [← mul_assoc d, mul_comm _ (a*c*w)])
  have short' : a*(d*(e*w)) < M := by
    rw [← mul_assoc d]
    exact (Nat.mul_le_mul_right (d*e*w)
      (Nat.le_mul_of_pos_right a (Nat.mul_pos cp wp))).trans_lt (by rwa [← mul_assoc a])
  have z := eq.eq_of_lt_of_lt short short'
  rw [mul_left_comm d a] at z
  exact Nat.eq_of_mul_eq_mul_right wp (Nat.eq_of_mul_eq_mul_left dp
    (Nat.eq_of_mul_eq_mul_left ap z))

theorem fromPath {b u v f z : ℕ → ℕ} {i M : ℕ} {pin : ℕ → Prop}
    (dv : M ∣ b i) (p : path b u v pin M i (i+2) f z) :
    fits M (b (i+1)*u (i+1)) (u (i+2)) (f i) (f (i+1)) := by
  obtain ⟨a,_,d⟩ := p.2 i (mem_Ico.mpr (by omega))
  obtain ⟨c,e,_⟩ := p.2 (i+1) (mem_Ico.mpr (by omega))
  have zero := d.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv (z i)))
  refine ⟨a,c,(e.mul_left (f i)).trans ?_⟩
  rw [mul_add]
  simpa only [zero_add] using zero.add_right (f i*(f (i+1)*u (i+2)))

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem truePair (i : ℕ) {M : ℕ} (dv : M ∣ b i) :
    fits M (b (i+1)*u (i+1)) (u (i+2)) (g i) (g (i+1)) := by
  refine ⟨(h.move i).1,(h.move (i+1)).1,?_⟩
  rw [(h.move (i+1)).2.1,mul_add,← (h.move i).2.2]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_of_dvd_left dv _)

theorem force {i M : ℕ} (dv : M ∣ b i)
    (room : (g i*g (i+1)*u (i+2))^2 < M)
    {f z : ℕ → ℕ} {pin : ℕ → Prop}
    (p : path b u v pin M i (i+2) f z)
    (cheap : (∏ j ∈ Ico i (i+2), f j) ≤ ∏ j ∈ Ico i (i+2), g j) :
    f (i+1) = g (i+1) := by
  rw [prod_Ico_succ_top (show i ≤ i+1 by omega),prod_Ico_succ_top le_rfl,
    prod_Ico_succ_top (show i ≤ i+1 by omega),prod_Ico_succ_top le_rfl] at cheap
  simp at cheap
  apply unique (SylvesterBridge263.pos h (i+2)) (fromPath dv p) (truePair h i dv)
  rw [sq] at room
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cheap)).trans_lt room

theorem room (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, (g i*g (i+1)*u (i+2))^2 < b i := by
  filter_upwards [GapDecode263.hits h hb lim,
    (tendsto_add_atTop_nat 1).eventually (Horizon263.prefixSmall h 2)] with i hi cap
  change ((∏ j ∈ range (i+1+1), g j)*u (i+1+1))^2 < 2^(i+1) at cap
  rw [prod_range_succ,prod_range_succ,mul_assoc _ (g i),mul_assoc,pow_succ 2 i,
    mul_comm (2^i)] at cap
  have gp : 0 < ∏ j ∈ range i, g j := prod_pos fun j _ => (h.move j).1
  exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ gp) 2).trans_lt (cap.trans hi.big)

theorem sandwich (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1)) :
    ∀ᶠ i in atTop, ∀ pin : ℕ → Prop,
      g (i+1) ≤ price b u v pin (b i) i (i+2) ∧
      price b u v pin (b i) i (i+2) ≤ g i*g (i+1) := by
  filter_upwards [room h hb lim] with i big pin
  obtain ⟨⟨f,z,p,w⟩,_,le⟩ := minimum (actual h (a := u) (d := v) (m := i) (n := i+2)
    (pin := pin) (M := b i) (fun _ _ => ⟨rfl,rfl⟩))
  have eq := force h (dvd_refl _) big p (w.le.trans le)
  rw [← w]
  rw [prod_Ico_succ_top (show i ≤ i+1 by omega),prod_Ico_succ_top le_rfl] at w le ⊢
  simp only [Ico_self,prod_empty,one_mul] at w le ⊢
  exact ⟨eq ▸ Nat.le_mul_of_pos_left _ (p.2 i (mem_Ico.mpr (by omega))).1,w.le.trans le⟩

#print axioms unique
#print axioms fromPath
#print axioms truePair
#print axioms force
#print axioms room
#print axioms sandwich
end HiddenCost263
