import Retained

/-! A change of divisibility of U at an old prime touches the entire
old prime power. Entry additionally forces a reduced cancellation. -/
namespace Reentry263
open Filter Finset Joint263 Density263 Finance263 RecordSeries263 Retained263 Budget263

variable {b u v g U p : ℕ → ℕ} {K N i r k : ℕ} (o : Orbit b u v g U)
include o

theorem full (hb : ∀ j, 0 < b j) (pr : r.Prime) (old : r^k ∣ lcmB b i)
    (flip : (r ∣ U i) ≠ (r ∣ U (i+1))) : r^k ∣ shared b i := by
  obtain ⟨q,_,_,e⟩ := relation o i
  have fp : 0 < shared b i := Nat.gcd_pos_of_pos_right _ (hb i)
  by_contra fail
  let t := (shared b i).factorization r
  have tk : t < k := lt_of_not_ge fun z => fail ((pr.pow_dvd_iff_le_factorization fp.ne').mpr z)
  have f : r^t ∣ shared b i := (pr.pow_dvd_iff_le_factorization fp.ne').mpr le_rfl
  have no : ¬ r^(t+1) ∣ shared b i := by
    rw [pr.pow_dvd_iff_le_factorization fp.ne']
    exact Nat.not_succ_le_self _
  have l := (pow_dvd_pow r tk).trans old
  have d := dvd_mul_of_dvd_right l q
  have z : r^(t+1) ∣ shared b i * U (i+1) ↔ r^(t+1) ∣ b i * U i := by
    rw [← e]
    exact (Nat.dvd_add_left d).symm
  have same (a c : ℕ) (dv : r^t ∣ a) (nd : ¬ r^(t+1) ∣ a) :
      r^(t+1) ∣ a*c ↔ r ∣ c := by
    obtain ⟨w,hw⟩ := dv
    rw [pow_succ,hw,mul_assoc]
    have pos := pow_pos pr.pos t
    rw [mul_dvd_mul_iff_left pos.ne']
    have nw : ¬ r ∣ w := by
      intro h
      exact nd (by rw [pow_succ,hw]; exact mul_dvd_mul_left _ h)
    exact ⟨fun h => (pr.dvd_mul.mp h).resolve_left nw,fun h => dvd_mul_of_dvd_right h _⟩
  have bf := f.trans (show shared b i ∣ b i from Nat.gcd_dvd_right _ _)
  rw [same _ _ f no,same _ _ bf (fun h => no (Nat.dvd_gcd l h))] at z
  exact flip (propext z.symm)

theorem entry (hb : ∀ j, 0 < b j) (pr : r.Prime) (kp : 0 < k)
    (old : r^k ∣ lcmB b i) (before : ¬ r ∣ U i) (after : r ∣ U (i+1)) :
    r^k ∣ shared b i ∧ r^(k+1) ∣ g i ∧ r^(2*k+1) ∣ cost g b i := by
  have f := full o hb pr old (by intro eq; exact before (eq.mpr after))
  have gpow : r^(k+1) ∣ g i := by
    rw [multiple o i] at before
    rw [multiple o (i+1)] at after
    rcases pr.dvd_mul.mp after with m | x
    · have z : r^(k+1) ∣ mult u U i*g i := by
        rw [← update o i,pow_succ']
        exact mul_dvd_mul m f
      exact ((pr.coprime_iff_not_dvd.mpr
        (fun h => before (dvd_mul_of_dvd_left h _))).pow_left (k+1)).dvd_of_dvd_mul_left z
    obtain ⟨q,_,rel,_⟩ := relation o i
    have dv : r^k ∣ U i*v i := by
      rw [rel]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right old _) _
    rw [← multiple o i] at before
    have a := ((pr.coprime_iff_not_dvd.mpr before).pow_left k).dvd_of_dvd_mul_left dv
    have z : ¬ r^k ∣ v (i+1) := by
      intro y
      have := (o.data (i+1)).1.coprime_dvd_left x
      exact pr.not_dvd_one (this.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl r)
        ((dvd_pow_self _ kp.ne').trans y))
    exact (Persistence263.exit pr (hb i) (o.data i).2.1 (o.move i).1 (o.data _).2.1
      (o.data i).1 (o.move i).2.1 (o.move i).2.2 a z).2
  exact ⟨f,gpow,by rw [show 2*k+1 = k+1+k by omega,pow_add]; exact mul_dvd_mul gpow f⟩

theorem peak (hb : ∀ j, 0 < b j) (pr : r.Prime) (kp : 0 < k)
    (old : r^k ∣ lcmB b i) (before : ¬ r ∣ U i) (after : r ∣ U (i+1))
    {m : ℕ} (mi : m ≤ i) (l : Low U m) (cap : rate b i < 2) :
    r^k*U m < 2*U i := by
  have f := (entry o hb pr kp old before after).1
  have fp : 0 < shared b i := Nat.gcd_pos_of_pos_right _ (hb i)
  have y := Nat.mul_le_mul (Nat.le_of_dvd fp f) (l (i+1) (by omega))
  have up : 0 < U i := Nat.pos_of_mul_pos_left (show 0 < u i*U i from o.flow.hp i)
  have z : (shared b i:ℝ)*U (i+1) < 2*U i := by
    rw [NearDouble263.scaled o]
    exact mul_lt_mul_of_pos_right cap (by exact_mod_cast up)
  exact y.trans_lt (by exact_mod_cast z)

#print axioms full
#print axioms entry
#print axioms peak
end Reentry263
