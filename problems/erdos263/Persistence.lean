import NearDouble

/-! Prime powers along reduced tails, including intervals with losses.
Compare Cook, Lemma 7.1 and Corollary 7.2. -/
namespace Persistence263
open Finset Joint263

theorem exit {p k b u v g w z : ℕ} (hp : p.Prime) (bp : 0 < b)
    (vp : 0 < v) (gp : 0 < g) (zp : 0 < z) (cop : u.Coprime v)
    (num : b*u = v + g*w) (den : b*v = g*z)
    (pv : p^k ∣ v) (nz : ¬ p^k ∣ z) : p^k ∣ b ∧ p^(k+1) ∣ g := by
  have bal := congrArg (fun x : ℕ => x.factorization p) den
  simp only [Nat.factorization_mul bp.ne' vp.ne',Nat.factorization_mul gp.ne' zp.ne',
    Finsupp.add_apply] at bal
  have a := (hp.pow_dvd_iff_le_factorization vp.ne').mp pv
  rw [hp.pow_dvd_iff_le_factorization zp.ne'] at nz
  have pb : p^k ∣ b := by
    by_contra no
    rw [hp.pow_dvd_iff_le_factorization bp.ne'] at no
    let d := b.factorization p + 1
    have dv : p^d ∣ v := (hp.pow_dvd_iff_le_factorization vp.ne').mpr (by unfold d; omega)
    have dg : p^d ∣ g := (hp.pow_dvd_iff_le_factorization gp.ne').mpr (by unfold d; omega)
    have db : p^d ∣ b*u := num ▸ dvd_add dv (dvd_mul_of_dvd_left dg _)
    have bad := cop.symm.coprime_dvd_left dv
    have c := (hp.pow_dvd_iff_le_factorization bp.ne').mp (bad.dvd_of_dvd_mul_right db)
    unfold d at c
    omega
  have := (hp.pow_dvd_iff_le_factorization bp.ne').mp pb
  exact ⟨pb,(hp.pow_dvd_iff_le_factorization gp.ne').mpr (by omega)⟩

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem interval (hb : ∀ i, 0 < b i) {p k m n : ℕ} (hp : p.Prime) (mn : m ≤ n)
    (pv : p^k ∣ v m) (nz : ¬ p^k ∣ v n) :
    ∃ i ∈ Ico m n, p^k ∣ b i ∧ p^(k+1) ∣ g i := by
  induction n, mn using Nat.le_induction with
  | base => exact (nz pv).elim
  | succ i le ih =>
    by_cases keep : p^k ∣ v i
    · exact ⟨i,mem_Ico.mpr ⟨le,by omega⟩,exit hp (hb i) (h.data i).2.1
        (h.move i).1 (h.data (i+1)).2.1 (h.data i).1 (h.move i).2.1 (h.move i).2.2 keep nz⟩
    obtain ⟨j,hj,e⟩ := ih keep
    exact ⟨j,mem_Ico.mpr ⟨(mem_Ico.mp hj).1,by have := (mem_Ico.mp hj).2; omega⟩,e⟩

theorem protect (hb : ∀ i, 0 < b i) {p k m n : ℕ} (hp : p.Prime) (mn : m ≤ n)
    (pv : p^k ∣ v m) (small : ∀ i ∈ Ico m n, g i*u (i+1) < p^(k+1)) : p^k ∣ v n := by
  by_contra no
  obtain ⟨i,hi,_,d⟩ := interval h hb hp mn pv no
  have up : 0 < u (i+1) := Nat.pos_of_mul_pos_right
    (show 0 < u (i+1)*U (i+1) from h.flow.hp _)
  exact (small i hi).not_ge ((Nat.le_of_dvd (h.move i).1 d).trans (Nat.le_mul_of_pos_right _ up))

theorem price (hb : ∀ i, 0 < b i) {p k m n : ℕ} (hp : p.Prime) (mn : m ≤ n)
    (pv : p^k ∣ v m) (nz : ¬ p^k ∣ v n) (old : p^k ∣ RecordSeries263.lcmB b m) :
    p^(2*k+1) ∣ ∏ i ∈ Ico m n, cost g b i := by
  obtain ⟨i,hi,d,e⟩ := interval h hb hp mn pv nz
  have le := (mem_Ico.mp hi).1
  have dv : RecordSeries263.lcmB b m ∣ RecordSeries263.lcmB b i :=
    lcm_dvd (fun j hj => dvd_lcm (f := b) (mem_range.mpr ((mem_range.mp hj).trans_le le)))
  have f : p^k ∣ Density263.shared b i := Nat.dvd_gcd (old.trans dv) d
  rw [show 2*k+1 = (k+1)+k by omega,pow_add]
  exact (mul_dvd_mul e f).trans (dvd_prod_of_mem (cost g b) hi)

#print axioms exit
#print axioms interval
#print axioms protect
#print axioms price
end Persistence263
