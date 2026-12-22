import Horizon

/-! A large earlier input must supply a prime to every denominator
in the window. Repeated powers are charged to actual cancellation. -/
namespace HistoryPrimes263
open Filter Finset Joint263 Aggregate263

def G (g : ℕ → ℕ) (n : ℕ) := ∏ j ∈ range n, g j
def charge (v g : ℕ → ℕ) (m n : ℕ) := G g m * lost v m n

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem identity (n : ℕ) : G g n * v n = v 0 * ∏ j ∈ range n, b j := by
  induction n with
  | zero => simp [G]
  | succ i ih =>
    rw [show G g (i+1) = G g i*g i from prod_range_succ _ _,mul_assoc,← (h.move i).2.2,
      mul_comm (b i),← mul_assoc,ih,prod_range_succ,mul_assoc]

lemma old {i m : ℕ} (im : i < m) : b i ∣ G g m * v m := by
  rw [identity h]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_range.mpr im)) _

theorem repeatCost {i j m : ℕ} (ij : i < j) (jm : j < m) :
    Nat.gcd (b i) (b j) ∣ G g m := by
  let d := Nat.gcd (b i) (b j)
  have dv : d ∣ G g j * v j := (Nat.gcd_dvd_left _ _).trans (old h ij)
  have paid : Nat.gcd (v j) (b j) ∣ g j := by
    have e := (localPrice (dvd_refl (v j)) (h.data j).2.1 (h.data j).1
      (h.data (j+1)).1 (h.move j).2.1 (h.move j).2.2).2
    exact (dvd_mul_left _ _).trans e
  have q : Nat.gcd d (v j) ∣ g j :=
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left d _).trans
      (Nat.gcd_dvd_right _ _))).trans paid
  apply dvd_trans _ (show G g (j+1) ∣ G g m from
    prod_dvd_prod_of_subset _ _ g (range_mono jm))
  rw [show G g (j+1) = G g j*g j from prod_range_succ _ _]
  exact (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr dv).trans
    (mul_dvd_mul (Nat.gcd_dvd_right _ _) q)

theorem account {m n : ℕ} (mn : m ≤ n) :
    0 < charge v g m n ∧ charge v g m n ∣ G g n ∧
    charge v g m n * common v m n = G g m * v m := by
  have gp : 0 < G g m := prod_pos fun i _ => (h.move i).1
  have eq : lost v m n * common v m n = v m := Nat.div_mul_cancel (commonDvd le_rfl mn)
  have lp := Nat.pos_of_mul_pos_right (show 0 < lost v m n * common v m n by
    rw [eq]; exact (h.data m).2.1)
  unfold charge
  refine ⟨Nat.mul_pos gp lp,?_,by rw [mul_assoc,eq]⟩
  have a := (dvd_pow_self (lost v m n) (by decide : (2:ℕ) ≠ 0)).trans (square h mn)
  unfold G
  rw [← prod_range_mul_prod_Ico g mn]
  exact Nat.mul_dvd_mul_left _ a

/-- Each power exceeding the charge gives an active prime. Two distinct
inputs cannot both supply powers of the same prime exceeding that charge. -/
theorem supply {m n : ℕ} (mn : m ≤ n) (hb : ∀ i, 0 < b i)
    (K r M : ℕ) (end' : r+K ≤ m)
    (band : ∀ i < K, charge v g m n < b (r+i) ∧ b (r+i) ≤ M) :
    ∃ p : ℕ → ℕ, (∀ i < K, (p i).Prime ∧ p i ≤ M ∧ p i ∣ common v m n) ∧
      ∀ i < K, ∀ j < K, i ≠ j → p i ≠ p j := by
  let D := charge v g m n
  obtain ⟨dp,_,eq⟩ := account h mn
  have sel (i : ℕ) : ∃ p e : ℕ, i < K →
      p.Prime ∧ p^e ∣ b (r+i) ∧ ¬ p^e ∣ D := by
    by_cases hi : i < K
    · have no : ¬ b (r+i) ∣ D := fun d => (band i hi).1.not_ge (Nat.le_of_dvd dp d)
      rw [Nat.dvd_iff_prime_pow_dvd_dvd] at no
      push Not at no
      obtain ⟨p,e,pr,a,c⟩ := no
      exact ⟨p,e,fun _ => ⟨pr,a,c⟩⟩
    exact ⟨0,0,fun l => (hi l).elim⟩
  choose p e w using sel
  refine ⟨p,?_,?_⟩
  · intro i hi
    obtain ⟨pr,a,c⟩ := w i hi
    have nz : e i ≠ 0 := by intro z; rw [z,pow_zero] at c; exact c (one_dvd _)
    have pd := (dvd_pow_self (p i) nz).trans a
    refine ⟨pr,(Nat.le_of_dvd (hb _) pd).trans (band i hi).2,?_⟩
    by_contra no
    apply c
    apply ((pr.coprime_iff_not_dvd.mpr no).pow_left _).dvd_of_dvd_mul_right
    unfold D
    rw [eq]
    exact a.trans (old h (by omega))
  intro i hi j hj ne same
  obtain ⟨pr,a,c⟩ := w i hi
  obtain ⟨_,l,t⟩ := w j hj
  rw [← same] at l t
  have gd : Nat.gcd (b (r+i)) (b (r+j)) ∣ D := by
    apply dvd_trans _ (show G g m ∣ D from dvd_mul_right _ _)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact repeatCost h (by omega) (by omega)
    rw [Nat.gcd_comm]
    exact repeatCost h (by omega) (by omega)
  rcases le_total (e i) (e j) with le|le
  · exact c ((Nat.dvd_gcd a ((pow_dvd_pow _ le).trans l)).trans gd)
  exact t ((Nat.dvd_gcd ((pow_dvd_pow _ le).trans a) l).trans gd)

#print axioms identity
#print axioms repeatCost
#print axioms account
#print axioms supply
end HistoryPrimes263
