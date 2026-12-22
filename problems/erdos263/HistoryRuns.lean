import HistoryWindow

/-! No assumption on the signs or sizes of steps outside the window. -/
namespace HistoryRuns263
open Filter Finset Topology Joint263 Aggregate263 HistoryPrimes263 HistoryWindow263
  ReducedSeries263

def rises (u : ℕ → ℕ) (m n K : ℕ) : Prop :=
  ∀ j ≥ m, j < n → u j < u (j+1) ∧ u (j+1) ≤ u j + K

def expo (K k : ℕ) := 2^K + power K*k

variable {b u v g U : ℕ → ℕ} (h : Orbit b u v g U)
include h

theorem squareCost {m n : ℕ} (mn : m ≤ n) :
    charge v g m n ^ 2 ∣ G g m * G g n := by
  have e : G g n = G g m * ∏ i ∈ Ico m n, g i := (prod_range_mul_prod_Ico g mn).symm
  rw [e,← mul_assoc,charge,mul_pow,← sq]
  exact Nat.mul_dvd_mul_left _ (Aggregate263.square h mn)

theorem stable : ∀ᶠ m in atTop, ∀ n ≥ m, ∀ K, rises u m n K → G g n = G g m := by
  filter_upwards [PrimeCollapse263.rateBound h] with m bd n mn K run
  have all : ∏ i ∈ Ico m n, g i = 1 := by
    apply prod_eq_one
    intro i hi
    obtain ⟨l,r⟩ := mem_Ico.mp hi
    have := (h.move i).1
    have step := (run i l r).1
    by_contra no
    have t := Nat.mul_le_mul_right (u (i+1)) (show 2 ≤ g i by omega)
    have := bd i l
    omega
  rw [show G g n = G g m * ∏ i ∈ Ico m n, g i from (prod_range_mul_prod_Ico g mn).symm,
    all,mul_one]

theorem clean (K : ℕ) : ∀ᶠ m in atTop, ∀ n ≥ m, rises u m n K → lost v m n = 1 := by
  filter_upwards [stable h] with m bd n mn run
  have t := (account h mn).2.1
  rw [bd n mn K run,charge] at t
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left
    (show 0 < G g m from prod_pos fun i _ => (h.move i).1) (by rwa [mul_one]))

omit h in
theorem gain {m n K : ℕ} (mn : m ≤ n) (run : rises u m n K) :
    n-m ≤ u n-u m := by
  have aux (i : ℕ) (mi : m ≤ i) (le : i ≤ n) : u m + (i-m) ≤ u i := by
    induction i,mi using Nat.le_induction with
    | base => simp
    | succ i mi ih =>
      have := ih (by omega)
      have := (run i mi (by omega)).1
      omega
  have := aux n mn le_rfl
  omega

omit h in
private theorem join {a b k n : ℕ} (ha : a^(2*k) < 2^n) (hb : b^(2*k) < 2^n) :
    (a*b)^k < 2^n := by
  rcases le_total a b with l|l
  · rw [pow_mul,sq] at hb
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ l) k).trans_lt hb
  rw [pow_mul,sq] at ha
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ l) k).trans_lt ha

theorem small (C k : ℕ) : ∀ᶠ m in atTop, (C*G g m)^k < 2^m := by
  filter_upwards [Horizon263.prefixSmall h (2*k),eventually_ge_atTop (C^(2*k))] with m cap big
  apply join (big.trans_lt m.lt_two_pow_self)
  have gp := (h.move m).1
  have up := Nat.pos_of_mul_pos_right (show 0 < u (m+1)*U (m+1) from h.flow.hp _)
  rw [prod_range_succ,mul_assoc] at cap
  exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.mul_pos gp up)) _).trans_lt cap

variable (hb : ∀ i, 0 < b i) (lim : Tendsto (fun n => A n / b n) atTop (𝓝 1))
include hb lim

/-- Uniform in the right endpoint. A long interval with bounded upward
steps and large net gain must have lost a large part of the old denominator. -/
theorem interrupted (K k : ℕ) (kp : 0 < K) :
    ∀ᶠ m in atTop, ∀ n ≥ m, (∀ j ≥ m, j < n → u (j+1) ≤ u j + K) →
      (u n-u m)^k < 2^m ∨ 2^m ≤ lost v m n ^ (2*expo K k) := by
  obtain ⟨N,ok⟩ := existsBand hb lim
  let C := scale N + 2
  filter_upwards [small h C (2*expo K k)] with m sm n mn slow
  by_cases large : 2^m ≤ lost v m n ^ (2*expo K k)
  · exact Or.inr large
  left
  let B := C*charge v g m n
  have low : C ≤ B := Nat.le_mul_of_pos_right _ (account h mn).1
  have bp : 0 < B := by unfold C at low; omega
  have a : B^expo K k < 2^m := by
    unfold B charge
    rw [← mul_assoc]
    exact join sm (lt_of_not_ge large)
  have space : B^(2^K) < scale m :=
    ((Nat.pow_le_pow_right bp (show 2^K ≤ expo K k by unfold expo; omega)).trans_lt a).trans_le
      (Nat.pow_le_pow_right (by decide) m.lt_two_pow_self.le)
  have z : 2*charge v g m n ≤ B := Nat.mul_le_mul_right _ (show 2 ≤ C by unfold C; omega)
  have t := budget h hb ok mn kp ((Nat.le_add_right (scale N) 2).trans low) z space slow
  have l : u n-u m ≤ B^power K := by omega
  apply lt_of_le_of_lt (Nat.pow_le_pow_left l k)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right bp (show power K*k ≤ expo K k from Nat.le_add_left _ _)).trans_lt a

/-- The threshold is independent of K. After skipping K steps there is
room to choose K witnesses, and strict growth keeps the same cost. -/
theorem moving :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, ∀ K > 0, rises u m n K →
      n-m ≤ K+(C*G g m)^power K := by
  obtain ⟨N,ok⟩ := existsBand hb lim
  let C := scale N + 2
  refine ⟨C,?_⟩
  filter_upwards [small h C 1,stable h] with m sm st n mn K kp run
  by_cases cut : m+K ≤ n
  · have gp : 0 < G g m := prod_pos fun i _ => (h.move i).1
    have le := Nat.le_of_dvd (show 0 < G g n from prod_pos fun i _ => (h.move i).1)
      (account h cut).2.1
    rw [st n mn K run] at le
    have z := Nat.mul_le_mul (show 2 ≤ C by unfold C; omega) le
    have space : (C*G g m)^(2^K) < scale (m+K) := by
      rw [shift]
      rw [pow_one] at sm
      have l : C*G g m < scale m :=
        sm.trans_le (Nat.pow_le_pow_right (by decide) m.lt_two_pow_self.le)
      exact Nat.pow_lt_pow_left l (by positivity)
    have start := (Nat.le_add_right (scale N) 2).trans (Nat.le_mul_of_pos_right C gp)
    have sub : rises u (m+K) n K := fun j l r => run j (by omega) r
    have t := budget h hb ok cut kp start z space (fun j l r => (sub j l r).2)
    have a := gain cut sub
    omega
  omega

theorem polynomial (K : ℕ) (kp : 0 < K) :
    ∃ C : ℕ, ∀ᶠ m in atTop, ∀ n ≥ m, rises u m n K →
      n-m ≤ (C*G g m)^power K := by
  obtain ⟨N,ok⟩ := existsBand hb lim
  let C := scale N + 2
  refine ⟨C,?_⟩
  filter_upwards [small h C (2^K),clean h K] with m sm cl n mn run
  have eq : charge v g m n = G g m := by rw [charge,cl n mn run,mul_one]
  have gp : 0 < G g m := prod_pos fun i _ => (h.move i).1
  have z : 2*charge v g m n ≤ C*G g m := by
    rw [eq]; exact Nat.mul_le_mul_right _ (by unfold C; omega)
  have space : (C*G g m)^(2^K) < scale m :=
    sm.trans_le (Nat.pow_le_pow_right (by decide) m.lt_two_pow_self.le)
  have start := (Nat.le_add_right (scale N) 2).trans (Nat.le_mul_of_pos_right C gp)
  have t := budget h hb ok mn kp start z space (fun j l r => (run j l r).2)
  exact (gain mn run).trans (by omega)

theorem subexp (K k : ℕ) (kp : 0 < K) :
    ∀ᶠ m in atTop, ∀ n ≥ m, rises u m n K → (n-m)^k < 2^m := by
  obtain ⟨C,ev⟩ := polynomial h hb lim K kp
  filter_upwards [ev,small h C (power K*k)] with m bound cap n mn run
  rw [pow_mul] at cap
  exact (Nat.pow_le_pow_left (bound n mn run) k).trans_lt cap

#print axioms squareCost
#print axioms stable
#print axioms moving
#print axioms clean
#print axioms gain
#print axioms small
#print axioms interrupted
#print axioms polynomial
#print axioms subexp
end HistoryRuns263
