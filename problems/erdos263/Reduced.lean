import Mathlib

/-! Exact local constraints on reduced rational tails of a reciprocal series.
Write u/v for the tail, w/z for the next tail and b for the current term's
denominator. All cancellation factors below are for reduced fractions. -/
namespace Reduced263

/-- Cross multiplication uniquely determines the cancellation factor. -/
theorem transition {u v w z b : ℕ} (vz : 0 < v) (bz : 0 < b)
    (cop : w.Coprime z) (step : u * (b*z) = v*z + v*b*w) :
    ∃ g : ℕ, 0 < g ∧ b*u = v + g*w ∧ b*v = g*z := by
  have dv : z ∣ b*v*w := by
    rw [mul_comm b v]
    apply (Nat.dvd_add_right (dvd_mul_left z v)).mp
    rw [← step]
    exact dvd_mul_of_dvd_right (dvd_mul_left z b) u
  obtain ⟨g,hg⟩ := cop.symm.dvd_of_dvd_mul_right dv
  refine ⟨g,?_,?_,hg.trans (mul_comm _ _)⟩
  · have : 0 < z*g := hg ▸ Nat.mul_pos bz vz
    exact Nat.pos_of_mul_pos_left this
  · have zp : 0 < z := Nat.pos_of_mul_pos_right (show 0 < z*g from hg ▸ Nat.mul_pos bz vz)
    apply Nat.eq_of_mul_eq_mul_left zp
    calc
      z*(b*u) = u*(b*z) := by ring
      _ = v*z + v*b*w := step
      _ = z*(v+g*w) := by rw [mul_comm v b, hg]; ring

/-- A prime lost from v divides b and its square divides the cancellation. -/
theorem loss {p b u v g w z : ℕ} (hp : p.Prime) (cop : u.Coprime v)
    (num : b*u = v + g*w) (den : b*v = g*z)
    (pv : p ∣ v) (nz : ¬ p ∣ z) : p ∣ b ∧ p^2 ∣ g := by
  have pg := (hp.dvd_mul.mp (show p ∣ g*z from den ▸ dvd_mul_of_dvd_right pv b)).resolve_right nz
  have pu : ¬ p ∣ u := fun h => hp.not_dvd_one (cop ▸ Nat.dvd_gcd h pv)
  have pb := (hp.dvd_mul.mp (show p ∣ b*u by
    rw [num]; exact dvd_add pv (dvd_mul_of_dvd_left pg w))).resolve_right pu
  refine ⟨pb, ?_⟩
  have d : p^2 ∣ g*z := by rw [← den,sq]; exact mul_dvd_mul pb pv
  exact ((hp.coprime_iff_not_dvd.mpr nz).pow_left 2).dvd_of_dvd_mul_right d

/-- With both tails reduced the cancellation can be calculated using b². -/
theorem cancel {b u v g w z : ℕ} (a : u.Coprime v) (c : w.Coprime z)
    (num : b*u = v + g*w) (den : b*v = g*z) :
    (g*w).gcd (b^2) = g := by
  have ca : u.Coprime (g*w) := by
    apply Nat.eq_one_of_dvd_one
    rw [← show u.gcd v = 1 from a]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.dvd_add_left (Nat.gcd_dvd_right u (g*w))).mp
      (num ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) b))
  have h : (g*w).gcd (b^2*u) = (g*w).gcd (b*v) := by
    rw [sq, mul_assoc, num, mul_add, Nat.gcd_add_mul_right_right]
  rw [← Nat.gcd_comm (b^2*u), ca.gcd_mul_right_cancel, Nat.gcd_comm, den,
    Nat.gcd_mul_left, show w.gcd z = 1 from c, mul_one] at h
  exact h

/-- Eliminate v and z from two consecutive steps. -/
theorem consecutive {b c u v g w z h x : ℕ}
    (num : b*u = v + g*w) (den : b*v = g*z) (next : c*w = z+h*x) :
    b^2*u + g*h*x = (b+c)*g*w := by
  linear_combination b*num + den - g*next

open Filter

/-- A fixed collection of persistent primes excludes a full periodic block. -/
theorem avoid (u v : ℕ → ℕ) (cop : ∀ n, (u n).Coprime (v n))
    (many : ∀ M : ℕ, ∃ p > M, p.Prime ∧ ∀ᶠ n in atTop, p ∣ v n)
    (k : ℕ) :
    ∃ M r N : ℕ, 0 < M ∧ ∀ t : ℕ, t ≡ r [MOD M] →
      ∀ n ≥ N, ∀ i < k, u n ≠ t+i := by
  induction k with
  | zero => exact ⟨1,0,0,by decide,by intros; omega⟩
  | succ k ih =>
    obtain ⟨M,r,N,pos,old⟩ := ih
    obtain ⟨p,pm,prime,late⟩ := many M
    obtain ⟨J,hJ⟩ := eventually_atTop.1 late
    have cp := (prime.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ M from fun h => pm.not_ge (Nat.le_of_dvd pos h))).symm
    obtain ⟨s,sr,sp⟩ := Nat.chineseRemainder cp r (p-k%p)
    refine ⟨M*p,s,max N J,Nat.mul_pos pos prime.pos,?_⟩
    intro t ht n hn i hi
    by_cases h : i < k
    · exact old t ((ht.of_dvd (dvd_mul_right M p)).trans sr) n (by omega) i h
    have ik : i = k := by omega
    subst i
    intro hit
    have eq := ((ht.of_dvd (dvd_mul_left p M)).trans sp).add
      (show k ≡ k%p [MOD p] by simp [Nat.ModEq])
    rw [Nat.sub_add_cancel (Nat.mod_lt k prime.pos).le, ← hit] at eq
    have d := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
    exact prime.not_dvd_one ((cop n) ▸ Nat.dvd_gcd d (hJ n (by omega)))

/-- If the reduced numerator escapes with bounded upward jumps, then
arbitrarily large primes must be lost, at a cost of at least their square. -/
theorem dichotomy (b u v g : ℕ → ℕ)
    (cop : ∀ n, (u n).Coprime (v n)) (pos : ∀ n, 0 < v n)
    (num : ∀ n, b n*u n = v n + g n*u (n+1))
    (den : ∀ n, b n*v n = g n*v (n+1))
    (fresh : ∀ M : ℕ, 0 < M → ∃ i, 1 < b i ∧ M.Coprime (b i))
    (escape : Tendsto u atTop atTop) (K N : ℕ) :
    (∃ n ≥ N, u n + K < u (n+1)) ∨
    ∃ n ≥ N, ∃ p > K, p.Prime ∧ p ∣ v n ∧ ¬ p ∣ v (n+1) ∧ p ∣ b n ∧ p^2 ∣ g n := by
  by_contra! h
  have many : ∀ M : ℕ, ∃ p > M, p.Prime ∧ ∀ᶠ n in atTop, p ∣ v n := by
    intro M
    let B := max M K
    let F := (Nat.factorial B) * ∏ j ∈ Finset.range N, b j
    have bp (i : ℕ) : 0 < b i := by
      by_contra! hi
      have := num i
      rw [show b i = 0 by omega, zero_mul] at this
      have := pos i
      omega
    have fp : 0 < F := Nat.mul_pos (Nat.factorial_pos B) (Finset.prod_pos fun i _ => bp i)
    obtain ⟨i,bi,fi⟩ := fresh F fp
    obtain ⟨p,prime,pb⟩ := Nat.exists_prime_and_dvd bi.ne'
    have nf : ¬ p ∣ F := fun d => prime.not_dvd_one (fi ▸ Nat.dvd_gcd d pb)
    have big : B < p := by
      by_contra! small
      exact nf (dvd_mul_of_dvd_left (Nat.dvd_factorial prime.pos small) _)
    have ni : N ≤ i := by
      by_contra! early
      exact nf (dvd_mul_of_dvd_right (pb.trans (Finset.dvd_prod_of_mem b
        (Finset.mem_range.mpr early))) _)
    have keep (j : ℕ) (nj : N ≤ j) (d : p ∣ v j) : p ∣ v (j+1) := by
      by_contra gone
      obtain ⟨q,r⟩ := loss prime (cop j) (num j) (den j) d gone
      exact h.2 j nj p (by unfold B at big; omega) prime d gone q r
    have first : p ∣ v (i+1) := by
      by_cases d : p ∣ v i
      · exact keep i ni d
      have pg : ¬ p ∣ g i := by
        intro pg
        apply d
        apply (Nat.dvd_add_left (dvd_mul_of_dvd_left pg (u (i+1)))).mp
        rw [← num]
        exact dvd_mul_of_dvd_left pb _
      exact (prime.dvd_mul.mp (show p ∣ g i*v (i+1) by
        rw [← den]; exact dvd_mul_of_dvd_left pb _)).resolve_left pg
    refine ⟨p,by unfold B at big; omega,prime,eventually_atTop.2 ⟨i+1,?_⟩⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact first
    | succ j hj ih => exact keep j (by omega) ih
  obtain ⟨M,r,J,mp,block⟩ := avoid u v cop many (K+1)
  let a := max N J
  let t := r + u a * M
  have start : u a ≤ t := by
    have := Nat.mul_le_mul_left (u a) mp
    unfold t
    omega
  have eq : t ≡ r [MOD M] := by simp [Nat.ModEq,t]
  have trapped : ∀ n ≥ a, u n ≤ t := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact start
    | succ j hj ih =>
      have step := h.1 j (show N ≤ j by unfold a at hj; omega)
      by_contra! above
      exact block t eq (j+1) (by unfold a at hj; omega) (u (j+1)-t) (by omega) (by omega)
  obtain ⟨i,hi⟩ := eventually_atTop.1 (escape.eventually (eventually_gt_atTop t))
  exact (hi (max i a) (le_max_left _ _)).not_ge (trapped _ (le_max_right _ _))

/-- A CRT interval that must be hit in a bounded-step walk. -/
theorem hitBlock (u p : ℕ → ℕ) (m n K : ℕ) (mn : m ≤ n)
    (pos : ∀ i < K, 0 < p i)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (gain : u m + (∏ i ∈ Finset.range K, p i) ≤ u n)
    (slow : ∀ j, m ≤ j → j < n → u (j+1) ≤ u j + K) :
    ∃ j, m ≤ j ∧ j ≤ n ∧ ∃ i < K, p i ∣ u j := by
  by_contra! no
  let a := fun i => p i - (u m + 1 + i) % p i
  have nz : ∀ i ∈ Finset.range K, p i ≠ 0 :=
    fun i hi => (pos i (Finset.mem_range.mp hi)).ne'
  have cp : Set.Pairwise (↑(Finset.range K) : Set ℕ) (fun i j => (p i).Coprime (p j)) :=
    fun i hi j hj => pair i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  let r := Nat.chineseRemainderOfFinset a p (Finset.range K) nz cp
  have bound : r.val < ∏ i ∈ Finset.range K, p i :=
    Nat.chineseRemainderOfFinset_lt_prod a p nz cp
  let t := u m + 1 + r.val
  have trapped : ∀ j ≥ m, j ≤ n → u j < t := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => unfold t; omega
    | succ j hj ih =>
      intro up
      have step := slow j hj (by omega)
      have prev := ih (by omega)
      by_contra! hit
      let i := u (j+1) - t
      have hi : i < K := by unfold i; omega
      have eq := (r.property i (Finset.mem_range.mpr hi)).add
        (show u m+1+i ≡ (u m+1+i)%p i [MOD p i] by simp [Nat.ModEq])
      change r.val + _ ≡ p i - _ + _ [MOD p i] at eq
      rw [Nat.sub_add_cancel (Nat.mod_lt _ (pos i hi)).le,
        show r.val + (u m+1+i) = u (j+1) by unfold i; unfold t at *; omega] at eq
      have d := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
      exact no (j+1) (by omega) up i hi d
  have := trapped n mn le_rfl
  unfold t at this
  omega

/-- A finite alternative. Pick any K distinct prime factors of the current
denominator. Before the numerator gains their product, a step must advance
more than K or one selected prime must be lost. -/
theorem window (b u v g p : ℕ → ℕ) (m n K : ℕ) (mn : m ≤ n)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (pr : ∀ i < K, (p i).Prime) (init : ∀ i < K, p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (gain : u m + (∏ i ∈ Finset.range K, p i) ≤ u n) :
    ∃ j, m ≤ j ∧ j < n ∧ (u j + K < u (j+1) ∨
      ∃ i < K, p i ∣ v j ∧ ¬ p i ∣ v (j+1) ∧ p i ∣ b j ∧ p i ^ 2 ∣ g j) := by
  by_contra! h
  have stay (i : ℕ) (hi : i < K) (j : ℕ) (lo : m ≤ j) (up : j ≤ n) : p i ∣ v j := by
    induction j, lo using Nat.le_induction with
    | base => exact init i hi
    | succ j hj ih =>
      have d := ih (by omega)
      by_contra gone
      obtain ⟨q,r⟩ := loss (pr i hi) (cop j) (num j) (den j) d gone
      exact (h j hj (by omega)).2 i hi d gone q r
  obtain ⟨j,lo,up,i,hi,d⟩ := hitBlock u p m n K mn (fun i hi => (pr i hi).pos)
    pair gain (fun j hj jn => (h j hj jn).1)
  exact (pr i hi).not_dvd_one ((cop j) ▸ Nat.dvd_gcd d (stay i hi j lo up))

/-- If any divisor of the starting denominator divides a later reduced
numerator, its entire square has been paid in cancellations. -/
theorem cost (b u v g : ℕ → ℕ) (m j : ℕ) (mj : m ≤ j)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (d : ℕ) (dv : d ∣ v m) (du : d ∣ u j) :
    d^2 ∣ ∏ t ∈ Finset.Ico m j, g t := by
  let P (k : ℕ) := ∏ t ∈ Finset.Ico m k, b t
  let G (k : ℕ) := ∏ t ∈ Finset.Ico m k, g t
  have inv : ∀ k ≥ m, P k*v m = G k*v k ∧
      ∃ s, P k*u m = v m*s + G k*u k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨by simp [P,G],0,by simp [P,G]⟩
    | succ k hk ih =>
      obtain ⟨e,s,r⟩ := ih
      have pb : P (k+1) = P k*b k := Finset.prod_Ico_succ_top hk b
      have pg : G (k+1) = G k*g k := Finset.prod_Ico_succ_top hk g
      rw [pb,pg]
      constructor
      · linear_combination b k*e + G k*den k
      · refine ⟨s*b k+P k,?_⟩
        linear_combination b k*r + G k*num k - e
  obtain ⟨e,s,r⟩ := inv j mj
  have dm : d.Coprime (u m) := (cop m).symm.coprime_dvd_left dv
  have dj : d.Coprime (v j) := (cop j).coprime_dvd_left du
  have dp : d ∣ P j := dm.dvd_of_dvd_mul_right (by
    rw [r]; exact dvd_add (dvd_mul_of_dvd_left dv s) (dvd_mul_of_dvd_right du _))
  apply (dj.pow_left 2).dvd_of_dvd_mul_right
  change d^2 ∣ G j*v j
  rw [← e,sq]
  exact mul_dvd_mul dp dv

/-- Adaptive finite barrier for any pairwise coprime composite factors. -/
theorem budget (b u v g p : ℕ → ℕ) (m n K : ℕ) (mn : m ≤ n)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (pos : ∀ i < K, 0 < p i) (init : ∀ i < K, p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (gain : u m + (∏ i ∈ Finset.range K, p i) ≤ u n)
    (slow : ∀ j, m ≤ j → j < n → u (j+1) ≤ u j + K) :
    ∃ i < K, p i ^ 2 ∣ ∏ t ∈ Finset.Ico m n, g t := by
  obtain ⟨j,lo,up,i,hi,d⟩ := hitBlock u p m n K mn pos pair gain slow
  refine ⟨i,hi,(cost b u v g m j lo cop num den _ (init i hi) d).trans ?_⟩
  exact Finset.prod_dvd_prod_of_subset _ _ g (Finset.Ico_subset_Ico_right up)

/-- If the lower envelope makes the first possible prime loss too expensive,
the window forces an actual jump. No persistence hypothesis is needed. -/
theorem costly (b u v g p : ℕ → ℕ) (m K B : ℕ)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (pos : ∀ i, 0 < g i) (escape : Tendsto u atTop atTop)
    (small : ∀ j ≥ m, g j * u (j+1) < 2 * u j)
    (floorB : ∀ j ≥ m, B ≤ u j)
    (pr : ∀ i < K, (p i).Prime) (init : ∀ i < K, p i ∣ v m)
    (pair : ∀ i < K, ∀ j < K, i ≠ j → (p i).Coprime (p j))
    (costly : ∀ i < K, 2*(u m + ∏ t ∈ Finset.range K, p t) ≤ p i ^ 2 * B) :
    ∃ j ≥ m, u j + K < u (j+1) := by
  let S := u m + ∏ t ∈ Finset.range K, p t
  have reached : ∃ n, m ≤ n ∧ S ≤ u n := by
    obtain ⟨j,hj⟩ := eventually_atTop.1 (escape.eventually (eventually_ge_atTop S))
    exact ⟨max m j,le_max_left _ _,hj _ (le_max_right _ _)⟩
  classical
  obtain ⟨mn,gain⟩ := Nat.find_spec reached
  obtain ⟨j,lo,up,alt⟩ := window b u v g p m _ K mn cop num den pr init pair gain
  rcases alt with jump | ⟨i,hi,_,_,_,d⟩
  · exact ⟨j,lo,jump⟩
  · have below : u j < S := lt_of_not_ge fun h => (Nat.find_min reached up) ⟨lo,h⟩
    have e : 2*S ≤ g j*u (j+1) := (costly i hi).trans
      (Nat.mul_le_mul (Nat.le_of_dvd (pos j) d) (floorB _ (by omega)))
    have := small j lo
    omega

/-- Pick a minimum of the entire remaining tail and use just one prime. -/
theorem two (b u v g : ℕ → ℕ)
    (cop : ∀ i, (u i).Coprime (v i))
    (num : ∀ i, b i*u i = v i + g i*u (i+1))
    (den : ∀ i, b i*v i = g i*v (i+1))
    (pos : ∀ i, 0 < g i) (escape : Tendsto u atTop atTop)
    (small : ∀ᶠ j in atTop, g j * u (j+1) < 2 * u j ∧ 1 < v j)
    (N : ℕ) : ∃ j ≥ N, u j + 1 < u (j+1) := by
  classical
  obtain ⟨a,ha⟩ := eventually_atTop.1 (small.and (escape.eventually (eventually_ge_atTop 2)))
  have existsVal : ∃ x, ∃ i ≥ max a N, u i = x := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨m,hm,em⟩ := Nat.find_spec existsVal
  have low (j : ℕ) (hj : m ≤ j) : u m ≤ u j := by
    rw [em]
    exact Nat.find_min' existsVal ⟨j,hm.trans hj,rfl⟩
  obtain ⟨⟨_,vm⟩,um⟩ := ha m (by omega)
  obtain ⟨p,hp,pv⟩ := Nat.exists_prime_and_dvd vm.ne'
  have cost : 2*(u m + p) ≤ p^2*u m := by
    have h := hp.two_le
    nlinarith [Nat.mul_le_mul_right (u m) (show 2*p ≤ p^2 by nlinarith),
      show 2*u m + 2*p ≤ 2*p*u m by nlinarith]
  obtain ⟨j,hj,step⟩ := costly b u v g (fun _ => p) m 1 (u m) cop num den pos escape
    (fun j hj => (ha j (by omega)).1.1) low (fun _ _ => hp) (fun _ _ => pv)
    (by intros; omega) (by simpa using cost)
  exact ⟨j,by omega,step⟩

#print axioms budget
#print axioms transition
#print axioms cancel
#print axioms consecutive
#print axioms dichotomy
#print axioms window
#print axioms costly
#print axioms two
end Reduced263
