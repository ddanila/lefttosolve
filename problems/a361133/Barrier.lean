import Mathlib

/-! A361133. A missing prime trigger creates barriers to rapid changes of trigger.
The arguments concern the prime chosen by the greedy rule, including the fallback. -/
namespace PrimeBarrier

def Smooth (p t x : ℕ) : Prop :=
  0 < x ∧ ∀ r : ℕ, r.Prime → r ∣ x → r = p ∨ r = t

variable {p t K x y : ℕ}

lemma Smooth.mul (hx : Smooth p t x) (hy : Smooth p t y) : Smooth p t (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, fun r hr h => ?_⟩
  exact (hr.dvd_mul.mp h).elim (hx.2 r hr) (hy.2 r hr)

lemma Smooth.pow (hx : Smooth p t x) (i : ℕ) : Smooth p t (x^i) :=
  ⟨pow_pos hx.1 _, fun r hr h => hx.2 r hr (hr.dvd_of_dvd_pow h)⟩

lemma left (hp : p.Prime) : Smooth p t p :=
  ⟨hp.pos, fun _ hr h => Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)⟩

lemma right (ht : t.Prime) : Smooth p t t :=
  ⟨ht.pos, fun _ hr h => Or.inr ((Nat.prime_dvd_prime_iff_eq hr ht).mp h)⟩

/-- Two distinct smooth products with ratio less than 1 + 1/K. -/
lemma close (hp : p.Prime) (ht : t.Prime) (hne : t ≠ p) (hk : 0 < K) :
    ∃ a b, Smooth p t a ∧ Smooth p t b ∧ a < b ∧ K*b < (K+1)*a := by
  let d (i : ℕ) := p ^ Nat.log p (t^i)
  have dp (i) : 0 < d i := pow_pos hp.pos _
  have low (i) : d i ≤ t^i := Nat.pow_log_le_self _ (pow_pos ht.pos i).ne'
  let box (i : ℕ) : Fin (K*p) :=
    ⟨K*t^i / d i, by
      apply (Nat.div_lt_iff_lt_mul (dp i)).mpr
      rw [mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ hk
      simpa only [pow_succ', d] using Nat.lt_pow_succ_log_self hp.one_lt (t^i)⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite box
  have cmp (i j : ℕ) (e : box i = box j) :
      K*(t^i*d j) < (K+1)*(t^j*d i) := by
    have eq : K*t^i / d i = K*t^j / d j := congrArg Fin.val e
    have u := Nat.lt_mul_div_succ (K*t^i) (dp i)
    rw [eq] at u
    calc
      _ = K*t^i*d j := by ring
      _ < d i * (K*t^j / d j + 1) * d j := Nat.mul_lt_mul_of_pos_right u (dp j)
      _ = (K*t^j / d j*d j + d j)*d i := by ring
      _ ≤ (K*t^j + t^j)*d i := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_mul_le_self _ _) (low j))
      _ = _ := by ring
  have ne : t^i*d j ≠ t^j*d i := by
    intro eq
    apply hij
    have e := congrArg (fun n : ℕ => n.factorization t) eq
    rw [Nat.factorization_mul (pow_pos ht.pos _).ne' (dp j).ne',
        Nat.factorization_mul (pow_pos ht.pos _).ne' (dp i).ne'] at e
    simpa [d, ht.factorization_pow, hp.factorization_pow, hne, Ne.symm hne] using e
  have sm (i j) : Smooth p t (t^i*d j) :=
    ((right ht).pow i).mul ((left hp).pow _)
  rcases ne.lt_or_gt with h|h
  · exact ⟨_, _, sm i j, sm j i, h, cmp j i he.symm⟩
  · exact ⟨_, _, sm j i, sm i j, h, cmp i j he⟩


lemma grid (hp : p.Prime) (ht : t.Prime) (hne : t ≠ p) (hk : 0 < K) :
    ∃ B : ℕ, ∀ x : ℕ, B ≤ x →
      ∃ z, Smooth p t z ∧ t ∣ z ∧ x < z ∧ K*z < (K+1)*x := by
  obtain ⟨a,b,ha,hb,hab,hr⟩ := close hp ht hne hk
  have ap := ha.1
  have tp := ht.pos
  have bp := hb.1
  have pp := hp.pos
  have ratio : (1:ℚ) < b / (a:ℚ) := by
    exact (one_lt_div (by positivity)).mpr (by exact_mod_cast hab)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (p:ℚ) ratio
  rw [div_pow, lt_div_iff₀ (by positivity)] at hN
  have big : p*a^N < b^N := by exact_mod_cast hN
  refine ⟨t*a^N, fun x hx => ?_⟩
  have hta : 0 < t*a^N := by positivity
  let e := Nat.log p (x / (t*a^N))
  have lo : p^e * (t*a^N) ≤ x := by
    apply (Nat.le_div_iff_mul_le hta).mp
    exact Nat.pow_log_le_self _ (Nat.div_pos hx hta).ne'
  have hi : x < p^(e+1) * (t*a^N) :=
    (Nat.div_lt_iff_lt_mul hta).mp (Nat.lt_pow_succ_log_self hp.one_lt _)
  let c := p^e*t
  have cp : 0 < c := by unfold c; positivity
  let F (i : ℕ) := c * a^(N-i) * b^i
  have start : F 0 ≤ x := by simpa [F,c,mul_assoc] using lo
  have last : x < F N := by
    calc
      x < p^(e+1) * (t*a^N) := hi
      _ = c * (p*a^N) := by unfold c; ring
      _ < c * b^N := Nat.mul_lt_mul_of_pos_left big cp
      _ = F N := by simp [F]
  have hits : ∃ i, x < F i := ⟨N,last⟩
  generalize heq : Nat.find hits = i
  have he := Nat.find_spec hits
  have hle := Nat.find_min' hits last
  rw [heq] at he hle
  cases i with
  | zero => omega
  | succ i =>
    have prev : F i ≤ x := le_of_not_gt (Nat.find_min hits (m := i) (by omega))
    have cs : Smooth p t c := ((left hp).pow e).mul (right ht)
    refine ⟨F (i+1), (cs.mul (ha.pow _)).mul (hb.pow _), ?_, he, ?_⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    calc
      K * F (i+1) = c*a^(N-(i+1))*b^i*(K*b) := by unfold F; ring
      _ < c*a^(N-(i+1))*b^i*((K+1)*a) := Nat.mul_lt_mul_of_pos_left hr (by positivity)
      _ = (K+1)*F i := by
        unfold F
        rw [show N-i = N-(i+1)+1 by omega, pow_succ]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ prev

/-- Uniform in the new prime. Above (2K+1)*p a single power of p suffices. -/
lemma uniform (hp : p.Prime) (hk : 0 < K) :
    ∃ B : ℕ, ∀ t x : ℕ, t.Prime → t ≠ p → K < t → t ∣ x → B < x →
      ∃ z, Smooth p t z ∧ t ∣ z ∧ x < z ∧ (2*K+1)*z < 2*t*x := by
  have aux (r : ℕ) : ∃ B : ℕ, r.Prime → r ≠ p → ∀ x : ℕ, B ≤ x →
      ∃ z, Smooth p r z ∧ r ∣ z ∧ x < z ∧ 4*K*z < (4*K+1)*x := by
    by_cases h : r.Prime ∧ r ≠ p
    · obtain ⟨B,hB⟩ := grid hp (t := r) (K := 4*K) h.1 h.2 (by omega)
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨0, fun a b => (h ⟨a,b⟩).elim⟩
  choose B hB using aux
  refine ⟨(Finset.range ((2*K+1)*p+1)).sup B, ?_⟩
  intro t x ht hne hkt hd hx
  by_cases small : t ≤ (2*K+1)*p
  · have le := Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_of_le small))
    obtain ⟨z,hz,dz,xz,bz⟩ := hB t ht hne x (le.trans hx.le)
    refine ⟨z,hz,dz,xz,?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := 4*K)
    calc
      _ = (2*K+1)*(4*K*z) := by ring
      _ < (2*K+1)*((4*K+1)*x) := Nat.mul_lt_mul_of_pos_left bz (by omega)
      _ ≤ 4*K*(2*t*x) := by
        rw [← mul_assoc, ← mul_assoc]
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_left K hkt]
  · obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hx)
    let e := Nat.log p m
    have lo : p^e ≤ m := Nat.pow_log_le_self _ hm.ne'
    have hi : m < p^(e+1) := Nat.lt_pow_succ_log_self hp.one_lt _
    refine ⟨t*p^(e+1), (right ht).mul ((left hp).pow _), dvd_mul_right _ _,
      Nat.mul_lt_mul_of_pos_left hi ht.pos, ?_⟩
    calc
      _ = ((2*K+1)*p)*(t*p^e) := by ring
      _ ≤ ((2*K+1)*p)*(t*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lo)
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- Each chosen output is least among unused multiples of its trigger. -/
def LeastAt (a : ℕ → ℕ) (n r : ℕ) : Prop :=
  r.Prime ∧ r ∣ a n ∧ ∀ m : ℕ, 0 < m → r ∣ m → (∀ k < n, a k ≠ m) → a n ≤ m

/-- An omitted multiple of p forces a bound on a later choice via t.
The new trigger t must divide the earlier value, and cannot have been
used strictly between the two positions. -/
theorem barrier {a r : ℕ → ℕ} (initial : ∀ i < 3, a i ≤ 3)
    (fresh : Function.Injective a) (rule : ∀ i, 3 ≤ i → LeastAt a i (r i))
    (hp : p.Prime) (missing : ∃ m : ℕ, 0 < m ∧ p ∣ m ∧ ∀ i, a i ≠ m)
    (hk : 0 < K) :
    ∃ B, ∀ i j, i < j → B < a i → K < r j → r j ∣ a i →
      (∀ k, i < k → k < j → r k ≠ r j) → (2*K+1)*a j < 2*r j*a i := by
  obtain ⟨m,hm,dm,om⟩ := missing
  obtain ⟨B,hB⟩ := uniform hp hk
  refine ⟨B+m+3, ?_⟩
  intro i j ij hi hj dv gap
  have il : 3 ≤ i := by by_contra! h; have := initial i h; omega
  have sel := rule j (by omega)
  by_cases he : r j = p
  · have le := sel.2.2 m hm (he.symm ▸ dm) (fun k _ => om k)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (a j) (show 2*K+1 ≤ 2*r j by omega))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  obtain ⟨z,hz,dz,xz,bz⟩ := hB _ _ sel.1 he hj dv (by omega)
  suffices a j ≤ z from lt_of_le_of_lt (Nat.mul_le_mul_left _ this) bz
  apply sel.2.2 z hz.1 dz
  intro l lj eq
  have ll : 3 ≤ l := by by_contra! h; have := initial l h; omega
  have prev := rule l ll
  rcases hz.2 (r l) prev.1 (eq ▸ prev.2.1) with h|h
  · have le := prev.2.2 m hm (h.symm ▸ dm) (fun k _ => om k)
    omega
  · have li : l ≤ i := le_of_not_gt fun lt => gap _ lt lj h
    have le := prev.2.2 (a i) (by omega) (h.symm ▸ dv)
      (fun k kl e => (kl.trans_le li).ne (fresh e))
    omega

/-- A trigger above K cannot take a q-multiple in the stated window. -/
theorem exclude {a r : ℕ → ℕ} (initial : ∀ i < 3, a i ≤ 3)
    (fresh : Function.Injective a) (rule : ∀ i, 3 ≤ i → LeastAt a i (r i))
    (hp : p.Prime) (missing : ∃ m : ℕ, 0 < m ∧ p ∣ m ∧ ∀ i, a i ≠ m)
    (hk : 0 < K) :
    ∃ B, ∀ i j q, i < j → B < a i → K < r j → r j ∣ a i →
      (∀ k, i < k → k < j → r k ≠ r j) →
      2*a i ≤ (2*K+1)*q → a j < r j*q := by
  obtain ⟨B,hB⟩ := barrier initial fresh rule hp missing hk
  refine ⟨B, fun i j q ij hi hj dv gap bound => ?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := 2*K+1)
  exact (hB i j ij hi hj dv gap).trans_le (by
    calc
      _ = r j*(2*a i) := by ring
      _ ≤ r j*((2*K+1)*q) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring)

/- The following two definitions are from @Alienchisel's upstream statement
   statements/oeis-a361133.lean, Git blob 51d3fe1659506ebe628cd00ea09c0917a1b15850. -/
def InPrimeDifference (h j p : ℕ) : Prop :=
  p.Prime ∧ ((p ∣ h ∧ ¬ (p ∣ j)) ∨ (p ∣ j ∧ ¬ (p ∣ h)))

def AllowedByDivisibility (h i j v : ℕ) : Prop :=
  (∃ p : ℕ, IsGreatest {q : ℕ | InPrimeDifference h j q} p ∧ p ∣ v) ∨
    ((∀ p : ℕ, ¬ InPrimeDifference h j p) ∧ 1 < Nat.gcd v i)

def Greedy (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n + 3, a k ≠ v) ∧
        AllowedByDivisibility (a n) (a (n + 1)) (a (n + 2)) v} (a (n + 3))

def Trigger (h i j t : ℕ) : Prop :=
  IsGreatest {q : ℕ | InPrimeDifference h j q} t ∨
    ((∀ q : ℕ, ¬ InPrimeDifference h j q) ∧ t ∣ i)

def Follows (a r : ℕ → ℕ) : Prop :=
  ∀ i, 3 ≤ i → Trigger (a (i-3)) (a (i-2)) (a (i-1)) (r i)

theorem extract {a : ℕ → ℕ} (h : Greedy a) :
    ∃ r : ℕ → ℕ, Follows a r ∧ ∀ i, 3 ≤ i → LeastAt a i (r i) ∧
      (r i ∣ a (i-3) ∨ r i ∣ a (i-2) ∨ r i ∣ a (i-1)) := by
  have one (n : ℕ) : ∃ t, Trigger (a n) (a (n+1)) (a (n+2)) t ∧ LeastAt a (n+3) t ∧
      (t ∣ a n ∨ t ∣ a (n+1) ∨ t ∣ a (n+2)) := by
    obtain ⟨⟨_,_,ok⟩,minimal⟩ := h n
    rcases ok with ⟨t,ht,td⟩ | ⟨empty,hg⟩
    · have diff : InPrimeDifference (a n) (a (n+2)) t := ht.1
      refine ⟨t, Or.inl ht, ⟨diff.1,td,fun m hm dm fm => minimal ⟨hm,fm,Or.inl ⟨t,ht,dm⟩⟩⟩, ?_⟩
      exact diff.2.elim (fun x => Or.inl x.1) (fun x => Or.inr (Or.inr x.1))
    · obtain ⟨t,ht,dt⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (a (n+3)) (a (n+1)) ≠ 1 by omega)
      obtain ⟨d1,d2⟩ := Nat.dvd_gcd_iff.mp dt
      refine ⟨t,Or.inr ⟨empty,d2⟩,⟨ht,d1,?_⟩,Or.inr (Or.inl d2)⟩
      intro m hm dm fm
      exact minimal ⟨hm,fm,Or.inr ⟨empty, ht.one_lt.trans_le
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd dm d2))⟩⟩
  choose t ht using one
  refine ⟨fun i => t (i-3), ?_, ?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa using (ht n).1
  · intro i hi
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa using (ht n).2

/-- If a positive multiple of p is omitted, any sufficiently late q-multiple
selected via a different prime t > K requires a large recent multiple of t.
The assertion is uniform in q and in t. -/
theorem obstruction {a : ℕ → ℕ} (initial : ∀ i < 3, a i ≤ 3)
    (fresh : Function.Injective a) (h : Greedy a)
    (hp : p.Prime) (missing : ∃ m : ℕ, 0 < m ∧ p ∣ m ∧ ∀ i, a i ≠ m) :
    ∃ r : ℕ → ℕ, Follows a r ∧ (∀ i, 3 ≤ i → LeastAt a i (r i)) ∧
      ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ j q : ℕ, N ≤ j → q.Prime → q ∣ a j →
        r j ≠ q → K < r j →
        ∃ i, j-3 ≤ i ∧ i < j ∧ r j ∣ a i ∧ (2*K+1)*q < 2*a i := by
  obtain ⟨r,follow,hr⟩ := extract h
  have rule := fun i hi => (hr i hi).1
  refine ⟨r,follow,rule,fun K hk => ?_⟩
  obtain ⟨B,hB⟩ := exclude initial fresh rule hp missing hk
  obtain ⟨M,hM⟩ := ((Set.finite_Iic B).preimage fresh.injOn).bddAbove
  refine ⟨M+7, ?_⟩
  intro j q late hq dq ne big
  have jl : 3 ≤ j := by omega
  let S := (Finset.Ico (j-3) j).filter fun i => r j ∣ a i
  have mem (i) (lo : j-3 ≤ i) (hi : i < j) (d : r j ∣ a i) : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lo,hi⟩,d⟩
  have nonempty : S.Nonempty := by
    rcases (hr j jl).2 with d|d|d
    · exact ⟨_,mem _ le_rfl (by omega) d⟩
    · exact ⟨_,mem _ (by omega) (by omega) d⟩
    · exact ⟨_,mem _ (by omega) (by omega) d⟩
  let i := S.max' nonempty
  have im : i ∈ S := Finset.max'_mem _ _
  obtain ⟨hi,di⟩ := Finset.mem_filter.mp im
  obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
  refine ⟨i,lo,lt,di,?_⟩
  have gap (k) (ik : i < k) (kj : k < j) (e : r k = r j) : False := by
    have d := (rule k (by omega)).2.1
    rw [e] at d
    exact ik.not_ge (Finset.le_max' S k (mem k (by omega) kj d))
  have large : B < a i := by
    by_contra! le
    have : i ≤ M := hM (show i ∈ a ⁻¹' Set.Iic B from le)
    omega
  by_contra! small
  have upper := hB i j q lt large big di gap small
  have cop := (Nat.coprime_primes (rule j jl).1 hq).mpr ne
  exact upper.not_ge (Nat.le_of_dvd (by
    have pos := (h (j-3)).1.1
    rwa [Nat.sub_add_cancel jl] at pos) (cop.mul_dvd_of_dvd_of_dvd (rule j jl).2.1 dq))

/-- If the short prefix of multiples of q is complete, no other trigger can
take a q-multiple after three sufficiently small terms. Q is any fresh prime
between q and 2q, for example the next prime in the debut order. -/
theorem no_preemption {a : ℕ → ℕ} (initial : ∀ i < 3, a i ≤ 3)
    (fresh : Function.Injective a) (h : Greedy a)
    (hp : p.Prime) (missing : ∃ m : ℕ, 0 < m ∧ p ∣ m ∧ ∀ i, a i ≠ m) :
    ∃ r : ℕ → ℕ, Follows a r ∧ (∀ i, 3 ≤ i → LeastAt a i (r i)) ∧
      ∀ K : ℕ, 0 < K → ∃ N : ℕ, ∀ j q Q : ℕ, N ≤ j → q.Prime → q ∣ a j →
        0 < Q → Q < 2*q → (∀ k < j, ¬ Q ∣ a k) →
        (∀ u, 1 ≤ u → u ≤ K → ∃ k < j, a k = u*q) →
        (∀ i, j-3 ≤ i → i < j → 2*a i ≤ (2*K+1)*q) → r j = q := by
  obtain ⟨r,follow,rule,obs⟩ := obstruction initial fresh h hp missing
  refine ⟨r,follow,rule,fun K hk => ?_⟩
  obtain ⟨N,hN⟩ := obs K hk
  refine ⟨N+3, ?_⟩
  intro j q Q late hq dq qp bound unused done small
  by_contra ne
  have jl : 3 ≤ j := by omega
  have ht := rule j jl
  have tp := ht.1.pos
  have short : r j ≤ K := by
    by_contra! big
    obtain ⟨i,lo,lt,_,large⟩ := hN j q (by omega) hq dq ne big
    exact large.not_ge (small i lo lt)
  have le := ht.2.2 (r j*Q) (Nat.mul_pos tp qp) (dvd_mul_right _ _)
    (fun k kj e => unused k kj (e.symm ▸ dvd_mul_left _ _))
  have pos := (h (j-3)).1.1
  rw [Nat.sub_add_cancel jl] at pos
  have cop := (Nat.coprime_primes ht.1 hq).mpr ne
  obtain ⟨v,hv⟩ := cop.mul_dvd_of_dvd_of_dvd ht.2.1 dq
  have upper : a j < r j*q*2 := le.trans_lt (by
    rw [mul_assoc, mul_comm q 2]
    exact Nat.mul_lt_mul_of_pos_left bound tp)
  rw [hv] at upper pos
  have v1 : v = 1 := by
    have vl := Nat.lt_of_mul_lt_mul_left upper
    have vp := Nat.pos_of_mul_pos_left pos
    omega
  obtain ⟨k,kj,ek⟩ := done (r j) tp short
  exact kj.ne (fresh (ek.trans (by rw [hv,v1,mul_one])))

end PrimeBarrier
#print axioms PrimeBarrier.no_preemption
