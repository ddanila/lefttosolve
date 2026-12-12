import OMAReductions.R_oeis_a338929_R1

/-!
Prime indices in the A338929 omission test. Based on @GearoidDC's
prime quadruples in desk note #970039. This establishes necessity
as well as sufficiency at a prime index, without assuming infinitude.
-/
namespace A338929Indices
open OMA.S_oeis_a338929 OMA.R_oeis_a338929_R1

def Triple (n : ℕ) : Prop :=
  Nat.Prime (12*n+1) ∧ Nat.Prime (6*n+1) ∧
  (Nat.Prime (4*n+1) ∨ Nat.Prime (8*n+1))

theorem necessary_triple {n : ℕ} (hn : 0 < n) (hp : Nat.Prime (12*n+1))
    (h : ¬ IsTerm (12*n+1)) : Triple n := by
  refine ⟨hp,?_,?_⟩
  · have := necessary hp (by omega) h
    rwa [show (12*n+1+1)/2 = 6*n+1 by omega] at this
  obtain ⟨q,pq,lt,dq⟩ := (omit_iff hp (by omega)).mp h 3 Nat.prime_three (by omega)
  rw [show (12*n+1-1)/3 = 4*n by omega] at dq
  obtain ⟨t,ht⟩ := dq
  have t3 : t < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*n) h
    omega
  interval_cases t
  · rw [mul_zero] at ht
    have := pq.one_lt
    omega
  · left
    rw [mul_one] at ht
    rwa [show 4*n+1 = q by omega]
  · right
    rwa [show 8*n+1 = q by omega]

theorem shape {p : ℕ} (hp : p.Prime) (big : 5 < p) (h : ¬ IsTerm p) :
    ∃ n : ℕ, 0 < n ∧ p = 12*n+1 ∧ Triple n := by
  have pq := necessary hp (by omega) h
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := pq.odd_of_ne_two (by omega)
  have pn : ¬ 3 ∣ p := fun d => by
    have := hp.eq_one_or_self_of_dvd _ d
    omega
  have qn : ¬ 3 ∣ (p+1)/2 := fun d => by
    have := pq.eq_one_or_self_of_dvd _ d
    omega
  have e : p = 12*(p/12)+1 := by
    have hb3 : b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 := by omega
    rcases hb3 with h3|h3|h3
    · omega
    · exact (qn ⟨2*(b/3)+1,by omega⟩).elim
    · exact (pn ⟨4*(b/3)+3,by omega⟩).elim
  refine ⟨p/12,by omega,e,necessary_triple (by omega) ?_ ?_⟩
  · rwa [← e]
  · rwa [← e]

theorem prime_index {n : ℕ} (pn : n.Prime) :
    Nat.Prime (12*n+1) ∧ ¬ IsTerm (12*n+1) ↔ Triple n := by
  have n2 := pn.two_le
  refine ⟨fun h => necessary_triple pn.pos h.1 h.2,?_⟩
  rintro ⟨hp,hq,hs⟩
  refine ⟨hp,(omit_iff hp (by omega)).mpr ?_⟩
  intro r pr dv
  rw [Nat.add_sub_cancel] at dv ⊢
  rcases pr.dvd_mul.mp dv with d|d
  · have cases : r = 2 ∨ r = 3 := by
      rw [show 12 = 2*(2*3) by decide] at d
      have := pr.ne_one
      rw [pr.dvd_mul,pr.dvd_mul,Nat.dvd_prime Nat.prime_two,Nat.dvd_prime Nat.prime_three] at d
      grind
    rcases cases with rfl|rfl
    · exact ⟨_,hq,by omega,by rw [show 12*n/2 = 6*n by omega,Nat.add_sub_cancel]⟩
    rw [show 12*n/3 = 4*n by omega]
    rcases hs with s|s
    · exact ⟨_,s,by omega,by simp⟩
    exact ⟨_,s,by omega,⟨2,by omega⟩⟩
  · have e := ((Nat.dvd_prime pn).mp d).resolve_left pr.ne_one
    subst r
    rw [Nat.mul_div_cancel _ pn.pos]
    exact ⟨13,by decide,by omega,by decide⟩

theorem sufficient (h : Set.Infinite {n : ℕ | n.Prime ∧ Triple n}) : H2 := by
  have inj : Function.Injective (fun n : ℕ => 12*n+1) := by
    intro a b e
    dsimp at e
    omega
  apply Set.Infinite.mono _ (h.image inj.injOn)
  rintro _ ⟨n,⟨pn,t⟩,rfl⟩
  obtain ⟨hp,om⟩ := (prime_index pn).mpr t
  have := pn.pos
  exact ⟨hp,(omit_iff hp (by omega)).mp om⟩

/-- The extra divisor tests really matter for composite indices. -/
theorem composite_example : Triple 110 ∧ IsTerm 1321 := by
  refine ⟨by unfold Triple; norm_num,?_⟩
  by_contra h
  obtain ⟨q,hq,lt,dv⟩ := (omit_iff (p:=1321) (by norm_num) (by norm_num)).mp h
    5 (by decide) (by decide)
  change 264 ∣ q-1 at dv
  have := hq.one_lt
  have e : q = 265 ∨ q = 529 ∨ q = 793 ∨ q = 1057 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> exact absurd hq (by norm_num)

/-- Both prime quadruples are admissible. Two coprime evaluations
    suffice to rule out every fixed prime divisor. -/
theorem admissible {a : ℕ} (ha : a = 4 ∨ a = 8) {p : ℕ} (hp : Nat.Prime p) :
    ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n * (12*n+1) * (6*n+1) * (a*n+1) := by
  let f := fun n : ℕ => n * (12*n+1) * (6*n+1) * (a*n+1)
  have ex : ∃ t : ℕ, 0 < t ∧ Nat.Coprime (f 1) (f t) := by
    unfold f
    rcases ha with rfl|rfl
    · exact ⟨23,by decide,by decide⟩
    · exact ⟨5,by decide,by decide⟩
  obtain ⟨t,ht,co⟩ := ex
  by_cases d : p ∣ f 1
  · exact ⟨t,ht,fun h => hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd d h)⟩
  exact ⟨1,by decide,d⟩
end A338929Indices
