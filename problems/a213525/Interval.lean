import Exceptional
import Listed
import Highest
import Orient
import Previous

/-!
# A213525 on a contiguous interval, with the largest delay

The signed proof classifies the obstructions in the short window.
We recover indices in this window directly. This also keeps track of
their sum, which one loses on passing to a mere existence theorem.
-/

namespace Nonagonal
open OMA.S_oeis_a213525

/-- Sums of indices of actual representations. -/
def sums (n : ℕ) : Set ℤ :=
  {s | ∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c ∧ s = (a:ℤ)+b+c}

/-- Possible sums before imposing the binary norm test. -/
def admissible (n : ℕ) : Set ℤ :=
  {s | 0 ≤ s ∧ 7 ∣ s-(n:ℤ) ∧ 7*s^2 ≤ 6*(n:ℤ)+15*s}

-- The next two lemmas are due to @ckpxgfnksd-max (PR 425166).
-- https://github.com/lefttosolve2/open-math-agents/blob/185e1d178d643b0dd2bbe3710fd8e23d28528847/reductions/oeis-a213525.R1.H2.R1.H4.R1.H3.R1.lean#L21-L46
lemma level (u q j : ℤ) (hu : 1800 ≤ u) (hq : 0 ≤ q)
    (top : q < 7*u+17) (hj : 0 ≤ j) (endj : 42*j ≤ u) :
    ∃ z : ℤ, 0 ≤ z ∧ 2*q+14*u*j-49*j^2-15*j = 2*z ∧ 4*z ≤ (u-7*j)^2 := by
  obtain ⟨z,eq⟩ : ∃ z : ℤ, 2*q+14*u*j-49*j^2-15*j = 2*z := by
    rcases Int.even_or_odd j with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨q+14*u*k-98*k^2-15*k, by ring⟩
    · exact ⟨q+14*u*k+7*u-98*k^2-113*k-32, by ring⟩
  refine ⟨z,?_,eq,?_⟩
  · have := mul_nonneg hj (show 0 ≤ 14*u-49*j-15 by omega)
    nlinarith
  · have h := mul_nonneg (show 0 ≤ u-42*j by omega) (show 0 ≤ u by omega)
    have h' := mul_nonneg (show 0 ≤ u-1800 by omega) (show 0 ≤ u by omega)
    have square := sq_nonneg (u-42*j)
    have extra := mul_nonneg (show 0 ≤ u-42*j by omega) hj
    nlinarith [sq_nonneg j]

private lemma kernel (z : ℤ) (hz : 0 ≤ z)
    (bad : ¬ ∃ d t : ℕ, 0 < t ∧ z = (d:ℤ)^2*t ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2) :
    ∃ d t p : ℕ, z = (d:ℤ)^2*t ∧ Squarefree t ∧ p.Prime ∧ p ∣ t ∧ p%3 = 2 := by
  obtain ⟨t,d,e,sq⟩ := Nat.sq_mul_squarefree z.toNat
  have eq : z = (d:ℤ)^2*t := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) e
    simpa only [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hz] using h.symm
  by_contra! h
  exact bad ⟨d,t,Nat.pos_of_ne_zero sq.ne_zero,eq,fun p hp ht => h d t p eq sq hp ht⟩

-- Keep the three original indices when unwinding @pankajarm's orientation trick.
lemma readOff (n : ℕ) (s v w : ℤ)
    (e : 6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2))
    (h : 3 ∣ s-v-2*w ∧ 0 ≤ s+2*v+w ∧ 0 ≤ s-v+w ∧ 0 ≤ s-v-2*w) :
    s ∈ sums n := by
  obtain ⟨⟨k,hk⟩,_,_,_⟩ := h
  obtain ⟨a,ha⟩ : ∃ a : ℕ, (a:ℤ) = k+w+v := ⟨(k+w+v).toNat,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℕ, (b:ℤ) = k+w := ⟨(k+w).toNat,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c : ℕ, (c:ℤ) = k := ⟨k.toNat,by omega⟩
  refine ⟨a,b,c,?_,by omega⟩
  have E := Exceptional.indices a b c _ rfl
  dsimp only at E
  rw [show (a:ℤ)+b+c=s by omega, show (a:ℤ)-b=v by omega, show (b:ℤ)-c=w by omega] at E
  omega

lemma realizes (n : ℕ) (s v w : ℤ) (hs : 0 ≤ s)
    (e : 6*(n:ℤ)+15*s = 7*s^2+14*(v^2+v*w+w^2))
    (b : 4*(v^2+v*w+w^2) ≤ s^2) : s ∈ sums n := by
  rcases OMA.solveOrient n s v w hs e b with h|h
  · exact readOff n s v w e h
  · exact readOff n s (-v) (-w) (by simpa using e) (by omega)

private theorem short (n : ℕ) (u q : ℤ) (hu : 1800 ≤ u) (hi : u ≤ 2600)
    (hq : 0 ≤ q) (top : q < 7*u+17)
    (eq : 6*(n:ℤ)+15*u = 7*u^2+14*q) (ne : n ≠ 6574937) :
    ∃ j : ℤ, 0 ≤ j ∧ 42*j ≤ u ∧ u-7*j ∈ sums n := by
  by_contra fail
  have div : 6 ∣ 7*u^2+14*q-15*u := ⟨n,by linarith⟩
  suffices cover : Exceptional.obstructed u q by
    obtain ⟨rfl,rfl⟩ := NormWindow.unique u q hu hi hq top div cover
    norm_num at eq
    omega
  intro j hj lim
  obtain ⟨z,hz,e,b⟩ := level u q j hu hq top hj lim
  have bad : ¬ ∃ d t : ℕ, 0 < t ∧ z = (d:ℤ)^2*t ∧
      ∀ p : ℕ, p.Prime → p ∣ t → p%3 ≠ 2 := by
    rintro ⟨d,t,ht,h,hp⟩
    obtain ⟨v,w,he⟩ := (Delay213.criterion (d^2*t)).mpr ⟨d,t,ht,rfl,hp⟩
    push_cast at he
    have H := h.trans he
    apply fail
    refine ⟨j,hj,lim,realizes n _ v w (by omega) ?_ ?_⟩
    · nlinarith only [eq,e,H]
    · rwa [← H]
  obtain ⟨d,t,p,h,rest⟩ := kernel z hz bad
  exact ⟨d,t,p,by rw [e,h]; ring,rest⟩

theorem greatest {n : ℕ} {u q : ℤ} (hu : 0 ≤ u) (hq : 0 ≤ q)
    (e : 6*(n:ℤ)+15*u = 7*u^2+14*q) (last : 6*(n:ℤ)+15*(u+7) < 7*(u+7)^2) :
    IsGreatest (admissible n) u := by
  refine ⟨⟨hu,by omega,by omega⟩,?_⟩
  rintro s ⟨_,hs,b⟩
  by_contra! h
  have ge : u+7 ≤ s := by omega
  nlinarith [mul_nonneg (show 0 ≤ s-(u+7) by omega) (show 0 ≤ 7*(s+u+7)-15 by omega)]

theorem recent (n : ℕ) (hn : 4194304 ≤ n) (high : n < 7886232) (ne : n ≠ 6574937) :
    ∃ u : ℤ, IsGreatest (admissible n) u ∧
      ∃ j : ℤ, 0 ≤ j ∧ j ≤ 61 ∧ 42*j ≤ u ∧ u-7*j ∈ sums n := by
  obtain ⟨u,q,hu,hq,eq,last,_⟩ := OMA.solveHighest n (by omega)
  have lower : (4194304:ℤ) ≤ n := by omega
  have upper : (n:ℤ) < 7886232 := by omega
  have top : q < 7*u+17 := by nlinarith
  have lo : 1800 ≤ u := by
    by_contra! h
    nlinarith [mul_nonneg hu (show 0 ≤ 1800-u by omega)]
  have hi : u ≤ 2600 := by
    by_contra! h
    nlinarith [sq_nonneg (u-2601)]
  obtain ⟨j,hj,lim,m⟩ := short n u q lo hi hq top eq ne
  exact ⟨u,greatest hu hq eq last,j,hj,by omega,lim,m⟩

theorem extreme :
    IsGreatest (admissible 6574937) 2371 ∧ IsGreatest (sums 6574937) 1895 := by
  refine ⟨greatest (q := 9550) (by decide) (by decide) (by decide) (by decide),
    ⟨451,159,1285,by decide,by decide⟩,?_⟩
  rintro s ⟨a,b,c,h,rfl⟩
  have : a+b+c ≤ 1895 := Exceptional.maximal.2 ⟨a,b,c,h,rfl⟩
  omega

/-- Exactly one n needs more than 61 level changes. For that n precisely 68 are needed. -/
theorem deepest (n : ℕ) (lo : 4194304 ≤ n) (hi : n < 7886232) (u : ℤ)
    (h : IsGreatest (admissible n) u) :
    (n = 6574937 ∧ IsGreatest (sums n) (u-7*68)) ∨
    (n ≠ 6574937 ∧ ∃ j : ℤ, 0 ≤ j ∧ j ≤ 61 ∧ u-7*j ∈ sums n) := by
  by_cases e : n = 6574937
  · subst n
    rw [h.unique extreme.1]
    exact .inl ⟨rfl,extreme.2⟩
  · obtain ⟨v,top,j,a,b,_,m⟩ := recent n lo hi e
    rw [h.unique top]
    exact .inr ⟨e,j,a,b,m⟩

theorem represented (n : ℕ) (lo : 1274522 < n) (hi : n < 7886232) :
    ∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c := by
  by_cases h : n < 4194304
  · exact OMA.solvePrevious n lo h
  by_cases e : n = 6574937
  · subst n
    exact ⟨451,159,1285,by decide⟩
  obtain ⟨_,_,_,_,_,_,a,b,c,he,_⟩ := recent n (by omega) hi e
  exact ⟨a,b,c,he⟩

open OMA.A213525H1
open scoped Pointwise

/-- Identify the set, including all 5282 individual entries from PR 177799. -/
theorem list_eq : S ∩ Set.Iio 7886232 = (exc.toFinset : Set ℕ) := by
  ext n
  change (0 < n ∧ ¬ ∃ a b c, n = nonagonal a + nonagonal b + nonagonal c) ∧ n < 7886232
    ↔ n ∈ exc.toFinset
  by_cases small : n ≤ 1274522
  · have iffSum : UM.testBit n = true ↔ ∃ a b c, n = nonagonal a + nonagonal b + nonagonal c := by
      rw [UM_iff]
      constructor
      · rintro ⟨c,_,b,_,a,_,h⟩
        exact ⟨a,b,c,h.symm⟩
      · rintro ⟨a,b,c,h⟩
        exact ⟨c,idx_lt (by omega),b,idx_lt (by omega),a,idx_lt (by omega),h.symm⟩
    rw [← OMA.A213525H1.set_eq, Finset.mem_sdiff, Finset.mem_Icc, rep_iff small, iffSum]
    exact ⟨fun h => ⟨⟨h.1.1,small⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,by omega⟩⟩
  · rw [List.mem_toFinset]
    exact ⟨fun h => (h.1.2 (represented n (by omega) h.2)).elim,
      fun h => (small (exc_bounds n h).2).elim⟩

theorem count : (S ∩ Set.Iio 7886232).ncard = 5282 := by
  rw [list_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup exc_nodup, exc_length]

theorem largest : IsGreatest (S ∩ Set.Iio 7886232) 1274522 := by
  rw [list_eq]
  refine ⟨?_,?_⟩
  · exact List.mem_toFinset.mpr (.head _)
  · exact fun n hn => (exc_bounds n (List.mem_toFinset.mp hn)).2

/-- The outstanding part of the conjecture, with no assumption that S is finite. -/
theorem remains : S.ncard = 5282 ↔
    ∀ n : ℕ, 7886232 ≤ n → ∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c := by
  constructor
  · intro known n hn
    have fin := Set.finite_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
    have eq : S ∩ Set.Iio 7886232 = S :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_left (by rw [known,count]) fin
    by_contra fail
    have here : n ∈ S := ⟨by omega,fail⟩
    rw [← eq] at here
    exact (not_lt.mpr hn) here.2
  · intro tail
    have eq : S ∩ Set.Iio 7886232 = S := by
      refine Set.inter_eq_self_of_subset_left ?_
      intro n h
      exact lt_of_not_ge (fun ge => h.2 (tail n ge))
    exact eq ▸ count

end Nonagonal
#print axioms Nonagonal.deepest
#print axioms Nonagonal.represented
#print axioms Nonagonal.list_eq
#print axioms Nonagonal.count
#print axioms Nonagonal.largest
#print axioms Nonagonal.remains
