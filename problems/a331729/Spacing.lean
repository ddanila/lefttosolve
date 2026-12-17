import OMAReductions.R_oeis_a331729_R1_H2_R1
import OMAStatements.A331729Base

/-! Spacing between possible failures of A331729.
The auxiliary lemmas through wide_top are adapted from @rongou,
https://github.com/lefttosolve2/open-math-agents/pull/205115 at d9813d537f.
The third-sum bound uses @nixhound's merged reduction. -/
namespace UlamSpacing
open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1

private lemma descending_terms (k : ℕ) : (terms k).Pairwise (· > ·) := by
  obtain ⟨_,_,_,h,ord,_,_⟩ := terms_shape k
  rwa [h]

private lemma below_next (k : ℕ) {v : ℕ} (hv : v ∈ terms k) : v < next (terms k) := by
  obtain ⟨h,s,r,hl,ord,pos,_⟩ := terms_shape k
  rw [hl] at hv ⊢
  have big := (next_spec h s r ord pos).1
  rcases List.mem_cons.mp hv with rfl | hv
  · exact big
  · exact lt_trans (List.rel_of_pairwise_cons ord hv) big

/-- Each Ulam term retains its unique representation by distinct smaller terms
even when more terms have been appended to the sequence. -/
lemma unique_old (k m a b c e : ℕ) (hm : m ∈ terms k) (ha : a ∈ terms k) (hb : b ∈ terms k)
    (hc : c ∈ terms k) (he : e ∈ terms k) (ap : 0 < a) (cp : 0 < c)
    (ab : a < b) (ce : c < e) (f : a + b = m) (g : c + e = m) : a = c := by
  induction k with
  | zero => simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at *; omega
  | succ k ih =>
    change m ∈ next (terms k) :: terms k at hm
    rcases List.mem_cons.mp hm with eq | old
    · obtain ⟨h,s,r,hl,ord,pos,_⟩ := terms_shape k
      have v := (Nat.sInf_mem ⟨_,cand_mem h s r ord pos⟩).2
      change (((h::s::r).toFinset ×ˢ (h::s::r).toFinset).filter
        fun p => p.1 < p.2 ∧ p.1 + p.2 = next (h::s::r)).card = 1 at v
      rw [← hl,← eq] at v
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp v
      have member (x : ℕ) (hx : x ∈ terms (k + 1)) (lt : x < m) : x ∈ terms k := by
        rcases List.mem_cons.mp hx with hh | hh
        · omega
        · exact hh
      have rep (x y : ℕ) (hx : x ∈ terms k) (hy : y ∈ terms k) (xy : x < y) (sm : x + y = m) : (x,y) = w := by
        apply Finset.mem_singleton.mp
        rw [← hw]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hx,
          List.mem_toFinset.mpr hy⟩,xy,sm⟩
      exact congrArg Prod.fst ((rep a b (member a ha (by omega)) (member b hb (by omega)) ab f).trans
        (rep c e (member c hc (by omega)) (member e he (by omega)) ce g).symm)
    · have nextbig := below_next k old
      have member (x : ℕ) (hx : x ∈ terms (k + 1)) (lt : x < m) : x ∈ terms k := by
        rcases List.mem_cons.mp hx with hh | hh
        · omega
        · exact hh
      exact ih old (member a ha (by omega)) (member b hb (by omega))
        (member c hc (by omega)) (member e he (by omega))

private lemma top_three {h s t : ℕ} {r : List ℕ} (ord : (h::s::t::r).Pairwise (· > ·))
    (v : ℕ) (hv : v ∈ h::s::t::r) : v = h ∨ v = s ∨ v ≤ t := by
  simp only [List.mem_cons] at hv
  rcases hv with e | e | e | hr
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · omega
  · have := List.rel_of_pairwise_cons (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2 hr
    omega

/-- If the next term after q skips q + x, the old list must already have contained
a representation of q + x. Otherwise (x,q) becomes its unique representation. -/
lemma forced_pair (l : List ℕ) {q x N : ℕ} (hq : ∀ v ∈ l, v < q) (hx : x ∈ l)
    (pos : 0 < x) (sm : q + x < N) (bad : N ≤ next (q::l)) :
    ∃ u ∈ l, ∃ v ∈ l, u < v ∧ u + v = q + x := by
  by_contra! no
  have bound : next (q::l) ≤ q + x := by
    apply Nat.sInf_le
    refine ⟨by simp; omega, Finset.card_eq_one.mpr ⟨(x,q),?_⟩⟩
    ext ⟨u,v⟩
    simp only [Finset.mem_filter,Finset.mem_product,List.mem_toFinset,Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu,hv⟩,lt,eq⟩
      rcases List.mem_cons.mp hv with eqv | hv
      · omega
      rcases List.mem_cons.mp hu with equ | hu
      · have := hq v hv; omega
      · exact False.elim (no u hu v hv lt eq)
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨List.mem_cons_of_mem _ hx,List.mem_cons_self⟩,hq _ hx,by omega⟩
  omega

private lemma small_mem {k x : ℕ} (hk : 4 ≤ k) (hx : x ∈ ([1,2,3,4,6,8]:List ℕ)) :
    x ∈ terms k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j with
  | zero =>
    have eq : terms 4 = [8,6,4,3,2,1] := by
      change next (terms 3) :: terms 3 = _
      rw [terms3, next64321]
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    tauto
  | succ j ih => exact List.mem_cons_of_mem _ ih

/-- Three Ulam terms above 4 cannot lie in an interval of length four. -/
private lemma wide_top {k h s t : ℕ} {r : List ℕ} (hk : 4 ≤ k)
    (hl : terms (k + 1) = h::s::t::r) : t + 4 < h := by
  have tail := (List.cons.inj hl).2
  change terms k = s::t::r at tail
  have hp := descending_terms (k + 1)
  rw [hl] at hp
  have hs := List.rel_of_pairwise_cons hp List.mem_cons_self
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp hp).2 List.mem_cons_self
  have len := terms_length k
  rw [tail] at len
  simp at len
  have ht := u_ge (k + 1) (by omega)
  rw [(u_head k s t r tail (by omega)).2] at ht
  by_contra! narrow
  have small (j : ℕ) (lo : 0 < j) (hi : j ≤ 4) : j ∈ terms (k + 1) := by
    apply small_mem (by omega)
    simp
    omega
  have eq := unique_old (k + 1) h (h - s) s (h - t) t
    (by simp [hl]) (small _ (by omega) (by omega)) (by simp [hl])
    (small _ (by omega) (by omega)) (by simp [hl])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Once q reaches s+t, skipping the first three offsets forces three
consecutive terms starting at q-h+1. Their last term has two representations. -/
theorem rebound {k h s t q : ℕ} {l : List ℕ} (hk : 4 ≤ k)
    (hl : terms k = h::s::t::l) (hq : q = next (terms k))
    (above : s+t ≤ q) (gap : h+2 ≤ q) :
    next (q :: terms k) ≤ q+3 := by
  by_contra! bad
  have sm (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : i ∈ terms k := by
    apply small_mem hk
    simp
    omega
  have ord := descending_terms k
  rw [hl] at ord
  have hs := List.rel_of_pairwise_cons ord List.mem_cons_self
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 List.mem_cons_self
  have forced (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) : q-h+i ∈ terms k := by
    obtain ⟨u,hu,v,hv,uv,eq⟩ := forced_pair (terms k) (q := q)
      (fun _ hx => hq ▸ below_next k hx) (sm i hi hi') hi (by omega : q+i < q+4) bad
    have vh : v = h := by
      rw [hl] at hu hv
      rcases top_three ord v hv with e | e | e <;>
        rcases top_three ord u hu with f | f | f <;> omega
    rwa [show q-h+i = u by omega]
  have := unique_old k (q-h+3) 1 (q-h+2) 2 (q-h+1)
    (forced 3 (by decide) (by decide)) (sm 1 (by decide) (by decide))
    (forced 2 (by decide) (by decide)) (sm 2 (by decide) (by decide))
    (forced 1 (by decide) (by decide)) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  omega

theorem bounds (n : ℕ) (hn : 6 < n) :
    u (n-2) + 4 < u n ∧ u (n+1) ≤ u n + u (n-2) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3, by omega⟩
  obtain ⟨s,t,r,hts,hp,ht,len⟩ := terms_shape k
  let h := next (terms k)
  have hl : terms (k+1) = h::s::t::r := by simp [terms,h,hts]
  have ord := descending_terms (k+1)
  rw [hl] at ord
  change u (k+1) + 4 < u (k+3) ∧ u (k+1+3) ≤ u (k+3) + u (k+1)
  rw [(u_head k s t r hts len).2, u_succ_succ_succ, u_succ_succ_succ, hl]
  refine ⟨wide_top (by omega) hl, Nat.sInf_le ?_⟩
  exact OMA.R_oeis_a331729_R1_H2_R1.third_sum h s t r ord ht

theorem isolated (n : ℕ) (hn : 6 < n) (bad : 2*u n ≤ u (n+2)) :
    u (n+3) ≤ u (n+2)+3 ∧ u (n+3) < 2*u (n+1) ∧ u (n+4) < 2*u (n+2) := by
  have b := bounds n hn
  have c := bounds (n+1) (by omega)
  have e := bounds (n+3) (by omega)
  change u (n-1) + 4 < u (n+1) ∧ u (n+2) ≤ u (n+1) + u (n-1) at c
  change u (n+1) + 4 < u (n+3) ∧ u (n+4) ≤ u (n+3) + u (n+1) at e
  have short : u (n+3) ≤ u (n+2)+3 := by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    obtain ⟨s,t,r,hts,hp,ht,len⟩ := terms_shape k
    let h := next (terms k)
    have hl : terms (k+1) = h::s::t::r := by simp [terms,h,hts]
    obtain ⟨hs,ht'⟩ := u_head k s t r hts len
    have hh : u (k+3) = h := u_succ_succ_succ k
    have st := List.rel_of_pairwise_cons hp List.mem_cons_self
    change u k + 4 < u (k+2) ∧ u (k+3) ≤ u (k+2) + u k at b
    change 2*u (k+2) ≤ u (k+1+3) at bad
    rw [u_succ_succ_succ]
    change next (next (terms (k+1)) :: terms (k+1)) ≤ _
    rw [← u_succ_succ_succ (k+1)]
    exact rebound (by omega) hl (u_succ_succ_succ (k+1)) (by omega) (by omega)
  refine ⟨short, ?_, ?_⟩ <;> omega

/-- Three steps cost less than a factor of three even without the conjecture. -/
theorem three_steps_tail (n : ℕ) (hn : 6 < n) : u (n+3) < 3*u n := by
  by_cases bad : 2*u n ≤ u (n+2)
  · have a := (isolated n (by omega) bad).1
    have b := bounds n hn
    have c := bounds (n+1) (by omega)
    change u (n-1) + 4 < u (n+1) ∧ u (n+2) ≤ u (n+1) + u (n-1) at c
    have d := u_mono (a := n-1) (b := n) (by omega) (by omega)
    omega
  · have g := (bounds (n+2) (by omega)).2
    change u (n+3) ≤ u (n+2) + u n at g
    omega

def Two (a b : ℕ) := ∃ j : ℕ, 1 ≤ j ∧ a < u j ∧ u j < u (j+1) ∧ u (j+1) < b

/-- A failed open interval forces a pair in the next dyadic interval.
Unless the shared endpoint is itself a term, even 3m suffices. -/
theorem windows (m : ℕ) (hm : 4 < m) (miss : ¬ Two m (2*m)) :
    Two (2*m) (4*m) ∧ ((∃ j, 1 ≤ j ∧ u j = 2*m) ∨ Two (2*m) (3*m)) := by
  obtain ⟨N,hN,hi,lo⟩ := first_above m (by omega)
  have five : 5 ≤ N := by
    by_contra! h
    interval_cases N
    · rw [u_three] at hi; omega
    · rw [u_four] at hi; omega
  have large : 5 < N := by
    by_contra! h
    have eq : N = 5 := by omega
    exact miss ⟨N, by omega, hi, u_strict N (by omega), by
      rw [eq,show 5+1 = 6 by rfl,u_six]; omega⟩
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  rw [Nat.add_sub_cancel] at lo
  have late : 2*m ≤ u (n+2) := le_of_not_gt fun h =>
    miss ⟨n+1, by omega, hi, u_strict (n+1) (by omega), h⟩
  have hn : 20 < n := by
    by_contra! h
    have base : H1 := OMA.solution
    have := base n (by omega) h
    omega
  have bound := three_steps_tail n (by omega)
  rcases late.eq_or_lt with he | gt
  · have back := (isolated n (by omega) (by omega)).2.2
    exact ⟨⟨n+3, by omega, by rw [he]; exact u_strict (n+2) (by omega),
      u_strict (n+3) (by omega), by change u (n+4) < _; omega⟩,
      Or.inl ⟨n+2, by omega, he.symm⟩⟩
  · have pair : ∀ b, 3*m ≤ b → Two (2*m) b := fun b hb =>
      ⟨n+2, by omega, gt, u_strict (n+2) (by omega), by change u (n+3) < _; omega⟩
    exact ⟨pair _ (by omega), Or.inr (pair _ le_rfl)⟩

theorem three_steps (n : ℕ) (hn : 3 ≤ n) : u (n+3) < 3*u n := by
  by_cases h : 6 < n
  · exact three_steps_tail n h
  interval_cases n
  · change u 6 < 3*u 3
    rw [u_six, u_three]; decide
  · change u 7 < 3*u 4
    rw [u_7, u_four]; decide
  · change u 8 < 3*u 5
    rw [u_8, u_five]; decide
  · change u 9 < 3*u 6
    rw [u_9, u_six]; decide

/-- A three-term analogue with the optimal lower cutoff on m. -/
theorem three_in_interval (m : ℕ) (hm : 3 ≤ m) :
    ∃ j, 1 ≤ j ∧ m < u j ∧ u j < u (j+1) ∧ u (j+1) < u (j+2) ∧ u (j+2) < 3*m := by
  obtain ⟨N,hN,hi,lo⟩ := first_above m (by omega)
  have hn : 3 < N := by
    by_contra! h
    rw [show N = 3 by omega, u_three] at hi
    omega
  refine ⟨N, by omega, hi, u_strict N (by omega), u_strict (N+1) (by omega), ?_⟩
  have bound := three_steps (N-1) (by omega)
  rw [show N-1+3=N+2 by omega] at bound
  omega

#print axioms isolated
/-- A failure transfers the entire gap below h to an earlier location.
The two earlier gaps also bound the increment q-h from below. -/
theorem transferred {k h s t q : ℕ} {l : List ℕ} (hk : 4 ≤ k)
    (hl : terms (k+1) = h::s::t::l) (hq : q = next (terms (k+1)))
    (bad : 2*h ≤ next (q :: terms (k+1))) :
    let d := q-h
    max (h-s) (s-t) ≤ d ∧ d + (h-s) < t ∧
    s-d ∈ terms (k+1) ∧ t-d ∈ terms (k+1) ∧
    ∀ x ∈ terms (k+1), s-d < x → h-d ≤ x := by
  have ord := descending_terms (k+1)
  rw [hl] at ord
  have hs := List.rel_of_pairwise_cons ord List.mem_cons_self
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 List.mem_cons_self
  have qt : ∀ v ∈ terms (k+1), v < q := fun _ hv => hq ▸ below_next _ hv
  have hlt := qt h (by simp [hl])
  have tail := (List.cons.inj hl).2
  change terms k = s::t::l at tail
  have len := terms_length k
  rw [tail] at len
  simp at len
  have ht := u_ge (k+1) (by omega)
  rw [(u_head k s t l tail (by omega)).2] at ht
  have wide := wide_top hk hl
  have top : q ≤ h+t := by
    rw [hq,hl]
    exact Nat.sInf_le (OMA.R_oeis_a331729_R1_H2_R1.third_sum h s t l ord (by omega))
  have skip (x : ℕ) (hx : x ∈ terms (k+1)) (pos : 0 < x)
      (lo : h+s < q+x) : 2*h ≤ q+x := by
    by_contra! hsmall
    obtain ⟨a,ha,b,hb,ab,e⟩ := forced_pair _ qt hx pos hsmall bad
    rw [hl] at ha hb
    rcases top_three ord a ha with u|u|u <;>
      rcases top_three ord b hb with v|v|v <;> omega
  have lower := skip s (by simp [hl]) (by omega) (by omega)
  have upper : q < s+t := by
    by_contra! high
    have := rebound (by omega : 4 ≤ k+1) hl hq high (by omega)
    omega
  have obs := OMA.R_oeis_a331729_R1_H2_R1.obstruction h s t l ord (by omega) q
    (by rwa [← hl]) (by rwa [← hl])
  rw [← hl] at obs
  have a : s-(q-h) ∈ terms (k+1) := by
    rw [show s-(q-h) = h+s-q by omega]
    exact obs.1
  have b : t-(q-h) ∈ terms (k+1) := by
    rw [show t-(q-h) = h+t-q by omega]
    exact (obs.2.resolve_left (by omega)).2
  have c := a
  rw [hl] at c
  have bound : s-(q-h) ≤ t := by
    rcases top_three ord _ c with u|u|u <;> omega
  dsimp only
  refine ⟨by omega,by omega,a,b,?_⟩
  intro x hx gt
  have := skip x hx (by omega) (by omega)
  omega

#print axioms transferred

/-- For sufficiently late failures the jump to q must exceed four. -/
theorem jump {k h s t q : ℕ} {l : List ℕ} (hk : 12 ≤ k)
    (hl : terms (k+1) = h::s::t::l) (hq : q = next (terms (k+1)))
    (bad : 2*h ≤ next (q :: terms (k+1))) : h+4 < q := by
  by_contra! small
  have ord := descending_terms (k+1)
  rw [hl] at ord
  have st := List.rel_of_pairwise_cons (List.pairwise_cons.mp ord).2 List.mem_cons_self
  have tail := (List.cons.inj hl).2
  change terms k = s::t::l at tail
  have len := terms_length k
  rw [tail] at len
  simp at len
  have ht := u_ge (k+1) (by omega)
  rw [(u_head k s t l tail (by omega)).2] at ht
  have hlt : h < q := by rw [hq]; exact below_next _ (by simp [hl])
  obtain ⟨le,_,a,b,_⟩ := transferred (by omega : 4 ≤ k) hl hq bad
  have low (i : ℕ) (lo : 0 < i) (hi : i ≤ 4) : i ∈ terms (k+1) := by
    apply small_mem (by omega)
    simp
    omega
  have sm : s ∈ terms (k+1) := by simp [hl]
  have tm : t ∈ terms (k+1) := by simp [hl]
  have dm := low (q-h) (by omega) (by omega)
  have eq := unique_old _ s (q-h) _ (s-t) _ sm dm a (low _ (by omega) (by omega)) tm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have twice : 2*(q-h) ∈ terms (k+1) := by
    apply small_mem (by omega)
    simp
    omega
  have := unique_old _ s (q-h) _ (2*(q-h)) _ sm dm a twice b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms jump
#print axioms three_steps
#print axioms windows
#print axioms three_in_interval
end UlamSpacing
