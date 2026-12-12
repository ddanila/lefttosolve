import OMAStatements.S_oeis_a247253
import Mathlib

/-! Quantitative first appearances and delayed prime terms in the Yellowstone permutation. -/

namespace Yellowstone
open OMA.S_oeis_a247253
open scoped Nat

def Fresh (p : ℕ) (L : List ℕ) : Prop := ∀ n ∈ L, ¬ p ∣ n

def Choice (L : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ L ∧ m.Coprime (L.getD 0 0) ∧ 1 < m.gcd (L.getD 1 0)

structure Good (L : List ℕ) : Prop where
  distinct : L.Nodup
  large : 1 < L.getD 1 0
  first : 1 < L.getD 0 0
  cop : (L.getD 1 0).Coprime (L.getD 0 0)
  pos : ∀ n ∈ L, 0 < n
  head : L.getD 0 0 ∈ L
  second : L.getD 1 0 ∈ L

variable {L : List ℕ} {p r : ℕ}

theorem offer (g : Good L) (hp : p.Prime) (fresh : Fresh p L)
    (hr : r.Prime) (div : r ∣ L.getD 1 0) : Choice L (p*r) := by
  refine ⟨mul_pos hp.pos hr.pos,fun h => fresh _ h (dvd_mul_right _ _),?_,?_⟩
  · exact Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.mpr (fresh _ g.head))
      (g.cop.coprime_dvd_left div)
  · exact hr.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ (mul_pos hp.pos hr.pos)) (Nat.dvd_gcd (dvd_mul_left _ _) div))

theorem greedy (g : Good L) : IsLeast {x | Choice L x} (OMA.S_oeis_a247253.next L) := by
  obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (L.sum+1)
  have f : Fresh q L := by
    intro n hn d
    have := Nat.le_of_dvd (g.pos n hn) d
    have := List.le_sum_of_mem hn
    omega
  have ne : {x | Choice L x}.Nonempty :=
    ⟨_,offer g pq f (Nat.minFac_prime g.large.ne') (Nat.minFac_dvd _)⟩
  exact ⟨Nat.sInf_mem ne, fun _ h => Nat.sInf_le (s := {x | Choice L x}) h⟩

noncomputable abbrev pick := OMA.S_oeis_a247253.next

theorem good (i : ℕ) : Good (terms i) := by
  induction i with
  | zero =>
    simp [terms]
    constructor <;> decide
  | succ i ih =>
    obtain ⟨pos,unused,cop,large⟩ := (greedy ih).1
    rw [terms]
    refine ⟨List.nodup_cons.mpr ⟨unused,ih.distinct⟩,ih.first,?_,cop.symm,?_,
      List.mem_cons_self,List.mem_cons_of_mem _ ih.head⟩
    · exact large.trans_le (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))
    · intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · exact pos
      exact ih.pos _ h

theorem length (i : ℕ) : (terms i).length = i+3 := by
  induction i <;> simp [terms, *]

theorem factor (g : Good L) : ∃ r : ℕ, r.Prime ∧ r ∣ pick L ∧ r ∣ L.getD 1 0 := by
  have large := (greedy g).1.2.2.2
  exact ⟨_,Nat.minFac_prime large.ne',(Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
    (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩

theorem new_factor (g : Good L) (hp : p.Prime) (fresh : Fresh p L) (dv : p ∣ pick L) :
    ∃ r : ℕ, r.Prime ∧ r ∣ L.getD 1 0 ∧ pick L = p*r := by
  obtain ⟨r,hr,dr,d⟩ := factor g
  have cop := hp.coprime_iff_not_dvd.mpr (fresh _ g.second)
  have both := (cop.coprime_dvd_right d).mul_dvd_of_dvd_of_dvd dv dr
  exact ⟨r,hr,d,le_antisymm ((greedy g).2 (offer g hp fresh hr d))
    (Nat.le_of_dvd (greedy g).1.1 both)⟩

theorem fresh_tail {x : ℕ} (h : Fresh p (x :: L)) : Fresh p L :=
  fun _ hn => h _ (List.mem_cons_of_mem _ hn)

theorem bound (hp : p.Prime) (big : 3 < p) (i : ℕ) (f : Fresh p (terms i)) :
    ∀ x ∈ terms i, x < p*p ∧ ∀ q : ℕ, q.Prime → q ∣ x → q < p := by
  induction i with
  | zero =>
    intro x h
    simp [terms] at h
    have le : x ≤ 3 := by omega
    have pos : 0 < x := by omega
    exact ⟨by nlinarith, fun q _ d => (Nat.le_of_dvd pos d).trans_lt (by omega)⟩
  | succ i ih =>
    rw [terms] at f ⊢
    have old := fresh_tail f
    specialize ih old
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      have g := good i
      obtain ⟨r,hr,dr,d⟩ := factor g
      have small := (ih _ g.second).2 r hr d
      have le : pick (terms i) ≤ p*r := (greedy g).2 (offer g hp old hr d)
      refine ⟨le.trans_lt (Nat.mul_lt_mul_of_pos_left small hp.pos),?_⟩
      intro q hq dq
      by_contra! h
      have cop := hq.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd hr.pos d
        omega)
      have lo := Nat.le_of_dvd (greedy g).1.1 (cop.mul_dvd_of_dvd_of_dvd dq dr)
      have eq := Nat.le_of_mul_le_mul_right (lo.trans le) hr.pos
      have same : p = q := by omega
      exact f _ List.mem_cons_self (same.symm ▸ dq)
    exact ih x hx

theorem entrance (hp : p.Prime) (big : 3 < p) : ¬ Fresh p (terms (p*p-3)) := by
  intro f
  have sub : (terms (p*p-3)).toFinset ⊆ Finset.Ioo 0 (p*p) := by
    intro x hx
    have h := List.mem_toFinset.mp hx
    exact Finset.mem_Ioo.mpr ⟨(good _).pos x h,(bound hp big _ f x h).1⟩
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (good _).distinct,length,Nat.card_Ioo] at this
  have : 3 < p*p := by nlinarith
  omega

theorem mem_mono {i j x : ℕ} (le : i ≤ j) (h : x ∈ terms i) : x ∈ terms j := by
  induction le with
  | refl => exact h
  | step _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

theorem fresh_mono {i j : ℕ} (le : i ≤ j) (f : Fresh p (terms j)) : Fresh p (terms i) :=
  fun _ h => f _ (mem_mono le h)

/-- A large greedy choice sharing r with its driver certifies that a
smaller positive multiple of r was already taken unless the preceding
term barred it. -/
theorem smaller_used {s : ℕ} (g : Good L) (hr : r.Prime) (d : r ∣ L.getD 1 0)
    (hs : 0 < s) (div : r ∣ s) (lt : s < pick L) (cop : s.Coprime (L.getD 0 0)) :
    s ∈ L := by
  by_contra miss
  exact lt.not_ge ((greedy g).2 ⟨hs,miss,cop,hr.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ hs) (Nat.dvd_gcd div d))⟩)

def Cover (i p r : ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → s < p → r ∣ s → s ∉ terms 12 →
    ∃ j ≤ i, r ∣ (terms j).getD 1 0 ∧ p < pick (terms j) ∧ s.Coprime ((terms j).getD 0 0)

theorem covered (i : ℕ) (hr : r.Prime) (late : 12 ≤ i) (cov : Cover i p r) :
    ∀ s : ℕ, 0 < s → s < p → r ∣ s → s ∈ terms i := by
  intro s hs lt d
  by_cases known : s ∈ terms 12
  · exact mem_mono late known
  obtain ⟨j,le,dr,large,cop⟩ := cov s hs lt d known
  exact mem_mono le (smaller_used (good j) hr dr hs d (lt.trans large) cop)

theorem occurrence (hp : p.Prime) (big : 3 < p) :
    ∃ i : ℕ, i+4 ≤ p*p ∧ Fresh p (terms i) ∧ p ∣ pick (terms i) := by
  classical
  have ex : ∃ k, ¬ Fresh p (terms k) := ⟨_,entrance hp big⟩
  have lt := Nat.find_min' ex (entrance hp big)
  have f := Nat.find_spec ex
  have init : Fresh p (terms 0) := by
    intro n h d
    simp [terms] at h
    have := Nat.le_of_dvd (show 0 < n by omega) d
    omega
  cases eq : Nat.find ex with
  | zero => rw [eq] at f; contradiction
  | succ i =>
    have old := of_not_not (Nat.find_min ex (show i < Nat.find ex by omega))
    refine ⟨i,by omega,old,?_⟩
    rw [eq,terms] at f
    by_contra no
    apply f
    intro x h
    rcases List.mem_cons.mp h with rfl|hx
    · exact no
    exact old _ hx

theorem entry_order {q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (fp : Fresh p (terms i)) (fq : Fresh q (terms j)) (dq : q ∣ pick (terms j)) : i < j := by
  by_contra! h
  obtain ⟨r,hr,d,eq⟩ := new_factor (good j) hq fq dq
  have le : pick (terms j) ≤ p*r :=
    (greedy (good j)).2 (offer (good j) hp (fresh_mono h fp) hr d)
  rw [eq] at le
  exact lt.not_ge (Nat.le_of_mul_le_mul_right le hr.pos)

theorem immediate {i : ℕ} (hp : p.Prime) (f : Fresh p (terms i))
    (hr : r.Prime) (eq : pick (terms i) = p*r)
    (all : ∀ s, 0 < s → s < p → r ∣ s → s ∈ terms i) :
    pick (terms (i+2)) = p := by
  have before := (greedy (good (i+1))).1
  have dv : p ∣ (terms (i+1)).getD 0 0 := by
    change p ∣ pick (terms i)
    rw [eq]
    exact dvd_mul_right _ _
  have cop : p.Coprime (pick (terms (i+1))) :=
    (before.2.2.1.symm.coprime_dvd_left dv)
  have np : p ∉ terms (i+2) := by
    rw [terms,terms]
    intro h
    rcases List.mem_cons.mp h with h|h
    · exact hp.coprime_iff_not_dvd.mp cop (dvd_of_eq h)
    rcases List.mem_cons.mp h with h|h
    · change p = pick (terms i) at h
      rw [eq] at h
      exact (show p < p*r by nlinarith [hp.pos,hr.one_lt]).ne h
    exact f _ h dvd_rfl
  have ok : Choice (terms (i+2)) p :=
    ⟨hp.pos,np,cop,hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hp.pos)
      (Nat.dvd_gcd dvd_rfl dv))⟩
  apply le_antisymm ((greedy (good _)).2 ok)
  by_contra! lt
  obtain ⟨q,hq,dq,d⟩ := factor (good (i+2))
  change q ∣ pick (terms i) at d
  rw [eq] at d
  obtain h|h := hq.dvd_mul.mp d
  · have same := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    exact lt.not_ge (same ▸ Nat.le_of_dvd (greedy (good (i+2))).1.1 dq)
  have same := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
  exact (greedy (good (i+2))).1.2.1 (mem_mono (by omega : i ≤ i+2)
    (all _ (greedy (good _)).1.1 lt (same ▸ dq)))

theorem stable {k i j : ℕ} (le : i ≤ j) (h : k < i+3) :
    (terms j).reverse.getD k 0 = (terms i).reverse.getD k 0 := by
  induction le with
  | refl => rfl
  | @step m hle ih =>
    change i ≤ m at hle
    rw [terms,List.reverse_cons,List.getD_append _ _ _ _ (by rw [List.length_reverse,length]; omega)]
    exact ih

theorem read_term {n i : ℕ} (pos : 1 ≤ n) (le : n ≤ i+3) :
    yellowstone n = (terms i).reverse.getD (n-1) 0 := by
  unfold yellowstone
  rcases le_total n i with h|h
  · exact (stable h (by omega)).symm
  exact stable h (by omega)

theorem index_of_pick {i : ℕ} (eq : pick (terms i) = p) : idx p = i+4 := by
  have hit : yellowstone (i+4) = p := by
    rw [read_term (i := i+1) (by omega) (by omega),terms,List.reverse_cons,
      show i+4-1 = (terms i).reverse.length by rw [List.length_reverse,length]; omega]
    simp [List.getD,show OMA.S_oeis_a247253.next (terms i) = p from eq]
  have mem : i+4 ∈ {n : ℕ | 1 ≤ n ∧ yellowstone n = p} := ⟨by omega,hit⟩
  apply le_antisymm (Nat.sInf_le mem)
  have hs : 1 ≤ idx p ∧ yellowstone (idx p) = p := Nat.sInf_mem ⟨_,mem⟩
  change i+4 ≤ idx p
  by_contra! h
  rw [read_term (i := i) hs.1 (by omega)] at hs
  have l : idx p - 1 < (terms i).reverse.length := by rw [List.length_reverse,length]; omega
  rw [List.getD_eq_getElem _ _ l] at hs
  exact (greedy (good i)).1.2.1 (by
    rw [show OMA.S_oeis_a247253.next (terms i) = p from eq,← hs.2,← List.mem_reverse]
    exact List.getElem_mem l)

instance (L : List ℕ) (n : ℕ) : Decidable (Choice L n) := by
  unfold Choice
  infer_instance

theorem step {i : ℕ} (h : terms i = L) (n : ℕ) (ok : Choice L n)
    (small : ∀ t : Fin n, ¬Choice L t.val) : terms (i+1) = n::L := by
  have g := good i
  rw [terms,h]
  rw [h] at g
  have eq : pick L = n := le_antisymm ((greedy g).2 ok)
    (le_of_not_gt fun lt => small ⟨_,lt⟩ (greedy g).1)
  exact congrArg (· :: L) eq

theorem first15 : terms 12 = [7,16,35,12,25,6,5,14,15,8,9,4,3,2,1] := by
  have t0 : terms 0 = [3,2,1] := rfl
  have t1 := step t0 4 (by decide) (by decide)
  have t2 := step t1 9 (by decide) (by decide)
  have t3 := step t2 8 (by decide) (by decide)
  have t4 := step t3 15 (by decide) (by decide)
  have t5 := step t4 14 (by decide) (by decide)
  have t6 := step t5 5 (by decide) (by decide)
  have t7 := step t6 6 (by decide) (by decide)
  have t8 := step t7 25 (by decide) (by decide)
  have t9 := step t8 12 (by decide) (by decide)
  have t10 := step t9 35 (by decide) (by decide)
  have t11 := step t10 16 (by decide) (by decide)
  have t12 := step t11 7 (by decide) (by decide)
  exact t12

theorem late {i : ℕ} (hp : p.Prime) (big : 7 < p) (dv : p ∣ pick (terms i)) : 12 ≤ i := by
  by_contra! h
  have mem := mem_mono (by omega : i+1 ≤ 12)
    (show pick (terms i) ∈ terms (i+1) from List.mem_cons_self)
  have smooth : ∀ x ∈ terms 12, x ∣ (2*3*5*7)^4 := by rw [first15]; decide
  have d := hp.dvd_of_dvd_pow (dv.trans (smooth _ mem))
  simp only [hp.dvd_mul] at d
  rcases d with ((d|d)|d)|d <;> have := Nat.le_of_dvd (by decide) d <;> omega

def UniformCover : Prop :=
  ∀ p i r : ℕ, p.Prime → 7 < p → 12 ≤ i → i+4 ≤ p*p → Fresh p (terms i) →
    r.Prime → r < p → r ∣ (terms i).getD 1 0 → pick (terms i) = p*r → Cover i p r

theorem large_index (u : UniformCover) (hp : p.Prime) (big : 7 < p) :
    ∃ i, 12 ≤ i ∧ Fresh p (terms i) ∧ p ∣ pick (terms i) ∧ idx p = i+6 := by
  obtain ⟨i,le,f,dv⟩ := occurrence hp (by omega)
  obtain ⟨r,hr,d,eq⟩ := new_factor (good i) hp f dv
  have lo := late hp big dv
  have lt := (bound hp (by omega) i f _ (good i).second).2 r hr d
  have cov := u p i r hp big lo le f hr lt d eq
  exact ⟨i,lo,f,dv,index_of_pick (immediate hp f hr eq (covered i hr lo cov))⟩

theorem small_index {n : ℕ} (hn : 1 ≤ n) (le : n ≤ 15)
    (hit : (terms 12).reverse.getD (n-1) 0 = p)
    (early : ∀ m : Fin n, 1 ≤ m.val → (terms 12).reverse.getD (m.val-1) 0 ≠ p) :
    idx p = n := by
  have mem : n ∈ {k : ℕ | 1 ≤ k ∧ yellowstone k = p} :=
    ⟨hn,(read_term (i := 12) hn le).trans hit⟩
  have hs : 1 ≤ idx p ∧ yellowstone (idx p) = p := Nat.sInf_mem ⟨_,mem⟩
  refine le_antisymm (Nat.sInf_le mem) ?_
  change n ≤ idx p
  by_contra! h
  exact early ⟨_,h⟩ hs.1 ((read_term (i := 12) hs.1 (by omega)).symm.trans hs.2)

theorem small (hp : p.Prime) (le : p ≤ 7) :
    (p = 2 ∧ idx p = 2) ∨ (p = 3 ∧ idx p = 3) ∨
    (p = 5 ∧ idx p = 9) ∨ (p = 7 ∧ idx p = 15) := by
  have cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by interval_cases p <;> norm_num at *
  rcases cases with rfl|rfl|rfl|rfl <;> simp <;>
    apply small_index <;> first | decide | (rw [first15]; decide)

theorem ordered (u : UniformCover) {q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    idx p < idx q := by
  by_cases b : 7 < q
  · obtain ⟨j,lj,fj,dj,ej⟩ := large_index u hq b
    by_cases a : 7 < p
    · obtain ⟨i,_,fi,_,ei⟩ := large_index u hp a
      have := entry_order hp hq lt fi fj dj
      omega
    have := small hp (by omega)
    omega
  have := small hp (by omega)
  have := small hq (by omega)
  omega

theorem conditional (u : UniformCover) : ∀ n : ℕ, 1 ≤ n →
    idx (Nat.nth Nat.Prime (n - 1)) < idx (Nat.nth Nat.Prime n) := by
  intro n hn
  exact ordered u (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega))

#print axioms conditional
end Yellowstone
