import Window
import Engine

/-!
# An executable extension test for A381003

A state is a sparse map. At any positive center with an outstanding
equation we either force an endpoint or report a contradiction. A bound
on the size of a finite witness suffices for termination. Neither the
witness nor the observation window is enumerated.
-/

namespace A381003
open OMA.S_oeis_a381003 Chains
open Std (HashMap)

def Fits (m : Map) (a : ℕ → ℕ) : Prop :=
  ∀ i ∈ m, a i = get m i

def Ext (m : Map) : Prop := ∃ a, Valid a ∧ Fits m a

variable {m : Map} {i d : ℕ} {a : ℕ → ℕ}

lemma get_self (m : Map) (i d) : get (m.insert i d) i = d := by
  simp [get]

lemma get_old (m : Map) {i j : ℕ} (h : i ≠ j) (d) :
    get (m.insert i d) j = get m j := by
  simp [get, HashMap.getD_insert, h]

lemma advance (h : i ∉ m) :
    Fits (m.insert i d) a ↔ Fits m a ∧ a i = d := by
  constructor
  · intro f
    refine ⟨fun j hj => ?_, (f i (by simp)).trans (get_self m i d)⟩
    exact (f j (by simp [hj])).trans (get_old _ (by rintro rfl; contradiction) _)
  · rintro ⟨f,e⟩ j hj
    simp only [HashMap.mem_insert,beq_iff_eq] at hj
    rcases hj with rfl|hj
    · exact e.trans (get_self _ _ _).symm
    · exact (f j hj).trans (get_old _ (by rintro rfl; contradiction) _).symm

lemma dirty (h : bad m = some i) : i ∈ m ∧ ¬ Done m i :=
  ⟨HashMap.mem_keys.mp (List.mem_of_find?_eq_some h),
    of_decide_eq_true (List.find?_some (p := fun j => decide (¬ Done m j)) h)⟩

lemma clean (h : bad m = none) (i : ℕ) (hi : i ∈ m) : Done m i := by
  have g := List.find?_eq_none.mp h i (HashMap.mem_keys.mpr hi)
  exact of_not_not fun e => g (decide_eq_true e)

def radius (m : Map) := m.keys.toFinset.sup (fun i => i + get m i)

lemma closed_diagram (h : bad m = none) (z : 0 ∈ m) :
    Diagram (radius m) (get m) := by
  let L := radius m
  have fz : get m 0 = 0 := by simpa [Done] using clean h 0 z
  have closed : Diagram L (get m) := by
    refine ⟨fz,fun i hi => ?_⟩
    have mem : i ∈ m := by
      by_contra e
      simp [get, HashMap.getD_eq_fallback e] at hi
    have nz : i ≠ 0 := by rintro rfl; omega
    have c := clean h i mem
    simp only [Done, if_neg nz] at c
    refine ⟨Finset.le_sup (f := fun i => i + get m i)
      (List.mem_toFinset.mpr (HashMap.mem_keys.mpr mem)),?_⟩
    rcases c.2 with ⟨l,r⟩|⟨l,_,eq⟩
    · have lt : get m i < i := by
        by_contra! e
        rw [Nat.sub_eq_zero_of_le e] at l
        contradiction
      simp [lt, show get m (i-get m i) = 0 from HashMap.getD_eq_fallback l,
        show get m (i+get m i) = 0 from HashMap.getD_eq_fallback r]
    · rw [if_neg]
      · exact eq
      rintro ⟨lt,zero⟩
      have q := clean h _ l
      rw [Done, if_neg (by omega : i-get m i ≠ 0)] at q
      exact q.1.ne' zero
  exact closed

lemma good (h : bad m = none) (z : 0 ∈ m) : Ext m := by
  have closed := closed_diagram h z
  have fz := closed.1
  obtain ⟨b,v,f⟩ := OMA.R_oeis_a381003_R1_H1_R1.extendDiagram _ _ closed.1 closed.2
  refine ⟨b,v,fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact v.1.trans fz.symm
  have q := clean h _ hi
  rw [Done, if_neg p.ne'] at q
  exact f _ q.1

lemma force_adds (e : force m i = some k) :
    ∃ x v, x ∉ m ∧ k = m.insert x v := by
  unfold force at e
  dsimp only at e
  split at e
  · contradiction
  split at e
  · split at e
    · contradiction
    exact ⟨_,_,by assumption,(Option.some.inj e).symm⟩
  exact ⟨_,_,by assumption,(Option.some.inj e).symm⟩

lemma run_sound {n : ℕ} {k : Map} (z : 0 ∈ m) (h : run n m = some k) :
    Ext k ∧ ∀ a, Fits k a → Fits m a := by
  induction n generalizing m with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h
    split at h
    · rename_i e
      cases h
      exact ⟨good e z,fun _ f => f⟩
    rename_i i e
    cases ex : force m i with
    | none => simp [ex] at h
    | some v =>
      obtain ⟨x,d,p,rfl⟩ := force_adds ex
      obtain ⟨ext,keep⟩ := ih (m := m.insert x d) (by simp [z]) (by simpa [ex] using h)
      exact ⟨ext,fun a f => ((advance p).mp (keep a f)).1⟩

/-- Exactly the assigned nonzero entries together with the origin. -/
def Live (f : ℕ → ℕ) (x : ℕ) := x = 0 ∨ 0 < f x

def Tracks (m : Map) (f : ℕ → ℕ) :=
  Fits m f ∧ ∀ x ∈ m, Live f x

variable {L : ℕ} {f : ℕ → ℕ}

lemma tracks_add {x : ℕ} (e : x ∉ m) (t : Tracks m f) (p : 0 < f x)
    {d : ℕ} (q : f x = d) : Tracks (m.insert x d) f := by
  refine ⟨(advance e).mpr ⟨t.1,q⟩,fun y hy => ?_⟩
  simp only [HashMap.mem_insert,beq_iff_eq] at hy
  rcases hy with rfl|h
  · exact .inr p
  exact t.2 y h

/-- Each unfinished center forces an endpoint of *the same* finite witness. -/
lemma follows (z : 0 ∈ m) (h : bad m = some i) (g : Diagram L f)
    (t : Tracks m f) : ∃ k, force m i = some k ∧ Tracks k f := by
  obtain ⟨hi,fail⟩ := dirty h
  have v := t.1 i hi
  have nz : i ≠ 0 := by
    rintro rfl
    exact fail (by simp [Done,← v,g.1])
  have p := (t.2 _ hi).resolve_left nz
  have pp : 0 < get m i := v ▸ p
  have eq := (g.2 i p).2
  rw [v] at eq
  simp only [Done, if_neg nz,pp,true_and] at fail
  simp only [force, if_neg (show ¬ (i = 0 ∨ get m i = 0) by omega)]
  by_cases l : i-get m i ∈ m
  · rw [if_pos l]
    have left := t.2 _ l
    unfold Live at left
    rw [if_neg (by omega)] at eq
    have r : i+get m i ∉ m := fun e => fail (.inr ⟨l,e,by
      rw [← t.1 _ e,← t.1 _ l,eq]⟩)
    rw [if_neg r]
    exact ⟨_,rfl,tracks_add r t (by omega) (by rw [← t.1 _ l,eq])⟩
  · rw [if_neg l]
    have r : i+get m i ∈ m := by
      by_contra e
      exact fail (.inl ⟨l,e⟩)
    have right := (t.2 _ r).resolve_left (by omega)
    have lt : get m i < i := by
      by_contra! e
      rw [Nat.sub_eq_zero_of_le e] at l
      contradiction
    split at eq
    · omega
    exact ⟨_,rfl,tracks_add l t (by omega) (by rw [← t.1 _ r]; omega)⟩

lemma size_le (g : Diagram L f) (t : Tracks m f) : m.size ≤ L+1 := by
  have sub : m.keys.toFinset ⊆ Finset.range (L+1) := by
    intro x h
    rcases t.2 _ (HashMap.mem_keys.mp (List.mem_toFinset.mp h)) with rfl|p
    · simp
    have := (g.2 _ p).1
    exact Finset.mem_range.mpr (by omega)
  simpa only [List.toFinset_card_of_nodup HashMap.nodup_keys,
    HashMap.length_keys, Finset.card_range] using Finset.card_le_card sub

theorem run_complete {n : ℕ} (z : 0 ∈ m) (g : Diagram L f)
    (t : Tracks m f) (fuel : L+1 < m.size + n) : ∃ k, run n m = some k := by
  induction n generalizing m with
  | zero =>
    have := size_le g t
    omega
  | succ n ih =>
    rw [run]
    cases e : bad m with
    | none => exact ⟨_,rfl⟩
    | some i =>
      obtain ⟨k,go,inside⟩ := follows z e g t
      obtain ⟨x,d,p,rfl⟩ := force_adds go
      simp only [go,Option.bind_some]
      exact ih (by simp [z]) inside (by rw [HashMap.size_insert, if_neg p]; omega)

/-- No branch depends on any unknown future value. -/
lemma preserves (h : bad m = some i) (g : Valid a)
    (t : Fits m a) {k : Map} (e : force m i = some k) : Fits k a := by
  obtain ⟨hi,fail⟩ := dirty h
  have v := t i hi
  have nz : i ≠ 0 := by
    rintro rfl
    exact fail (by simp [Done,← v,g.1])
  obtain ⟨p,eq⟩ := g.2 i (by omega)
  rw [OMA.R_oeis_a381003_R1.shift_eq g.1,v] at eq
  have pp : 0 < get m i := v ▸ p
  simp only [Done, if_neg nz,pp,true_and] at fail
  simp only [force, if_neg (show ¬ (i = 0 ∨ get m i = 0) by omega)] at e
  split at e
  · rename_i l
    split at e
    · contradiction
    rename_i r
    cases e
    exact (advance r).mpr ⟨t,by rw [← t _ l,eq]⟩
  rename_i l
  have r : i+get m i ∈ m := by
    by_contra er
    exact fail (.inl ⟨l,er⟩)
  cases e
  exact (advance l).mpr ⟨t,by rw [← t _ r]; omega⟩

theorem run_forced {n : ℕ} {k : Map} (z : 0 ∈ m) (h : run n m = some k)
    (g : Valid a) : Fits k a ↔ Fits m a := by
  refine ⟨(run_sound z h).2 a,?_⟩
  induction n generalizing m with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h
    split at h
    · cases h; exact id
    rename_i i e
    cases ex : force m i with
    | none => simp [ex] at h
    | some v =>
      obtain ⟨x,d,p,rfl⟩ := force_adds ex
      intro t
      exact ih (m := m.insert x d) (by simp [z]) (by simpa [ex] using h)
        (preserves e g t ex)

lemma boundList_le {is : List ℕ} (h : i ∈ is) :
    i + 2 * get m i ≤ boundList m is := by
  induction is with
  | nil => simp at h
  | cons j js ih =>
    rw [boundList]
    rcases List.mem_cons.mp h with rfl|e
    · exact le_max_left _ _
    exact (ih e).trans (le_max_right _ _)

lemma witness (z : 0 ∈ m) (v : Ext m) :
    ∃ f, Diagram (limit m) f ∧ Tracks m f := by
  obtain ⟨b,h,t⟩ := v
  let S := m.keys.toFinset
  have mem (i) : i ∈ S ↔ i ∈ m := by simp [S]
  have bd (i) (hi : i ∈ S) : i + 2*b i ≤ base m := by
    rw [t i ((mem i).mp hi)]
    exact boundList_le (List.mem_toFinset.mp hi)
  have w : LocalWord (limit m) b := by
    refine ⟨h.1,fun i pi _ => ?_⟩
    obtain ⟨p,q⟩ := h.2 i pi
    rw [OMA.R_oeis_a381003_R1.shift_eq h.1] at q
    exact ⟨p,fun _ => q.symm⟩
  have count : (pending b S).card ≤ m.size := by
    have le := Finset.card_le_card (Finset.filter_subset
      (fun i => 0 < i ∧ (i-b i ∉ S ∨ i+b i ∉ S)) S)
    simpa only [pending,S,List.toFinset_card_of_nodup HashMap.nodup_keys,
      HashMap.length_keys] using le
  have big : reach (base m) m.size ≤ limit m := le_max_right _ _
  have small : base m ≤ limit m := le_max_left _ _
  obtain ⟨f,good,fixed⟩ := certify w big ((mem 0).mpr z)
    (fun i hi => by have := bd i hi; omega)
    (fun i hi => by have := bd i hi; unfold close; omega) count
  refine ⟨f,good,fun i hi => (fixed i ((mem i).mpr hi)).trans (t i hi),?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact .inl rfl
  exact .inr (by rw [fixed i ((mem i).mpr hi)]; exact (h.2 i p).1)

/-- This Boolean is a total decision procedure for sparse extension. -/
theorem propagate_iff (z : 0 ∈ m) :
    (propagate m).isSome = true ↔ Ext m := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨⟨a,g,t⟩,keep⟩ := run_sound z e
    exact ⟨a,g,keep _ t⟩
  · intro v
    obtain ⟨f,g,t⟩ := witness z v
    exact run_complete z g t (by omega)

end A381003
