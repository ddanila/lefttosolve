import OMAStatements.S_mo_226124

/-! Finite memory for Chomp positions with two infinite columns.
The one-ray counting idea is from the desk notes of @treybeathard-jpg
and @Qwer2077. The window argument uses all subsets of the finite fringe. -/
namespace ChompStrip
open OMA.S_mo_226124

abbrev ax (i : ℕ) : Cell := (0,0,i)
abbrev ray (i : ℕ) : Cell := (0,1,i)
abbrev Board := Set Cell

theorem wf : WellFounded (fun T S : Board => ∃ c ∈ S, T = chomp S c) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,h⟩
  choose c mem eq using h
  obtain ⟨i,j,lt,le⟩ := wellQuasiOrdered_le c
  have anti : Antitone f := antitone_nat_of_succ_le fun n => by
    rw [eq n]
    exact Set.sdiff_subset
  have h := anti (show i+1 ≤ j from lt) (mem j)
  rw [eq i] at h
  exact h.2 le

theorem win {S : Board} : Wins S ↔ ∃ c ∈ S, c ≠ ax 0 ∧ ¬ Wins (chomp S c) := by
  induction S using wf.induction with
  | h S ih =>
    constructor
    · rintro ⟨c,hc,ne,h⟩
      refine ⟨c,hc,ne,?_⟩
      intro w
      obtain ⟨d,hd,dne,bad⟩ := (ih _ ⟨c,hc,rfl⟩).mp w
      exact bad (h d hd dne)
    · rintro ⟨c,hc,ne,h⟩
      apply Wins.move c hc ne
      intro d hd dne
      by_contra bad
      exact h ((ih _ ⟨c,hc,rfl⟩).mpr ⟨d,hd,dne,bad⟩)

lemma commute (S : Board) (c d : Cell) :
    chomp (chomp S c) d = chomp (chomp S d) c := by
  ext x
  simp only [chomp, Set.mem_sdiff, Set.mem_ofPred_eq]
  tauto

lemma absorb (S : Board) {c d : Cell} (h : c ≤ d) :
    chomp (chomp S d) c = chomp S c := by
  ext x
  change ((x ∈ S ∧ ¬ d ≤ x) ∧ ¬ c ≤ x) ↔ x ∈ S ∧ ¬ c ≤ x
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,fun b => a.2 (h.trans b)⟩,a.2⟩⟩

lemma cut {i : ℕ} {S : Board} {c : Cell} :
    c ∈ chomp S (ax i) ↔ c ∈ S ∧ c.2.2 < i := by
  simp [chomp]

lemma response {S : Board} (lose : ¬ Wins S) {i : ℕ} (present : ax i ∈ S) (hi : 0 < i) :
    ∃ c ∈ chomp S (ax i), (∀ j, c ≠ ax j) ∧ ¬ Wins (chomp (chomp S (ax i)) c) := by
  have w : Wins (chomp S (ax i)) := by
    by_contra h
    exact lose (win.mpr ⟨_,present,by simp [ax,hi.ne'],h⟩)
  obtain ⟨c,hc,ne,h⟩ := win.mp w
  refine ⟨c,hc,?_,h⟩
  rintro j rfl
  have lt : j < i := (cut.mp hc).2
  rw [absorb S (show ax j ≤ ax i from ⟨le_rfl,le_rfl,lt.le⟩)] at h
  exact lose (win.mpr ⟨_,hc.1,ne,h⟩)

lemma crowded {S : Board} {N : ℕ} {F : Finset Cell}
    (axis : ∀ i, 0 < i → i ≤ N → ax i ∈ S)
    (side : ∀ c ∈ S, (∀ j, c ≠ ax j) → c ∈ F)
    (many : F.card < N) : Wins S := by
  classical
  by_contra lose
  have rep (i : Fin N) := response lose (axis (i.val+1) (by omega) (by omega)) (by omega)
  choose c hc rest using rep
  let f : Fin N → ↥F := fun i => ⟨c i,side _ (hc i).1 (rest i).1⟩
  have distinct (i j : Fin N) (lt : i < j) (e : f i = f j) : False := by
    have eq : c i = c j := congrArg Subtype.val e
    have bad := (rest i).2
    rw [eq] at bad
    apply (rest j).2
    apply win.mpr
    refine ⟨ax (i.val+1),?_,by simp [ax],?_⟩
    · refine ⟨cut.mpr ⟨axis _ (by omega) (by omega),?_⟩,?_⟩
      · change i.val+1 < j.val+1
        omega
      intro le
      apply (rest j).1 (c j).2.2
      have l : (c j).1 ≤ 0 := le.1
      have r : (c j).2.1 ≤ 0 := le.2.1
      exact Prod.ext (le_antisymm l (by simp)) (Prod.ext (le_antisymm r (by simp)) rfl)
    · rw [commute _ (c j),absorb S (show ax (i.val+1) ≤ ax (j.val+1) from
        ⟨le_rfl,le_rfl,by change i.val+1 ≤ j.val+1; omega⟩)]
      exact bad
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (distinct i j l e).elim
    · exact l
    exact (distinct j i l e.symm).elim
  have := Fintype.card_le_of_injective f inj
  simp at this
  omega

def Side (c : Cell) := (∀ j, c ≠ ax j) ∧ (∀ j, c ≠ ray j)

lemma not_below {c : Cell} (s : Side c) (i : ℕ) : ¬ c ≤ ray i := by
  rintro ⟨l,r,_⟩
  change c.1 ≤ 0 at l
  change c.2.1 ≤ 1 at r
  have z : c.1 = 0 := by omega
  by_cases h : c.2.1 = 0
  · exact s.1 c.2.2 (Prod.ext z (Prod.ext h rfl))
  exact s.2 c.2.2 (Prod.ext z (Prod.ext (by change c.2.1 = 1; omega) rfl))

structure Good (F : Finset Cell) (S : Board) : Prop where
  axis : ∀ i, ax i ∈ S
  second : ∀ i, ray i ∈ S
  cover : ∀ c ∈ S, Side c → c ∈ F

lemma Good.child {F S} (g : Good F S) {c : Cell} (s : Side c) :
    Good F (chomp S c) where
  axis i := ⟨g.axis i, fun h => not_below s i
    (le_trans (show c ≤ ax i from h) (show ax i ≤ ray i from ⟨le_rfl,by change (0 : Fin 3) ≤ 1; decide,le_rfl⟩))⟩
  second i := ⟨g.second i,not_below s i⟩
  cover d hd := g.cover d hd.1

def slab (S : Board) (n k : ℕ) := chomp (chomp S (ax n)) (ray k)
def W (S : Board) (n t : ℕ) := Wins (slab S n (n-t))
def Earlier (S : Board) (k : ℕ) := ∃ i, 0 < i ∧ i ≤ k ∧ ¬ W S i 0

lemma axis_mem {S F} (g : Good F S) (n k i : ℕ) :
    ax i ∈ slab S n k ↔ i < n := by
  change (ax i ∈ chomp S (ax n) ∧ ¬ ray k ≤ ax i) ↔ _
  rw [cut]
  simp [ax,ray,g.axis,Prod.le_def,show ¬ (1 : Fin 3) ≤ 0 by decide]

lemma ray_mem {S F} (g : Good F S) (n k i : ℕ) :
    ray i ∈ slab S n k ↔ i < n ∧ i < k := by
  change (ray i ∈ chomp S (ax n) ∧ ¬ ray k ≤ ray i) ↔ _
  rw [cut,iff_true_intro (g.second i)]
  simp [Prod.le_def,ray]

lemma slab_full (S : Board) (n k : ℕ) (h : n ≤ k) :
    slab S n k = chomp S (ax n) := by
  unfold slab
  rw [commute,absorb S (show ax n ≤ ray k from ⟨le_rfl,by change (0 : Fin 3) ≤ 1; decide,h⟩)]

lemma W_zero (S : Board) (n : ℕ) : W S n 0 ↔ Wins (chomp S (ax n)) := by
  unfold W
  rw [Nat.sub_zero,slab_full _ _ _ le_rfl]

lemma far {S F} (g : Good F S) {n k : ℕ} (h : k + F.card + 1 < n) :
    Wins (slab S n k) := by
  classical
  apply crowded (N := n-1) (F := (Finset.range k).image ray ∪ F)
  · intro i _ hi
    exact (axis_mem g _ _ _).mpr (by omega)
  · intro c hc ne
    by_cases hr : ∃ j, c = ray j
    · obtain ⟨j,rfl⟩ := hr
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨j,Finset.mem_range.mpr ((ray_mem g _ _ _).mp hc).2,rfl⟩)
    exact Finset.mem_union_right _ (g.cover c hc.1.1 ⟨ne,not_exists.mp hr⟩)
  · have := Finset.card_union_le ((Finset.range k).image ray) F
    have le : ((Finset.range k).image ray).card ≤ k :=
      Finset.card_image_le.trans (Finset.card_range k).le
    omega

lemma cut_axis (S : Board) {i n : ℕ} (k : ℕ) (h : i < n) :
    chomp (slab S n k) (ax i) = slab S i k := by
  unfold slab
  rw [commute _ (ray k),absorb S (show ax i ≤ ax n from ⟨le_rfl,le_rfl,h.le⟩)]

lemma cut_ray (S : Board) (n : ℕ) {i k : ℕ} (h : i < k) :
    chomp (slab S n k) (ray i) = slab S n i :=
  absorb _ (show ray i ≤ ray k from ⟨le_rfl,le_rfl,h.le⟩)

lemma cut_side (S : Board) (n k : ℕ) (c : Cell) :
    chomp (slab S n k) c = slab (chomp S c) n k := by
  unfold slab
  rw [commute _ (ray k),commute S (ax n)]

/-- The gap t is measured from the first column down to the second.
Only t ≤ B matters, by the counting bound. -/
lemma recurrence {S F} (g : Good F S) {B n t : ℕ} (b : B = F.card+1)
    (ht : t ≤ B) (hn : B < n) (high : ∀ c ∈ F, c.2.2 < n-B) :
    W S n t ↔
      Earlier S (min (n-1) (n-t)) ∨
      (∃ v, 0 < v ∧ v < t ∧ ¬ W S (n-v) (t-v)) ∨
      (∃ u, t < u ∧ u ≤ B ∧ ¬ W S n u) ∨
      (∃ c ∈ S, Side c ∧ ¬ W (chomp S c) n t) := by
  unfold W
  rw [win]
  constructor
  · rintro ⟨c,hc,ne,bad⟩
    by_cases ha : ∃ i, c = ax i
    · obtain ⟨i,rfl⟩ := ha
      have hi := (axis_mem g _ _ _).mp hc
      rw [cut_axis S _ hi] at bad
      by_cases small : i ≤ n-t
      · rw [slab_full S i _ small] at bad
        left
        exact ⟨i,Nat.pos_of_ne_zero (fun e => ne (by rw [e])),by omega,
          fun w => bad ((W_zero S i).mp w)⟩
      right; left
      refine ⟨n-i,by omega,by omega,?_⟩
      rw [show n-(n-i) = i by omega,show i-(t-(n-i)) = n-t by omega]
      exact bad
    by_cases hr : ∃ i, c = ray i
    · obtain ⟨i,rfl⟩ := hr
      have hi := ((ray_mem g _ _ _).mp hc).2
      rw [cut_ray S _ hi] at bad
      have near : ¬ i + F.card + 1 < n := fun h => bad (far g h)
      right; right; left
      refine ⟨n-i,by omega,by omega,?_⟩
      rw [show n-(n-i) = i by omega]
      exact bad
    rw [cut_side] at bad
    exact Or.inr (Or.inr (Or.inr ⟨c,hc.1.1,⟨not_exists.mp ha,not_exists.mp hr⟩,bad⟩))
  · rintro (⟨i,hi,le,bad⟩|⟨v,hv,lt,bad⟩|⟨u,lt,le,bad⟩|⟨c,hc,s,bad⟩)
    · have h : i < n := by omega
      refine ⟨ax i,(axis_mem g _ _ _).mpr h,by simp [ax,hi.ne'],?_⟩
      rw [cut_axis S _ h,slab_full S i _ (le.trans (min_le_right _ _))]
      exact fun w => bad ((W_zero S i).mpr w)
    · have h : n-v < n := by omega
      refine ⟨ax (n-v),(axis_mem g _ _ _).mpr h,by simp [ax,show n-v ≠ 0 by omega],?_⟩
      rw [cut_axis S _ h]
      rw [show n-v-(t-v) = n-t by omega] at bad
      exact bad
    · have h : n-u < n-t := by omega
      refine ⟨ray (n-u),(ray_mem g _ _ _).mpr ⟨by omega,h⟩,by simp [ray,ax],?_⟩
      rw [cut_ray S _ h]
      exact bad
    · have low := high c (g.cover _ hc s)
      refine ⟨c,⟨cut.mpr ⟨hc,by omega⟩,?_⟩,s.1 0,?_⟩
      · intro le
        have l : n-t ≤ c.2.2 := le.2.2
        omega
      rw [cut_side]
      exact bad

def Agree (F : Finset Cell) (B n m : ℕ) : Prop :=
  ∀ S, Good F S → ∀ v < B, (Earlier S (n-v) ↔ Earlier S (m-v)) ∧
    ∀ t ≤ B, W S (n-v) t ↔ W S (m-v) t

lemma earlier_next (S : Board) (n : ℕ) :
    Earlier S (n+1) ↔ Earlier S n ∨ ¬ W S (n+1) 0 := by
  constructor
  · rintro ⟨i,p,h,bad⟩
    rcases Nat.eq_or_lt_of_le h with e|l
    · subst i; exact Or.inr bad
    exact Or.inl ⟨i,p,by omega,bad⟩
  rintro (⟨i,p,h,bad⟩|bad)
  · exact ⟨i,p,by omega,bad⟩
  exact ⟨n+1,by omega,le_rfl,bad⟩

lemma advance {F : Finset Cell} {B n m : ℕ} (b : B = F.card+1)
    (hn : B ≤ n) (hm : B ≤ m) (high : ∀ c ∈ F, c.2.2 < min n m + 1 - B)
    (old : Agree F B n m) : Agree F B (n+1) (m+1) := by
  have fresh (S : Board) (g : Good F S) (t : ℕ) (ht : t ≤ B) :
      W S (n+1) t ↔ W S (m+1) t := by
    induction S using wf.induction generalizing t with
    | h S ih =>
      generalize he : B-t = r
      induction r using Nat.strong_induction_on generalizing t with
      | h r lower =>
        rw [recurrence g b ht (by omega) (fun c h => by have := high c h; omega),
            recurrence g b ht (by omega) (fun c h => by have := high c h; omega)]
        refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
        · rw [show min (n+1-1) (n+1-t) = n-(t-1) by omega,
              show min (m+1-1) (m+1-t) = m-(t-1) by omega]
          exact (old S g (t-1) (by omega)).1
        · refine exists_congr fun v => and_congr_right fun hv => and_congr_right fun lt => ?_
          rw [show n+1-v = n-(v-1) by omega,show m+1-v = m-(v-1) by omega]
          exact not_congr ((old S g (v-1) (by omega)).2 _ (by omega))
        · refine exists_congr fun u => and_congr_right fun lt => and_congr_right fun le => ?_
          exact not_congr (lower (B-u) (by omega) u le rfl)
        · exact exists_congr fun c => and_congr_right fun hc => and_congr_right fun s =>
            not_congr (ih (chomp S c) ⟨c,hc,rfl⟩ (g.child s) t ht)
  intro S g v hv
  cases v with
  | zero =>
    simp only [Nat.sub_zero,earlier_next]
    exact ⟨or_congr (old S g 0 (by omega)).1 (not_congr (fresh S g 0 (by omega))),fresh S g⟩
  | succ v =>
    simp only [Nat.succ_sub_succ_eq_sub]
    exact old S g v (by omega)

abbrev Index (F : Finset Cell) := {S : Board // Good F S}

instance (F : Finset Cell) : Finite (Index F) := by
  let f : Index F → Set ↥F := fun S => {c | c.val ∈ S.val}
  apply Finite.of_injective f
  intro S T e
  apply Subtype.ext
  ext c
  by_cases a : ∃ j, c = ax j
  · obtain ⟨j,rfl⟩ := a
    exact iff_of_true (S.property.axis j) (T.property.axis j)
  by_cases r : ∃ j, c = ray j
  · obtain ⟨j,rfl⟩ := r
    exact iff_of_true (S.property.second j) (T.property.second j)
  have s : Side c := ⟨not_exists.mp a,not_exists.mp r⟩
  by_cases h : c ∈ F
  · exact Set.ext_iff.mp e ⟨c,h⟩
  exact iff_of_false (fun hc => h (S.property.cover c hc s)) (fun hc => h (T.property.cover c hc s))

abbrev Window (F : Finset Cell) (B : ℕ) :=
  Index F → Fin B → Prop × (Fin (B+1) → Prop)

def window (F : Finset Cell) (B n : ℕ) : Window F B :=
  fun S v => (Earlier S.val (n-v.val), fun t => W S.val (n-v.val) t.val)

lemma agree_of_eq {F B n m} (e : window F B n = window F B m) : Agree F B n m := by
  intro S g v hv
  have a := congrFun (congrFun e ⟨S,g⟩) ⟨v,hv⟩
  exact ⟨Iff.of_eq (congrArg Prod.fst a),fun t ht =>
    Iff.of_eq (congrFun (congrArg Prod.snd a) ⟨t,by omega⟩)⟩

lemma unique_loss {S F} (g : Good F S) {i j : ℕ} (p : 0 < i) (lt : i < j)
    (bad : ¬ W S i 0) : W S j 0 := by
  rw [W_zero] at bad ⊢
  apply win.mpr
  refine ⟨ax i,cut.mpr ⟨g.axis i,lt⟩,by simp [ax,p.ne'],?_⟩
  rw [absorb S (show ax i ≤ ax j from ⟨le_rfl,le_rfl,lt.le⟩)]
  exact bad

/-- Two equal windows rule out a first losing cutoff later on. -/
theorem stop_at_repeat {F S B n m} (g : Good F S) (b : B = F.card+1)
    (hn : B ≤ n) (lt : n < m) (high : ∀ c ∈ F, c.2.2 ≤ n-B)
    (e : window F B n = window F B m) :
    ∀ j ≥ m, W S j 0 := by
  have shift (t : ℕ) : Agree F B (n+t) (m+t) := by
    induction t with
    | zero => exact agree_of_eq e
    | succ t ih =>
      exact advance (n:=n+t) (m:=m+t) b (by omega) (by omega) (fun c h => by have := high c h; omega) ih
  intro j hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
  have eq := (shift t S g 0 (by omega)).2 0 (by omega)
  simp only [Nat.sub_zero] at eq
  by_contra bad
  exact bad (unique_loss g (by omega : 0 < n+t) (by omega : n+t < m+t) (mt eq.mp bad))

/-- A uniform upper bound for the height to check. The first repeated
window gives a smaller stopping point when computing examples. -/
noncomputable def limit (F : Finset Cell) (H : ℕ) :=
  H + (F.card+1) + Nat.card (Window F (F.card+1))

theorem above_limit {F S H} (g : Good F S) (high : ∀ c ∈ F, c.2.2 ≤ H) :
    ∀ j ≥ limit F H, W S j 0 := by
  let B := F.card+1
  let N := Nat.card (Window F B)
  let f : Fin (N+1) → Window F B := fun i => window F B (H+B+i.val)
  have no : ¬ Function.Injective f := by
    intro inj
    have le : Nat.card (Fin (N+1)) ≤ N := Nat.card_le_card_of_injective f inj
    rw [Nat.card_fin] at le
    omega
  obtain ⟨i,l,eq,ne⟩ := Function.not_injective_iff.mp no
  intro j hj
  change H+B+N ≤ j at hj
  have go (x y : Fin (N+1)) (h : x < y) (e : f x = f y) : W S j 0 := by
    apply stop_at_repeat (n:=H+B+x.val) (m:=H+B+y.val) g (B:=B) rfl (by omega)
      (by omega) _ e j (by omega)
    intro c hc
    exact (high c hc).trans (by omega)
  rcases lt_or_gt_of_ne ne with a|a
  · exact go i l a eq
  exact go l i a eq.symm

lemma second_wins {F S} (g : Good F S) (k : ℕ) : Wins (chomp S (ray k)) := by
  classical
  apply crowded (N := k+F.card+1) (F := (Finset.range k).image ray ∪ F)
  · intro i _ _
    exact ⟨g.axis i,fun le => (by decide : ¬ (1 : Fin 3) ≤ 0) le.2.1⟩
  · intro c hc ne
    by_cases hr : ∃ j, c = ray j
    · obtain ⟨j,rfl⟩ := hr
      have l : j < k := lt_of_not_ge fun le => hc.2 ⟨le_rfl,le_rfl,le⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr l,rfl⟩)
    exact Finset.mem_union_right _ (g.cover c hc.1 ⟨ne,not_exists.mp hr⟩)
  · have := Finset.card_union_le ((Finset.range k).image ray) F
    have le : ((Finset.range k).image ray).card ≤ k :=
      Finset.card_image_le.trans (Finset.card_range k).le
    omega

/-- Only bounded axial moves and moves in the finite fringe can win. -/
theorem finite_test {F S H} (g : Good F S) (high : ∀ c ∈ F, c.2.2 ≤ H) :
    Wins S ↔ Earlier S (limit F H) ∨ ∃ c ∈ F, c ∈ S ∧ Side c ∧ ¬ Wins (chomp S c) := by
  rw [win]
  constructor
  · rintro ⟨c,hc,ne,bad⟩
    by_cases a : ∃ i, c = ax i
    · obtain ⟨i,rfl⟩ := a
      have h := mt (W_zero S i).mp bad
      have l : ¬ limit F H ≤ i := fun hi => h (above_limit g high i hi)
      exact Or.inl ⟨i,Nat.pos_of_ne_zero (fun e => ne (by rw [e])),by omega,h⟩
    have s : Side c := ⟨not_exists.mp a,fun j e => bad (e.symm ▸ second_wins g j)⟩
    exact Or.inr ⟨c,g.cover c hc s,hc,s,bad⟩
  rintro (⟨i,p,_,bad⟩|⟨c,_,hc,s,bad⟩)
  · exact ⟨ax i,g.axis i,by simp [ax,p.ne'],mt (W_zero S i).mpr bad⟩
  exact ⟨c,hc,s.1 0,bad⟩

/-- Every board passed to Wins in the bounded axial test is finite. -/
lemma finite_cut (S : Board) (n : ℕ) : (chomp S (ax n)).Finite := by
  let U := (Finset.univ : Finset (Fin 3)) ×ˢ
    ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.range n)
  apply U.finite_toSet.subset
  intro c hc
  simpa [U] using (cut.mp hc).2

/-- Bounded-depth search. The only uses of Wins are on finite cuts in Earlier. -/
def test (F : Finset Cell) (bound : ℕ) : ℕ → Board → Prop
  | 0, _ => False
  | fuel+1, S => Earlier S bound ∨
      ∃ c ∈ F, c ∈ S ∧ Side c ∧ ¬ test F bound fuel (chomp S c)

theorem test_correct {F S H} (g : Good F S) (high : ∀ c ∈ F, c.2.2 ≤ H) (K : ℕ)
    (enough : ∀ T, Good F T → ∀ i ≥ K, W T i 0) :
    Wins S ↔ test F K (F.card+1) S := by
  classical
  suffices aux : ∀ fuel T, Good F T → (F.filter (· ∈ T)).card < fuel →
      (Wins T ↔ test F K fuel T) by
    exact aux _ _ g (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  intro fuel
  induction fuel with
  | zero => intro T h low; omega
  | succ fuel ih =>
    intro T h low
    rw [finite_test h high,test]
    refine or_congr ?_ (exists_congr fun c => and_congr_right fun hc =>
      and_congr_right fun mem => and_congr_right fun s => not_congr ?_)
    · constructor
      · rintro ⟨i,p,_,bad⟩
        exact ⟨i,p,le_of_not_gt (fun l => bad (enough T h i l.le)),bad⟩
      rintro ⟨i,p,_,bad⟩
      exact ⟨i,p,le_of_not_gt (fun l => bad (above_limit h high i l.le)),bad⟩
    · apply ih _ (h.child s)
      have strict : F.filter (· ∈ chomp T c) ⊂ F.filter (· ∈ T) := by
        constructor
        · intro d hd
          obtain ⟨hd,h'⟩ := Finset.mem_filter.mp hd
          exact Finset.mem_filter.mpr ⟨hd,h'.1⟩
        · intro sub
          have := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hc,mem⟩))).2
          exact this.2 (show c ≤ c from le_rfl)
      have := Finset.card_lt_card strict
      omega

/-- A full family of two-bite boards. The cuts can occur in either order. -/
def pair (a b : ℕ) : Board := chomp (chomp Set.univ (1,0,a)) (0,2,b)

def box (h : ℕ) : Finset Cell :=
  Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range h)

lemma pair_good (a b : ℕ) : Good (box (max a b)) (pair a b) where
  axis i := by simp [pair,chomp,ax]
  second i := by simp [pair,chomp,ray,show ¬ (2 : Fin 3) ≤ 1 by decide]
  cover c hc s := by
    have left := hc.1.2
    have right := hc.2
    change ¬ ((1:Fin 3) ≤ c.1 ∧ (0:Fin 3) ≤ c.2.1 ∧ a ≤ c.2.2) at left
    change ¬ ((0:Fin 3) ≤ c.1 ∧ (2:Fin 3) ≤ c.2.1 ∧ b ≤ c.2.2) at right
    have notRay := not_below s c.2.2
    have h : ¬ (c.1 ≤ 0 ∧ c.2.1 ≤ 1) := fun h => notRay ⟨h.1,h.2,le_rfl⟩
    simp only [box,Finset.mem_product,Finset.mem_univ,Finset.mem_range,true_and]
    omega

theorem pair_test (a b : ℕ) :
    let F := box (max a b)
    Wins (pair a b) ↔ test F (limit F (max a b)) (F.card+1) (pair a b) := by
  have high : ∀ c ∈ box (max a b), c.2.2 ≤ max a b := by
    intro c hc
    simp [box] at hc
    omega
  exact test_correct (pair_good a b) high _ fun _ h => above_limit h high

lemma lower_left {a b : ℕ} (bad : ¬ Wins (pair a b)) (j : ℕ) (lt : a < j) :
    Wins (pair j b) := by
  apply win.mpr
  refine ⟨(1,0,a),?_,by simp [ax],?_⟩
  · simp [pair,chomp,show ¬ j ≤ a by omega]
  · unfold pair
    rw [commute _ (0,2,b),absorb _ (show (1,0,a) ≤ ((1,0,j) : Cell) from
      ⟨le_rfl,le_rfl,lt.le⟩)]
    exact bad

lemma lower_right {a b : ℕ} (bad : ¬ Wins (pair a b)) (j : ℕ) (lt : b < j) :
    Wins (pair a j) := by
  apply win.mpr
  refine ⟨(0,2,b),?_,by simp [ax],?_⟩
  · simp [pair,chomp,show ¬ j ≤ b by omega]
  · unfold pair
    rw [absorb _ (show (0,2,b) ≤ ((0,2,j) : Cell) from ⟨le_rfl,le_rfl,lt.le⟩)]
    exact bad

/-- Losing pairs form a partial matching between the two opening families. -/
theorem matching {a b i j : ℕ} (h : ¬ Wins (pair a b)) (k : ¬ Wins (pair i j)) :
    (a = i ↔ b = j) := by
  constructor
  · rintro rfl
    rcases lt_trichotomy b j with l|l|l
    · exact (k (lower_right h j l)).elim
    · exact l
    exact (h (lower_right k b l)).elim
  rintro rfl
  rcases lt_trichotomy a i with l|l|l
  · exact (k (lower_left h i l)).elim
  · exact l
  exact (h (lower_left k a l)).elim

#print axioms pair_test
#print axioms matching
end ChompStrip
