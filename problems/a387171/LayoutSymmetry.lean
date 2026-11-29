import Stretch

namespace A387171

def representatives : List (ℕ × ℕ × List Rectangle) :=
  [(1, 4, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨0,2,1,3⟩, ⟨0,3,1,4⟩]),
   (2, 3, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨0,2,1,3⟩, ⟨1,0,2,3⟩]),
   (2, 3, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨0,2,2,3⟩, ⟨1,0,2,2⟩]),
   (2, 2, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨1,0,2,1⟩, ⟨1,1,2,2⟩]),
   (3, 2, [⟨0,0,1,1⟩, ⟨0,1,1,2⟩, ⟨1,0,2,2⟩, ⟨2,0,3,2⟩]),
   (2, 3, [⟨0,0,1,1⟩, ⟨0,1,1,3⟩, ⟨1,0,2,2⟩, ⟨1,2,2,3⟩]),
   (3, 2, [⟨0,0,1,2⟩, ⟨1,0,2,1⟩, ⟨1,1,2,2⟩, ⟨2,0,3,2⟩])]

def reflectX (w : ℕ) (r : Rectangle) : Rectangle :=
  ⟨w-r.right, r.bottom, w-r.left, r.top⟩

def reflectY (h : ℕ) (r : Rectangle) : Rectangle :=
  ⟨r.left, h-r.top, r.right, h-r.bottom⟩

def swapAxes (r : Rectangle) : Rectangle :=
  ⟨r.bottom, r.left, r.top, r.right⟩

def variant (w h : ℕ) (layout : List Rectangle) (flipX flipY swap : Bool) :
    ℕ × ℕ × List Rectangle :=
  let reflected := layout.map fun r =>
    let r' := if flipX then reflectX w r else r
    if flipY then reflectY h r' else r'
  if swap then (h, w, reflected.map swapAxes) else (w, h, reflected)

def contained (a b : List Rectangle) : Bool :=
  a.all fun r => b.contains r

def sameRectangles (a b : List Rectangle) : Bool := contained a b && contained b a

theorem sameRectangles_iff (a b : List Rectangle) :
    sameRectangles a b = true ↔ a.toFinset = b.toFinset := by
  simp only [sameRectangles, contained, Bool.and_eq_true_iff, List.all_eq_true,
    List.contains_iff_mem]
  constructor
  · rintro ⟨ab, ba⟩
    ext r
    simpa using Iff.intro (ab r) (ba r)
  · intro eq
    have same (r : Rectangle) : r ∈ a ↔ r ∈ b := by
      rw [← List.mem_toFinset, eq, List.mem_toFinset]
    exact ⟨fun r => (same r).mp, fun r => (same r).mpr⟩

def bitChoices : List Bool := [false, true]

def symmetryVariants : List (ℕ × ℕ × List Rectangle) :=
  representatives.flatMap fun (w, h, layout) =>
    bitChoices.flatMap fun flipX =>
    bitChoices.flatMap fun flipY =>
    bitChoices.map fun swap => variant w h layout flipX flipY swap

def represented (w h : ℕ) (layout : List Rectangle) : Bool :=
  symmetryVariants.any fun (rw, rh, v) => (rw == w) && (rh == h) && sameRectangles v layout

set_option maxHeartbeats 0 in
private theorem table_represented :
    (board 4 4).all (fun (w, h) => (layoutTable (w+1) (h+1)).all (represented (w+1) (h+1))) =
      true := by decide +kernel

theorem layout_represented (w h : ℕ) (wpos : 0 < w) (hpos : 0 < h)
    (wb : w ≤ 4) (hb : h ≤ 4) {layout : List Rectangle}
    (mem : layout ∈ compressedLayouts w h) :
    ∃ rep ∈ representatives, ∃ flipX flipY swap : Bool,
      let v := variant rep.1 rep.2.1 rep.2.2 flipX flipY swap
      v.1 = w ∧ v.2.1 = h ∧ v.2.2.toFinset = layout.toFinset := by
  rw [compressedLayouts_eq_table w h wpos hpos wb hb] at mem
  have inside : (w-1, h-1) ∈ board 4 4 := (mem_board _ _ _).mpr ⟨by omega, by omega⟩
  have checked := List.all_eq_true.mp table_represented _ inside
  change (layoutTable (w-1+1) (h-1+1)).all (represented (w-1+1) (h-1+1)) = true at checked
  rw [show w-1+1 = w by omega, show h-1+1 = h by omega] at checked
  obtain ⟨⟨rw, rh, v⟩, origin, valid⟩ :=
    List.any_eq_true.mp (List.all_eq_true.mp checked layout mem)
  simp only [Bool.and_eq_true_iff, beq_iff_eq, sameRectangles_iff] at valid
  obtain ⟨⟨a, b, rep⟩, member, intermediate⟩ := List.mem_flatMap.mp origin
  obtain ⟨x, _, intermediate⟩ := List.mem_flatMap.mp intermediate
  obtain ⟨y, _, intermediate⟩ := List.mem_flatMap.mp intermediate
  obtain ⟨s, _, eq⟩ := List.mem_map.mp intermediate
  exact ⟨(a, b, rep), member, x, y, s, by rw [eq]; exact ⟨valid.1.1, valid.1.2, valid.2⟩⟩

def Axis.reverse {n w : ℕ} (axis : Axis n w) : Axis n w where
  cut i := n - axis.cut (w-i)
  first := by simp [axis.last]
  last := by simp [axis.first]
  increasing i j lt bound := by
    have smaller : w-j < w-i := by omega
    have step := axis.increasing _ _ smaller (by omega)
    have within := axis.cut_le (show w-i ≤ w by omega) (le_refl w)
    rw [axis.last] at within
    omega

theorem reflectX_dimension {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (valid : r ∈ candidates w h) :
    (stretchRectangle xs ys (reflectX w r)).dimensions =
      (stretchRectangle xs.reverse ys r).dimensions := by
  obtain ⟨lr, rw, _, _⟩ := (mem_candidates w h r).mp valid
  have leftLe := xs.cut_le (show w-r.right ≤ w-r.left by omega) (show w-r.left ≤ w by omega)
  have rightLe := xs.cut_le (show w-r.left ≤ w by omega) (le_refl w)
  rw [xs.last] at rightLe
  have dx : xs.cut (w-r.left) - xs.cut (w-r.right) =
      (n-xs.cut (w-r.right)) - (n-xs.cut (w-r.left)) := by omega
  simp only [stretchRectangle, reflectX, Rectangle.dimensions, Axis.reverse]
  rw [dx]

theorem reflectY_dimension {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (valid : r ∈ candidates w h) :
    (stretchRectangle xs ys (reflectY h r)).dimensions =
      (stretchRectangle xs ys.reverse r).dimensions := by
  obtain ⟨_, _, bt, th⟩ := (mem_candidates w h r).mp valid
  have bottomLe := ys.cut_le (show h-r.top ≤ h-r.bottom by omega) (show h-r.bottom ≤ h by omega)
  have topLe := ys.cut_le (show h-r.bottom ≤ h by omega) (le_refl h)
  rw [ys.last] at topLe
  have dy : ys.cut (h-r.bottom) - ys.cut (h-r.top) =
      (n-ys.cut (h-r.top)) - (n-ys.cut (h-r.bottom)) := by omega
  simp only [stretchRectangle, reflectY, Rectangle.dimensions, Axis.reverse]
  rw [dy]

theorem swapAxes_dimension {n w h : ℕ} (xs : Axis n w) (ys : Axis n h) (r : Rectangle) :
    (stretchRectangle ys xs (swapAxes r)).dimensions = (stretchRectangle xs ys r).dimensions := by
  simp [stretchRectangle, swapAxes, Rectangle.dimensions, min_comm, max_comm]

theorem representative_candidates (rep : ℕ × ℕ × List Rectangle)
    (member : rep ∈ representatives) (r : Rectangle) (hr : r ∈ rep.2.2) :
    r ∈ candidates rep.1 rep.2.1 := by
  have checked : representatives.all (fun (w, h, layout) =>
      layout.all fun r => (candidates w h).contains r) = true := by decide +kernel
  exact List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked rep member) r hr)

theorem reflectX_candidate (w h : ℕ) (r : Rectangle) (mem : r ∈ candidates w h) :
    reflectX w r ∈ candidates w h := by
  obtain ⟨xl, xr, yb, yt⟩ := (mem_candidates w h r).mp mem
  apply (mem_candidates _ _ _).mpr
  exact ⟨by dsimp [reflectX]; omega, by dsimp [reflectX]; omega, yb, yt⟩

def Axis.oriented {n w : ℕ} (axis : Axis n w) (flip : Bool) : Axis n w :=
  if flip then axis.reverse else axis

theorem reflected_dimensions {n w h : ℕ} (xs : Axis n w) (ys : Axis n h)
    (r : Rectangle) (mem : r ∈ candidates w h) (flipX flipY : Bool) :
    (stretchRectangle xs ys
      (let r' := if flipX then reflectX w r else r
       if flipY then reflectY h r' else r')).dimensions =
    (stretchRectangle (xs.oriented flipX) (ys.oriented flipY) r).dimensions := by
  cases flipX <;> cases flipY
  · rfl
  · exact reflectY_dimension xs ys r mem
  · exact reflectX_dimension xs ys r mem
  · exact (reflectY_dimension xs ys _ (reflectX_candidate w h r mem)).trans
      (reflectX_dimension xs ys.reverse r mem)

theorem variant_dimensions {n : ℕ} (rep : ℕ × ℕ × List Rectangle)
    (member : rep ∈ representatives) (flipX flipY swap : Bool)
    (xs : Axis n (variant rep.1 rep.2.1 rep.2.2 flipX flipY swap).1)
    (ys : Axis n (variant rep.1 rep.2.1 rep.2.2 flipX flipY swap).2.1) :
    ∃ (ax : Axis n rep.1) (ay : Axis n rep.2.1),
      ((variant rep.1 rep.2.1 rep.2.2 flipX flipY swap).2.2.map
        (fun r => (stretchRectangle xs ys r).dimensions)).toFinset =
        (rep.2.2.map fun r => (stretchRectangle ax ay r).dimensions).toFinset := by
  obtain ⟨w, h, layout⟩ := rep
  cases swap
  · change Axis n w at xs
    change Axis n h at ys
    refine ⟨xs.oriented flipX, ys.oriented flipY, ?_⟩
    congr 1
    simp only [variant, Bool.false_eq_true, if_false, List.map_map]
    apply List.map_congr_left
    intro r hr
    exact reflected_dimensions xs ys r
      (representative_candidates (w, h, layout) member r hr) flipX flipY
  · change Axis n h at xs
    change Axis n w at ys
    refine ⟨ys.oriented flipX, xs.oriented flipY, ?_⟩
    congr 1
    simp only [variant, if_true, List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    rw [swapAxes_dimension ys xs]
    exact reflected_dimensions ys xs r
      (representative_candidates (w, h, layout) member r hr) flipX flipY

theorem representative_mem (rep : ℕ × ℕ × List Rectangle) (member : rep ∈ representatives) :
    rep.2.2 ∈ compressedLayouts rep.1 rep.2.1 := by
  have checked : representatives.all (fun (w, h, layout) =>
      decide (0 < w ∧ w ≤ 4 ∧ 0 < h ∧ h ≤ 4) && (layoutTable w h).contains layout) =
      true := by decide +kernel
  obtain ⟨allowed, named⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked rep member)
  have bounds := of_decide_eq_true allowed
  rw [compressedLayouts_eq_table _ _ bounds.1 bounds.2.2.1 bounds.2.1 bounds.2.2.2]
  exact List.contains_iff_mem.mp named

#print axioms layout_represented
#print axioms reflectX_dimension
#print axioms variant_dimensions

end A387171
