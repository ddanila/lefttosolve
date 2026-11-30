import FaroPackedJoin

namespace A394819

def packedJoinStride (leftSize rightSize : Nat) : Nat :=
  if leftSize ∣ rightSize ∨ rightSize ∣ leftSize then 2 else 1

theorem packedJoin_length_eq_stride (width leftSize rightSize left right : Nat) :
    (packedJoin width leftSize rightSize left right).length =
      packedJoinStride leftSize rightSize := by
  by_cases allowed : leftSize ∣ rightSize ∨ rightSize ∣ leftSize <;>
    simp [packedJoin, packedJoinStride, allowed]

/-- Decode the row-major pair index and the operation within that pair. -/
def packedJoinAtSplitOrdinal (width leftSize rightSize : Nat)
    (left right : Array Nat) (rank : Nat) : Nat :=
  let stride := packedJoinStride leftSize rightSize
  let pair := rank / stride
  (packedJoin width leftSize rightSize left[pair / right.size]! right[pair % right.size]!)[rank % stride]!

theorem packedJoinAtSplitOrdinal_encode (width leftSize rightSize : Nat)
    (left right : Array Nat) (i j op : Nat) (hj : j < right.size)
    (hop : op < packedJoinStride leftSize rightSize) :
    packedJoinAtSplitOrdinal width leftSize rightSize left right
      (packedJoinStride leftSize rightSize * (right.size * i + j) + op) =
      (packedJoin width leftSize rightSize left[i]! right[j]!)[op]! := by
  have stridePos : 0 < packedJoinStride leftSize rightSize := by omega
  have rightPos : 0 < right.size := by omega
  simp only [packedJoinAtSplitOrdinal, Nat.mul_add_div stridePos,
    Nat.div_eq_of_lt hop, Nat.add_zero, Nat.mul_add_div rightPos, Nat.div_eq_of_lt hj,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hop, Nat.mod_eq_of_lt hj]

def packedJoinSplitSize (blocks : Nat) (rows : Array (Array Nat)) (leftSize : Nat) : Nat :=
  let rightSize := blocks - leftSize
  rows[leftSize]!.size * rows[rightSize]!.size * packedJoinStride leftSize rightSize

private def findPackedJoinSplit (width blocks : Nat) (rows : Array (Array Nat)) :
    Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | leftSize, remaining + 1, rank =>
    let count := packedJoinSplitSize blocks rows leftSize
    if rank < count then
      let rightSize := blocks - leftSize
      packedJoinAtSplitOrdinal width leftSize rightSize rows[leftSize]! rows[rightSize]! rank
    else
      findPackedJoinSplit width blocks rows (leftSize + 1) remaining (rank - count)

/-- Evaluate an ordinal in the concatenation-then-shuffle order for each pair
of child keys, with the left size increasing from one to `blocks - 1`. -/
def packedJoinAtOrdinal (width blocks : Nat) (rows : Array (Array Nat)) (ordinal : Nat) : Nat :=
  findPackedJoinSplit width blocks rows 1 (blocks - 1) ordinal

private def findPackedJoinWith (width blocks : Nat) (rowSize : Nat → Nat)
    (keyAt : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | _, 0, _ => 0
  | leftSize, remaining + 1, rank =>
    let rightSize := blocks - leftSize
    let stride := packedJoinStride leftSize rightSize
    let count := rowSize leftSize * rowSize rightSize * stride
    if rank < count then
      let pair := rank / stride
      (packedJoin width leftSize rightSize
        (keyAt leftSize (pair / rowSize rightSize))
        (keyAt rightSize (pair % rowSize rightSize)))[rank % stride]!
    else
      findPackedJoinWith width blocks rowSize keyAt (leftSize + 1) remaining (rank - count)

/-- Every chunk has the configured length except the final chunk, which
may be shorter. -/
def uniformJoinChunks (size : Nat) : List (List Nat) → Bool
  | [] => true
  | [last] => decide (last.length ≤ size)
  | first :: second :: tail =>
    (first.length == size) && uniformJoinChunks size (second :: tail)

theorem getElem_flatten_uniformJoinChunks (size : Nat) (positive : 0 < size)
    (chunks : List (List Nat)) (uniform : uniformJoinChunks size chunks = true) (index : Nat) :
    chunks.flatten[index]! = (chunks[index / size]!)[index % size]! := by
  induction chunks generalizing index with
  | nil => simp [show (default : List Nat) = [] from rfl]
  | cons first rest ih =>
    cases rest with
    | nil =>
      have small : first.length ≤ size := by simpa [uniformJoinChunks] using uniform
      by_cases within : index < size
      · simp [Nat.div_eq_of_lt within, Nat.mod_eq_of_lt within]
      · have outer : ¬ index / size < ([first] : List (List Nat)).length := by
          change ¬ index / size < 1
          rwa [Nat.div_lt_iff_lt_mul positive, Nat.one_mul]
        have inner : ¬ index < first.length := by omega
        rw [getElem!_neg [first] _ outer]
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
          getElem!_neg first index inner]
        rfl
    | cons second tail =>
      simp only [uniformJoinChunks, Bool.and_eq_true, beq_iff_eq] at uniform
      obtain ⟨full, remaining⟩ := uniform
      rw [List.flatten_cons]
      by_cases within : index < size
      · have inFirst : index < first.length := by rwa [full]
        rw [Nat.div_eq_of_lt within, Nat.mod_eq_of_lt within, List.getElem!_cons_zero]
        simp only [getElem!_def, List.getElem?_append_left inFirst]
      · have past : first.length ≤ index := by omega
        have address : index = first.length + (index - first.length) := by omega
        have quotient : index / size = (index - first.length) / size + 1 := by
          conv_lhs => rw [address, full]
          simpa only [full] using Nat.add_div_left (index - size) positive
        have remainder : index % size = (index - first.length) % size := by
          conv_lhs => rw [address, full]
          simpa only [full] using Nat.add_mod_left size (index - size)
        rw [quotient, remainder, List.getElem!_cons_succ]
        simp only [getElem!_def, List.getElem?_append_right past]
        simpa only [getElem!_def] using ih remaining (index - first.length)

/-- Decode a join ordinal using indexed access to the child rows. -/
def packedJoinAtOrdinalWith (width blocks : Nat) (rowSize : Nat → Nat)
    (keyAt : Nat → Nat → Nat) (ordinal : Nat) : Nat :=
  findPackedJoinWith width blocks rowSize keyAt 1 (blocks - 1) ordinal

/-- The two child row positions and operation selected by a join ordinal. -/
structure PackedJoinAddress where
  leftSize : Nat
  rightSize : Nat
  leftIndex : Nat
  rightIndex : Nat
  operation : Nat

private def findPackedJoinAddress (blocks : Nat) (rowSize : Nat → Nat) :
    Nat → Nat → Nat → Option PackedJoinAddress
  | _, 0, _ => none
  | leftSize, remaining + 1, rank =>
    let rightSize := blocks - leftSize
    let stride := packedJoinStride leftSize rightSize
    let count := rowSize leftSize * rowSize rightSize * stride
    if rank < count then
      let pair := rank / stride
      some ⟨leftSize, rightSize, pair / rowSize rightSize, pair % rowSize rightSize, rank % stride⟩
    else
      findPackedJoinAddress blocks rowSize (leftSize + 1) remaining (rank - count)

/-- Decode an ordinal without evaluating either child row key. -/
def packedJoinAddress (blocks : Nat) (rowSize : Nat → Nat) (ordinal : Nat) :
    Option PackedJoinAddress :=
  findPackedJoinAddress blocks rowSize 1 (blocks - 1) ordinal

theorem packedJoinAddress_sizes (blocks : Nat) (rowSize : Nat → Nat) (ordinal : Nat)
    (address : PackedJoinAddress) (found : packedJoinAddress blocks rowSize ordinal = some address) :
    0 < address.leftSize ∧ 0 < address.rightSize ∧ address.leftSize + address.rightSize = blocks := by
  have step (first remaining rank : Nat) (positive : 0 < first)
      (bounded : first + remaining ≤ max blocks 1)
      (h : findPackedJoinAddress blocks rowSize first remaining rank = some address) :
      0 < address.leftSize ∧ 0 < address.rightSize ∧ address.leftSize + address.rightSize = blocks := by
    induction remaining generalizing first rank with
    | zero => simp [findPackedJoinAddress] at h
    | succ remaining ih =>
      simp only [findPackedJoinAddress] at h
      split at h
      · injection h with equal
        subst address
        simp only
        omega
      · exact ih _ _ (by omega) (by omega) h
  exact step 1 (blocks-1) ordinal (by omega) (by omega) found

def PackedJoinAddress.eval (address : PackedJoinAddress) (width : Nat)
    (keyAt : Nat → Nat → Nat) : Nat :=
  (packedJoin width address.leftSize address.rightSize
    (keyAt address.leftSize address.leftIndex)
    (keyAt address.rightSize address.rightIndex))[address.operation]!

theorem packedJoinAtOrdinalWith_eq_address (width blocks : Nat) (rowSize : Nat → Nat)
    (keyAt : Nat → Nat → Nat) (ordinal : Nat) :
    packedJoinAtOrdinalWith width blocks rowSize keyAt ordinal =
      ((packedJoinAddress blocks rowSize ordinal).map (·.eval width keyAt)).getD 0 := by
  have step (first remaining rank : Nat) :
      findPackedJoinWith width blocks rowSize keyAt first remaining rank =
        ((findPackedJoinAddress blocks rowSize first remaining rank).map (·.eval width keyAt)).getD 0 := by
    induction remaining generalizing first rank with
    | zero => rfl
    | succ remaining ih =>
      simp only [findPackedJoinWith, findPackedJoinAddress]
      split <;> first | rfl | exact ih _ _
  exact step 1 (blocks-1) ordinal

theorem PackedJoinAddress.eval_concat (address : PackedJoinAddress) (width : Nat)
    (keyAt : Nat → Nat → Nat) (concat : address.operation = 0) :
    address.eval width keyAt =
      packedConcatKey width address.leftSize address.rightSize
        (keyAt address.leftSize address.leftIndex) (keyAt address.rightSize address.rightIndex) := by
  simp only [PackedJoinAddress.eval, concat, packedJoin]
  split <;> rfl

theorem packedJoinAtOrdinalWith_eq (width blocks : Nat) (rows : Array (Array Nat))
    (rowSize : Nat → Nat) (keyAt : Nat → Nat → Nat)
    (sizes : ∀ b, rowSize b = rows[b]!.size)
    (lookup : ∀ b index, keyAt b index = (rows[b]!)[index]!) (ordinal : Nat) :
    packedJoinAtOrdinalWith width blocks rowSize keyAt ordinal =
      packedJoinAtOrdinal width blocks rows ordinal := by
  have sizesEq : rowSize = fun b => rows[b]!.size := funext sizes
  have lookupEq : keyAt = fun b index => (rows[b]!)[index]! :=
    funext fun b => funext (lookup b)
  subst rowSize
  subst keyAt
  have step (first remaining rank : Nat) :
      findPackedJoinWith width blocks (fun b => rows[b]!.size)
        (fun b index => (rows[b]!)[index]!) first remaining rank =
        findPackedJoinSplit width blocks rows first remaining rank := by
    induction remaining generalizing first rank with
    | zero => rfl
    | succ remaining ih =>
      simp only [findPackedJoinWith, findPackedJoinSplit, packedJoinSplitSize,
        packedJoinAtSplitOrdinal, ih]
      rfl
  exact step 1 (blocks-1) ordinal

/-- An ordinal lookup only reads rows with strictly fewer blocks. -/
theorem packedJoinAtOrdinalWith_key_congr (width blocks : Nat) (rowSize : Nat → Nat)
    (firstKey secondKey : Nat → Nat → Nat)
    (same : ∀ b, 0 < b → b < blocks → ∀ i, firstKey b i = secondKey b i)
    (ordinal : Nat) :
    packedJoinAtOrdinalWith width blocks rowSize firstKey ordinal =
      packedJoinAtOrdinalWith width blocks rowSize secondKey ordinal := by
  have go (first remaining rank : Nat) (positive : 0 < first)
      (bounded : first + remaining ≤ max blocks 1) :
      findPackedJoinWith width blocks rowSize firstKey first remaining rank =
        findPackedJoinWith width blocks rowSize secondKey first remaining rank := by
    induction remaining generalizing first rank with
    | zero => rfl
    | succ remaining ih =>
      have leftLt : first < blocks := by omega
      have rightPos : 0 < blocks-first := by omega
      have rightLt : blocks-first < blocks := by omega
      simp only [findPackedJoinWith, same first positive leftLt,
        same (blocks-first) rightPos rightLt, ih (first+1) _ (by omega) (by omega)]
  exact go 1 (blocks-1) ordinal (by decide) (by omega)

def packedJoinSplitOffset (blocks : Nat) (rows : Array (Array Nat)) : Nat → Nat → Nat
  | _, 0 => 0
  | first, skipped + 1 =>
    packedJoinSplitSize blocks rows first + packedJoinSplitOffset blocks rows (first + 1) skipped

private theorem findPackedJoinSplit_at_offset (width blocks : Nat) (rows : Array (Array Nat))
    (first skipped remaining rank : Nat)
    (valid : rank < packedJoinSplitSize blocks rows (first + skipped)) :
    findPackedJoinSplit width blocks rows first (skipped + (remaining + 1))
      (packedJoinSplitOffset blocks rows first skipped + rank) =
    packedJoinAtSplitOrdinal width (first + skipped) (blocks - (first + skipped))
      rows[first + skipped]! rows[blocks - (first + skipped)]! rank := by
  induction skipped generalizing first with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, packedJoinSplitOffset] at valid ⊢
    rw [findPackedJoinSplit, if_pos valid]
  | succ skipped ih =>
    have hskip : skipped + 1 + (remaining + 1) = skipped + (remaining + 1) + 1 := by omega
    rw [hskip, packedJoinSplitOffset, findPackedJoinSplit]
    rw [if_neg (by omega), show
      packedJoinSplitSize blocks rows first + packedJoinSplitOffset blocks rows (first + 1) skipped + rank -
        packedJoinSplitSize blocks rows first = packedJoinSplitOffset blocks rows (first + 1) skipped + rank
      by omega]
    have hindex : first + (skipped + 1) = first + 1 + skipped := by omega
    rw [hindex] at valid ⊢
    exact ih (first + 1) valid

theorem packedJoinAtOrdinal_split (width blocks : Nat) (rows : Array (Array Nat))
    (skipped rank : Nat) (available : skipped < blocks - 1)
    (valid : rank < packedJoinSplitSize blocks rows (1 + skipped)) :
    packedJoinAtOrdinal width blocks rows (packedJoinSplitOffset blocks rows 1 skipped + rank) =
      packedJoinAtSplitOrdinal width (1 + skipped) (blocks - (1 + skipped))
        rows[1 + skipped]! rows[blocks - (1 + skipped)]! rank := by
  unfold packedJoinAtOrdinal
  rw [show blocks - 1 = skipped + (blocks - 2 - skipped + 1) by omega]
  exact findPackedJoinSplit_at_offset width blocks rows 1 skipped (blocks - 2 - skipped) rank valid

private theorem packedJoinSplitOffset_rank_lt (blocks : Nat) (rows : Array (Array Nat))
    (first skipped remaining rank : Nat)
    (valid : rank < packedJoinSplitSize blocks rows (first + skipped)) :
    packedJoinSplitOffset blocks rows first skipped + rank <
      packedJoinSplitOffset blocks rows first (skipped + (remaining + 1)) := by
  induction skipped generalizing first with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, packedJoinSplitOffset] at valid ⊢
    omega
  | succ skipped ih =>
    have hskip : skipped + 1 + (remaining + 1) = skipped + (remaining + 1) + 1 := by omega
    have hindex : first + (skipped + 1) = first + 1 + skipped := by omega
    rw [hskip, packedJoinSplitOffset, packedJoinSplitOffset]
    rw [hindex] at valid
    have h := ih (first + 1) valid
    omega

theorem packedJoinAtOrdinal_contains (width blocks : Nat) (rows : Array (Array Nat))
    (skipped i j op : Nat) (available : skipped < blocks - 1)
    (hi : i < rows[1 + skipped]!.size) (hj : j < rows[blocks - (1 + skipped)]!.size)
    (hop : op < packedJoinStride (1 + skipped) (blocks - (1 + skipped))) :
    ∃ ordinal < packedJoinSplitOffset blocks rows 1 (blocks - 1),
      packedJoinAtOrdinal width blocks rows ordinal =
        (packedJoin width (1 + skipped) (blocks - (1 + skipped))
          (rows[1 + skipped]!)[i]! (rows[blocks - (1 + skipped)]!)[j]!)[op]! := by
  let left := rows[1 + skipped]!
  let right := rows[blocks - (1 + skipped)]!
  let stride := packedJoinStride (1 + skipped) (blocks - (1 + skipped))
  let rank := stride * (right.size * i + j) + op
  have hp : right.size * i + j < left.size * right.size := by
    have hmul := Nat.mul_le_mul_left right.size (show i + 1 ≤ left.size by exact hi)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm right.size left.size] at hmul
    change j < right.size at hj
    omega
  have valid : rank < packedJoinSplitSize blocks rows (1 + skipped) := by
    have hmul := Nat.mul_le_mul_left stride (show right.size * i + j + 1 ≤ _ from hp)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm stride (left.size * right.size)] at hmul
    change op < stride at hop
    change stride * (right.size * i + j) + op < left.size * right.size * stride
    omega
  refine ⟨packedJoinSplitOffset blocks rows 1 skipped + rank, ?_, ?_⟩
  · rw [show blocks - 1 = skipped + (blocks - 2 - skipped + 1) by omega]
    exact packedJoinSplitOffset_rank_lt blocks rows 1 skipped (blocks - 2 - skipped) rank valid
  · rw [packedJoinAtOrdinal_split width blocks rows skipped rank available valid]
    exact packedJoinAtSplitOrdinal_encode _ _ _ left right i j op hj hop

private theorem findPackedJoinSplit_mem (width blocks : Nat) (rows : Array (Array Nat))
    (first remaining rank : Nat)
    (valid : rank < packedJoinSplitOffset blocks rows first remaining) :
    ∃ k < remaining, ∃ left ∈ (rows[first+k]!).toList,
      ∃ right ∈ (rows[blocks-(first+k)]!).toList,
        findPackedJoinSplit width blocks rows first remaining rank ∈
          packedJoin width (first+k) (blocks-(first+k)) left right := by
  induction remaining generalizing first rank with
  | zero => simp [packedJoinSplitOffset] at valid
  | succ remaining ih =>
    rw [findPackedJoinSplit]
    by_cases here : rank < packedJoinSplitSize blocks rows first
    · rw [if_pos here]
      let left := rows[first]!
      let right := rows[blocks-first]!
      let stride := packedJoinStride first (blocks-first)
      let pair := rank / stride
      change rank < left.size * right.size * stride at here
      have stridePos : 0 < stride := by
        dsimp [stride, packedJoinStride]
        split <;> decide
      have rightPos : 0 < right.size := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at here
      have hi : pair / right.size < left.size :=
        (Nat.div_lt_iff_lt_mul rightPos).2 ((Nat.div_lt_iff_lt_mul stridePos).2 here)
      have hj : pair % right.size < right.size := Nat.mod_lt _ rightPos
      have hl : left[pair / right.size]! ∈ left.toList := by
        rw [getElem!_pos left (pair / right.size) hi]
        exact Array.getElem_mem_toList hi
      have hr : right[pair % right.size]! ∈ right.toList := by
        rw [getElem!_pos right (pair % right.size) hj]
        exact Array.getElem_mem_toList hj
      have hop : rank % stride <
          (packedJoin width first (blocks-first) left[pair / right.size]!
            right[pair % right.size]!).length := by
        rw [packedJoin_length_eq_stride]
        exact Nat.mod_lt _ stridePos
      refine ⟨0, Nat.zero_lt_succ _, _, by simpa using hl, _, by simpa using hr, ?_⟩
      let outputs := packedJoin width first (blocks-first) left[pair / right.size]!
        right[pair % right.size]!
      change outputs[rank % stride]! ∈ outputs
      rw [getElem!_pos outputs (rank % stride) hop]
      exact List.getElem_mem hop
    · rw [if_neg here]
      rw [packedJoinSplitOffset] at valid
      have later : rank - packedJoinSplitSize blocks rows first <
          packedJoinSplitOffset blocks rows (first+1) remaining := by omega
      obtain ⟨k, hk, left, hl, right, hr, member⟩ := ih (first+1) _ later
      refine ⟨k+1, by omega, left, ?_, right, ?_, ?_⟩
      all_goals simpa only [show first + (k+1) = first+1+k by omega] using ‹_›

theorem packedJoinAtOrdinal_mem (width blocks : Nat) (rows : Array (Array Nat)) (rank : Nat)
    (valid : rank < packedJoinSplitOffset blocks rows 1 (blocks-1)) :
    ∃ k < blocks-1, ∃ left ∈ (rows[1+k]!).toList,
      ∃ right ∈ (rows[blocks-(1+k)]!).toList,
        packedJoinAtOrdinal width blocks rows rank ∈
          packedJoin width (1+k) (blocks-(1+k)) left right :=
  findPackedJoinSplit_mem width blocks rows 1 (blocks-1) rank valid

/-- Decode the least significant ordinal first, using a fixed number of bits
per entry. Child keys must use the same row order as the encoder. -/
def decodeJoinOrdinals (width blocks bits count payload : Nat)
    (rows : Array (Array Nat)) : List Nat :=
  let rec decode : Nat → Nat → List Nat
    | 0, _ => []
    | remaining + 1, rest =>
      packedJoinAtOrdinal width blocks rows (rest % (2^bits)) ::
        decode remaining (rest >>> bits)
  decode count payload

/-- Read the requested number of fixed-width fields, least significant first. -/
def decodeOrdinalFields (bits : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, payload =>
    payload % (2^bits) :: decodeOrdinalFields bits count (payload >>> bits)

theorem drop_decodeOrdinalFields (bits count payload offset : Nat) :
    (decodeOrdinalFields bits count payload).drop offset =
      decodeOrdinalFields bits (count - offset) (payload >>> (offset * bits)) := by
  induction offset generalizing count payload with
  | zero => simp
  | succ offset ih =>
    cases count with
    | zero => simp [decodeOrdinalFields]
    | succ count =>
      simp only [decodeOrdinalFields, List.drop_succ_cons, ih, Nat.succ_sub_succ_eq_sub,
        Nat.succ_mul]
      rw [Nat.add_comm (offset * bits) bits, Nat.shiftRight_add]

theorem take_decodeOrdinalFields (bits count payload limit : Nat) :
    (decodeOrdinalFields bits count payload).take limit =
      decodeOrdinalFields bits (min limit count) payload := by
  induction limit generalizing count payload with
  | zero => simp [decodeOrdinalFields]
  | succ limit ih =>
    cases count with
    | zero => simp [decodeOrdinalFields]
    | succ count => simp [decodeOrdinalFields, Nat.succ_min_succ, ih]

theorem getElem!_map_decodeOrdinalFields (f : Nat → Nat) (bits count payload index : Nat)
    (bounded : index < count) :
    ((decodeOrdinalFields bits count payload).map f)[index]! =
      f ((payload >>> (index * bits)) % (2^bits)) := by
  have atHead : ((decodeOrdinalFields bits count payload).map f)[index]! =
      (((decodeOrdinalFields bits count payload).map f).drop index)[0]! := by
    simp only [getElem!_def, List.getElem?_drop, Nat.add_zero]
  rw [atHead, ← List.map_drop, drop_decodeOrdinalFields]
  cases h : count - index with
  | zero => omega
  | succ rest => simp [decodeOrdinalFields]

/-- Decode first differences of representative ordinals. The three common
positive differences use one, two, or three bits. The remaining differences
use a three-bit escape followed by a signed 17-bit field. -/
def decodeOrdinalDeltas : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | count + 1, previous, payload =>
    let (value, rest) :=
      if payload % 2 == 0 then (previous + 2, payload >>> 1)
      else if payload % 4 == 1 then (previous + 1, payload >>> 2)
      else if payload % 8 == 3 then (previous + 12, payload >>> 3)
      else
        let code := (payload >>> 3) % (2^17)
        let value := if code % 2 == 0 then previous + code/2
          else previous - (code/2 + 1)
        (value, payload >>> 20)
    value :: decodeOrdinalDeltas count value rest

/-- Each stored row contains its count, field width, and packed ordinals. -/
def ordinalEncodedRowSize (fields : Array (Nat × Nat × Nat)) (blocks : Nat) : Nat :=
  fields[blocks]!.1

/-- Evaluate compressed child rows recursively, with a smaller fuel allowance
at each join. The only nonempty base row is the one-block row. -/
def ordinalEncodedKeyAt (width : Nat) (fields : Array (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, blocks, index =>
    let (count, bits, payload) := fields[blocks]!
    if blocks ≤ 1 || index ≥ count then 0
    else
      packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields fuel) ((payload >>> (bits*index)) % (2^bits))

theorem ordinalEncodedKeyAt_fuel_irrelevant (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks : Nat) :
    ∀ first second, blocks ≤ first → blocks ≤ second → ∀ index,
      ordinalEncodedKeyAt width fields first blocks index =
        ordinalEncodedKeyAt width fields second blocks index := by
  induction blocks using Nat.strong_induction_on with
  | h blocks ih =>
    intro first second hfirst hsecond index
    cases first with
    | zero =>
      have hz : blocks = 0 := by omega
      subst blocks
      cases second <;> simp [ordinalEncodedKeyAt]
    | succ first =>
      cases second with
      | zero =>
        have hz : blocks = 0 := by omega
        subst blocks
        simp [ordinalEncodedKeyAt]
      | succ second =>
        simp only [ordinalEncodedKeyAt]
        split
        · rfl
        · apply packedJoinAtOrdinalWith_key_congr
          intro child _ smaller i
          exact ih child smaller first second (by omega) (by omega) i

def ordinalEncodedRow (width : Nat) (fields : Array (Nat × Nat × Nat)) (blocks : Nat) :
    List Nat :=
  (List.range (ordinalEncodedRowSize fields blocks)).map (ordinalEncodedKeyAt width fields blocks blocks)

theorem length_decodeOrdinalFields (bits count payload : Nat) :
    (decodeOrdinalFields bits count payload).length = count := by
  induction count generalizing payload with
  | zero => rfl
  | succ count ih => simp [decodeOrdinalFields, ih]

theorem ordinalEncodedRow_eq (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks : Nat) (positive : 1 < blocks) (count bits payload : Nat)
    (data : fields[blocks]! = (count, bits, payload)) :
    ordinalEncodedRow width fields blocks =
      (decodeOrdinalFields bits count payload).map
        (packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
          (ordinalEncodedKeyAt width fields (blocks-1))) := by
  have hsize : ordinalEncodedRowSize fields blocks = count := by simp [ordinalEncodedRowSize, data]
  have step : blocks = blocks-1+1 := by omega
  apply List.ext_getElem (by simp [ordinalEncodedRow, hsize, length_decodeOrdinalFields])
  intro index leftBound rightBound
  have inside : index < count := by
    simpa [ordinalEncodedRow, hsize] using leftBound
  let evaluate := packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
    (ordinalEncodedKeyAt width fields (blocks-1))
  have target : ((decodeOrdinalFields bits count payload).map evaluate)[index]! =
      evaluate ((payload >>> (index*bits)) % (2^bits)) :=
    getElem!_map_decodeOrdinalFields evaluate bits count payload index inside
  rw [getElem!_pos ((decodeOrdinalFields bits count payload).map evaluate) index rightBound, Nat.mul_comm index bits] at target
  change (ordinalEncodedRow width fields blocks)[index] =
      ((decodeOrdinalFields bits count payload).map evaluate)[index]
  rw [target]
  simp only [ordinalEncodedRow, List.getElem_map, List.getElem_range]
  conv_lhs => rw [show ordinalEncodedKeyAt width fields blocks blocks index =
      ordinalEncodedKeyAt width fields (blocks-1+1) blocks index from
        congrArg (fun fuel => ordinalEncodedKeyAt width fields fuel blocks index) step]
  simp [ordinalEncodedKeyAt, data, Nat.not_le.mpr positive, Nat.not_le.mpr inside, evaluate]

def ordinalEncodedRows (width : Nat) (fields : Array (Nat × Nat × Nat)) :
    Array (Array Nat) :=
  fields.mapIdx fun blocks _ => (ordinalEncodedRow width fields blocks).toArray

theorem ordinalEncodedRows_entry (width : Nat) (fields : Array (Nat × Nat × Nat)) (blocks : Nat) :
    (ordinalEncodedRows width fields)[blocks]! = (ordinalEncodedRow width fields blocks).toArray := by
  by_cases inside : blocks < fields.size
  · simp only [ordinalEncodedRows, getElem!_def, Array.getElem?_mapIdx,
      getElem?_pos fields blocks inside, Option.map_some]
  · have outside : ¬ blocks < (ordinalEncodedRows width fields).size := by
      simpa [ordinalEncodedRows] using inside
    have empty : fields[blocks]! = (0, 0, 0) := by
      rw [getElem!_neg fields blocks inside]
      rfl
    rw [getElem!_neg (ordinalEncodedRows width fields) blocks outside]
    simp [ordinalEncodedRow, ordinalEncodedRowSize, empty]
    rfl

theorem ordinalEncodedRow_getElem! (width : Nat) (fields : Array (Nat × Nat × Nat))
    (blocks index : Nat) :
    (ordinalEncodedRow width fields blocks)[index]! =
      ordinalEncodedKeyAt width fields blocks blocks index := by
  by_cases inside : index < ordinalEncodedRowSize fields blocks
  · simp [ordinalEncodedRow, inside]
  · have outside : ¬ index < (ordinalEncodedRow width fields blocks).length := by
      simpa [ordinalEncodedRow] using inside
    rw [getElem!_neg (ordinalEncodedRow width fields blocks) index outside]
    cases blocks with
    | zero => rfl
    | succ blocks =>
      have unbounded : (fields[blocks+1]!).1 ≤ index := Nat.le_of_not_lt inside
      simp [ordinalEncodedKeyAt, unbounded]

theorem packedJoinAtOrdinalWith_encodedRows (width blocks fuel ordinal : Nat)
    (fields : Array (Nat × Nat × Nat)) (enough : blocks ≤ fuel+1) :
    packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
        (ordinalEncodedKeyAt width fields fuel) ordinal =
      packedJoinAtOrdinal width blocks (ordinalEncodedRows width fields) ordinal := by
  trans packedJoinAtOrdinalWith width blocks (ordinalEncodedRowSize fields)
    (fun b index => ordinalEncodedKeyAt width fields b b index) ordinal
  · apply packedJoinAtOrdinalWith_key_congr
    intro b _ smaller index
    exact ordinalEncodedKeyAt_fuel_irrelevant width fields b fuel b (by omega) (by omega) index
  · apply packedJoinAtOrdinalWith_eq
    · intro b
      simp [ordinalEncodedRows_entry, ordinalEncodedRow]
    · intro b index
      rw [ordinalEncodedRows_entry, List.getElem!_toArray, ordinalEncodedRow_getElem!]

/-- Match each generated key to a supplied row position. Checks can be divided
into chunks because each key has its own witness. -/
def checkJoinCoverage (row : Array Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | key :: keys, index :: indices =>
    (row[index]? == some key) && checkJoinCoverage row keys indices
  | _, _ => false

theorem checkJoinCoverage_subset (row : Array Nat) (keys indices : List Nat)
    (checked : checkJoinCoverage row keys indices = true) : keys ⊆ row.toList := by
  induction keys generalizing indices with
  | nil => simp
  | cons key keys ih =>
    cases indices with
    | nil => simp [checkJoinCoverage] at checked
    | cons index indices =>
      simp only [checkJoinCoverage, Bool.and_eq_true, beq_iff_eq] at checked
      intro entry member
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · by_cases valid : index < row.size
        · rw [getElem?_pos row index valid, Option.some.injEq] at checked
          exact checked.1 ▸ Array.getElem_mem_toList valid
        · simp [getElem?_neg row index valid] at checked
      · exact ih indices checked.2 member

/-- Verify that the two ordinals in each pair yield the same key. -/
def checkDuplicateJoinOrdinals (join : Nat → Nat) (duplicates : List (Nat × Nat)) : Bool :=
  duplicates.all fun (ordinal, representative) => join ordinal == join representative

theorem checkDuplicateJoinOrdinals_flatten (join : Nat → Nat)
    (chunks : List (List (Nat × Nat)))
    (checked : ∀ chunk ∈ chunks, checkDuplicateJoinOrdinals join chunk = true) :
    checkDuplicateJoinOrdinals join chunks.flatten = true := by
  simp only [checkDuplicateJoinOrdinals, List.all_flatten, List.all_eq_true] at *
  intro chunk member
  exact checked chunk member

theorem duplicateJoinOrdinal_eq (join : Nat → Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    {ordinal representative : Nat} (member : (ordinal, representative) ∈ duplicates) :
    join ordinal = join representative :=
  beq_iff_eq.mp (List.all_eq_true.mp checked (ordinal, representative) member)

/-- A checked duplicate inherits membership from the chosen representative. -/
theorem duplicateJoinOrdinal_mem (join : Nat → Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    {ordinal representative : Nat} (member : (ordinal, representative) ∈ duplicates)
    {row : List Nat} (covered : join representative ∈ row) : join ordinal ∈ row :=
  duplicateJoinOrdinal_eq join duplicates checked member ▸ covered

/-- Project the duplicate pairs carrying the selected width bit. -/
def duplicateJoinPairsFor (widthBit : Nat) (tagged : List (Nat × (Nat × Nat))) :
    List (Nat × Nat) :=
  tagged.filterMap fun (mask, pair) => if mask.testBit widthBit then some pair else none

/-- Check a shared stream, evaluating each pair at the widths indicated by its two bits. -/
def checkTaggedDuplicateJoins (first second : Nat → Nat)
    (tagged : List (Nat × (Nat × Nat))) : Bool :=
  tagged.all fun (mask, ordinal, representative) =>
    (!mask.testBit 0 || first ordinal == first representative) &&
    (!mask.testBit 1 || second ordinal == second representative)

theorem checkTaggedDuplicateJoins_project (first second : Nat → Nat)
    (tagged : List (Nat × (Nat × Nat)))
    (checked : checkTaggedDuplicateJoins first second tagged = true) :
    checkDuplicateJoinOrdinals first (duplicateJoinPairsFor 0 tagged) = true ∧
      checkDuplicateJoinOrdinals second (duplicateJoinPairsFor 1 tagged) = true := by
  unfold checkTaggedDuplicateJoins at checked
  have follows (bit : Nat) (join : Nat → Nat)
      (holds : ∀ mask ordinal target, (mask, ordinal, target) ∈ tagged →
        mask.testBit bit = true → (join ordinal == join target) = true) :
      checkDuplicateJoinOrdinals join (duplicateJoinPairsFor bit tagged) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨ordinal, target⟩ member
    obtain ⟨⟨mask, pair⟩, entry, selected⟩ := List.mem_filterMap.mp member
    change (if mask.testBit bit then some pair else none) = some (ordinal, target) at selected
    by_cases chosen : mask.testBit bit = true
    · simp only [chosen, if_true, Option.some.injEq] at selected
      subst pair
      exact holds mask ordinal target entry chosen
    · simp [chosen] at selected
  constructor
  · apply follows 0 first
    intro mask ordinal target member chosen
    have both := List.all_eq_true.mp checked _ member
    simp only [Bool.and_eq_true] at both
    simpa [chosen] using both.1
  · apply follows 1 second
    intro mask ordinal target member chosen
    have both := List.all_eq_true.mp checked _ member
    simp only [Bool.and_eq_true] at both
    simpa [chosen] using both.2

/-- A row of representative keys covers a range of joins if every ordinal is
a representative or a checked duplicate whose target is a representative. -/
theorem joinOrdinalRange_subset (join : Nat → Nat) (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    (partition : List.range count ⊆ representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives) :
    (List.range count).map join ⊆ representatives.map join := by
  intro key member
  obtain ⟨ordinal, inRange, rfl⟩ := List.mem_map.mp member
  rcases List.mem_append.mp (partition inRange) with chosen | duplicate
  · exact List.mem_map_of_mem chosen
  · obtain ⟨⟨source, target⟩, pair, same⟩ := List.mem_map.mp duplicate
    change source = ordinal at same
    subst source
    exact duplicateJoinOrdinal_mem join duplicates checked pair
      (List.mem_map_of_mem (targets (List.mem_map_of_mem pair)))

theorem mem_joinOrdinalRange_iff (join : Nat → Nat) (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (checked : checkDuplicateJoinOrdinals join duplicates = true)
    (partition : List.range count ⊆ representatives ++ duplicates.map Prod.fst)
    (targets : duplicates.map Prod.snd ⊆ representatives)
    (bounded : representatives ⊆ List.range count) (key : Nat) :
    key ∈ (List.range count).map join ↔ key ∈ representatives.map join := by
  refine ⟨fun member => joinOrdinalRange_subset join count representatives duplicates checked partition targets member, ?_⟩
  intro member
  obtain ⟨ordinal, selected, rfl⟩ := List.mem_map.mp member
  exact List.mem_map_of_mem (bounded selected)

/-- Set exactly the bits indexed by the supplied ordinals. -/
def joinOrdinalMask : List Nat → Nat
  | [] => 0
  | ordinal :: rest => 2^ordinal ||| joinOrdinalMask rest

theorem testBit_joinOrdinalMask (ordinals : List Nat) (ordinal : Nat) :
    (joinOrdinalMask ordinals).testBit ordinal = true ↔ ordinal ∈ ordinals := by
  induction ordinals with
  | nil => simp [joinOrdinalMask]
  | cons head tail ih =>
    simp only [joinOrdinalMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

/-- A bitmap records exactly the source ordinals when every set bit
is paired with a target. -/
theorem joinOrdinalMask_zip_sources (count mask : Nat) (targets : List Nat)
    (bounded : mask < 2^count)
    (enough : ((List.range count).filter mask.testBit).length ≤ targets.length) :
    joinOrdinalMask ((((List.range count).filter mask.testBit).zip targets).map Prod.fst) = mask := by
  rw [List.map_fst_zip enough]
  apply Nat.eq_of_testBit_eq
  intro ordinal
  apply Bool.eq_iff_iff.mpr
  simp only [testBit_joinOrdinalMask, List.mem_filter, List.mem_range]
  refine ⟨And.right, fun selected => ⟨?_, selected⟩⟩
  by_contra! outside
  have small : mask < 2^ordinal := bounded.trans_le (Nat.pow_le_pow_right (by decide) outside)
  rw [Nat.testBit_lt_two_pow small] at selected
  contradiction

/-- Bitmap equality certifies the ordinal partition and checks duplicate targets. -/
theorem joinOrdinalPartition_of_masks (count : Nat)
    (representatives : List Nat) (duplicates : List (Nat × Nat))
    (complete : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.fst)) =
      2^count - 1)
    (closed : (joinOrdinalMask representatives ||| joinOrdinalMask (duplicates.map Prod.snd)) =
      joinOrdinalMask representatives) :
    (List.range count ⊆ representatives ++ duplicates.map Prod.fst) ∧
    (duplicates.map Prod.snd ⊆ representatives) ∧
    (representatives ⊆ List.range count) := by
  have allOrdinals (ordinal : Nat) :
      ordinal ∈ representatives ∨ ordinal ∈ duplicates.map Prod.fst ↔ ordinal < count := by
    have bits := congrArg (fun mask => Nat.testBit mask ordinal) complete
    simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one] at bits
    rw [← testBit_joinOrdinalMask, ← testBit_joinOrdinalMask (duplicates.map Prod.fst),
      ← Bool.or_eq_true, bits, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro ordinal member
    exact List.mem_append.mpr ((allOrdinals ordinal).mpr (List.mem_range.mp member))
  · intro ordinal member
    have bits := congrArg (fun mask => Nat.testBit mask ordinal) closed
    simp only [Nat.testBit_or, (testBit_joinOrdinalMask _ _).mpr member,
      Bool.or_true] at bits
    exact (testBit_joinOrdinalMask _ _).mp bits.symm
  · intro ordinal member
    exact List.mem_range.mpr ((allOrdinals ordinal).mp (Or.inl member))

theorem checkDuplicateJoinOrdinals_of_batches (join : Nat → Nat)
    (duplicates : List (Nat × Nat)) (size : Nat) (positive : 0 < size)
    (checked : ∀ k, k * size < duplicates.length →
      checkDuplicateJoinOrdinals join ((duplicates.drop (k * size)).take size) = true) :
    checkDuplicateJoinOrdinals join duplicates = true := by
  apply List.all_eq_true.mpr
  intro pair member
  obtain ⟨index, bounded, same⟩ := List.mem_iff_getElem.mp member
  have split := Nat.mod_add_div index size
  have start : index / size * size < duplicates.length := by
    rw [Nat.mul_comm]
    omega
  have inside : index % size < ((duplicates.drop (index / size * size)).take size).length := by
    rw [List.length_take, List.length_drop, Nat.lt_min, Nat.mul_comm]
    exact ⟨Nat.mod_lt _ positive, by omega⟩
  have inBatch : pair ∈ (duplicates.drop (index / size * size)).take size := by
    apply List.mem_iff_getElem.mpr
    refine ⟨index % size, inside, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have position : index / size * size + index % size = index := by
      rw [Nat.mul_comm]
      omega
    simpa only [position] using same
  exact List.all_eq_true.mp (checked _ start) pair inBatch

theorem map_eq_of_joinOrdinal_slices (join : Nat → Nat) (ordinals keys : List Nat)
    (size : Nat) (positive : 0 < size) (sameLength : ordinals.length = keys.length)
    (checked : ∀ k, k * size < ordinals.length →
      (((ordinals.drop (k * size)).take size).map join) =
        (keys.drop (k * size)).take size) :
    ordinals.map join = keys := by
  apply List.ext_getElem (by simpa using sameLength)
  intro index leftBound rightBound
  have bounded : index < ordinals.length := by simpa using leftBound
  have split := Nat.mod_add_div index size
  let offset := index / size * size
  let position := index % size
  have location : offset + position = index := by
    dsimp [offset, position]
    rw [Nat.mul_comm]
    omega
  have start : offset < ordinals.length := by omega
  have insideLeft : position < (((ordinals.drop offset).take size).map join).length := by
    simp only [List.length_map, List.length_take, List.length_drop, Nat.lt_min]
    exact ⟨Nat.mod_lt _ positive, by omega⟩
  have insideRight : position < ((keys.drop offset).take size).length := by
    simp only [List.length_take, List.length_drop, Nat.lt_min]
    exact ⟨Nat.mod_lt _ positive, by omega⟩
  have equal := checked (index / size) start
  have atPosition := congrArg (fun seq : List Nat => seq[position]?) equal
  change (((ordinals.drop offset).take size).map join)[position]? =
    ((keys.drop offset).take size)[position]? at atPosition
  rw [getElem?_pos (((ordinals.drop offset).take size).map join) position insideLeft,
    getElem?_pos ((keys.drop offset).take size) position insideRight, Option.some.injEq] at atPosition
  simpa only [List.getElem_map, List.getElem_take, List.getElem_drop, location] using atPosition

/-- A one-entry overlap between checked slices covers every adjacent pair. -/
theorem nodup_joinOrdinal_keys_of_chain_slices (join : Nat → Nat) (ordinals : List Nat)
    (size : Nat) (positive : 0 < size)
    (checked : ∀ k, k * size < ordinals.length →
      (((ordinals.drop (k * size)).take (size+1)).map join).IsChain (· < ·)) :
    (ordinals.map join).Nodup := by
  apply List.Pairwise.nodup (r := (· < ·))
  apply List.isChain_iff_pairwise.mp
  apply List.isChain_iff_getElem.mpr
  intro index nextBound
  have bounded : index + 1 < ordinals.length := by simpa using nextBound
  have split := Nat.mod_add_div index size
  let offset := index / size * size
  let position := index % size
  have location : offset + position = index := by
    dsimp [offset, position]
    rw [Nat.mul_comm]
    omega
  have start : offset < ordinals.length := by omega
  have inside : position + 1 < (((ordinals.drop offset).take (size+1)).map join).length := by
    simp only [List.length_map, List.length_take, List.length_drop, Nat.lt_min]
    exact ⟨by have hp := Nat.mod_lt index positive; omega, by omega⟩
  have comparison := List.isChain_iff_getElem.mp (checked (index / size) start) position inside
  let slice := ((ordinals.drop offset).take (size+1)).map join
  have insideFirst : position < slice.length := Nat.lt_trans (Nat.lt_succ_self _) inside
  change slice[position]'insideFirst < slice[position+1]'inside at comparison
  simpa only [slice, List.getElem_map, List.getElem_take, List.getElem_drop,
    ← Nat.add_assoc offset position 1, location] using comparison

/-- Reverse the order of the packed digits so numeric comparison starts
with the first label in the word. -/
def packedLexKey (length key : Nat) : Nat :=
  let rec reverse : Nat → Nat → Nat → Nat
    | 0, _, reversed => reversed
    | remaining + 1, value, reversed =>
      reverse remaining (value >>> 4) (16 * reversed + value % 16)
  reverse length key 0

/-- Distinct comparison keys certify distinct original keys. -/
theorem nodup_joinOrdinal_keys_of_lex_slices (length : Nat) (join : Nat → Nat)
    (ordinals : List Nat) (size : Nat) (positive : 0 < size)
    (checked : ∀ k, k * size < ordinals.length →
      (((ordinals.drop (k * size)).take (size+1)).map
        (fun ordinal => packedLexKey length (join ordinal))).IsChain (· < ·)) :
    (ordinals.map join).Nodup := by
  apply List.Nodup.of_map (packedLexKey length)
  rw [List.map_map]
  exact nodup_joinOrdinal_keys_of_chain_slices _ ordinals size positive checked

/-- Each non-final chunk contributes all but its shared last entry. -/
def mergeOverlappingJoinChunks : List (List Nat) → List Nat
  | [] => []
  | [last] => last
  | first :: second :: rest => first.dropLast ++ mergeOverlappingJoinChunks (second :: rest)

private theorem mergeOverlappingJoinChunks_head (first : List Nat) (rest : List (List Nat))
    (longEnough : 1 < first.length) :
    (mergeOverlappingJoinChunks (first :: rest)).head? = first.head? := by
  cases rest with
  | nil => rfl
  | cons second tail =>
    cases first with
    | nil => simp at longEnough
    | cons head firstTail =>
      cases firstTail with
      | nil => simp at longEnough
      | cons next more => rfl

/-- Merge increasing representative chunks after checking that their
overlapping entries agree. -/
theorem chain_mergeOverlappingJoinChunks (key : Nat → Nat) (chunks : List (List Nat))
    (sizes : ∀ chunk ∈ chunks, 1 < chunk.length)
    (each : ∀ chunk ∈ chunks, (chunk.map key).IsChain (· < ·))
    (overlap : chunks.IsChain (fun first next => first.getLast? = next.head?)) :
    ((mergeOverlappingJoinChunks chunks).map key).IsChain (· < ·) := by
  induction chunks with
  | nil => simp [mergeOverlappingJoinChunks]
  | cons first rest ih =>
    cases rest with
    | nil => exact each first (by simp)
    | cons second tail =>
      have firstLong := sizes first (by simp)
      have secondLong := sizes second (by simp)
      have hfirst := each first (by simp)
      have tailChain := ih
        (fun chunk member => sizes chunk (List.mem_cons_of_mem _ member))
        (fun chunk member => each chunk (List.mem_cons_of_mem _ member)) overlap.tail
      have firstExists : first ≠ [] := by
        intro empty
        simp [empty] at firstLong
      let shared := first.getLast firstExists
      have firstSplit : first.dropLast ++ [shared] = first :=
        List.dropLast_concat_getLast firstExists
      have tailHead : (mergeOverlappingJoinChunks (second :: tail)).head? = some shared := by
        rw [mergeOverlappingJoinChunks_head second tail secondLong, ← overlap.rel]
        rw [← firstSplit]
        simp
      obtain ⟨suffix, suffixEq⟩ := List.head?_eq_some_iff.mp tailHead
      rw [mergeOverlappingJoinChunks, suffixEq]
      rw [suffixEq] at tailChain
      rw [← firstSplit, List.map_append] at hfirst
      simp only [List.map_append, List.map_cons, List.map_nil] at hfirst ⊢
      simpa only [List.append_assoc, List.singleton_append] using
        hfirst.append_overlap tailChain (by simp)

theorem mem_mergeOverlappingJoinChunks (chunks : List (List Nat))
    (sizes : ∀ chunk ∈ chunks, 1 < chunk.length)
    (overlap : chunks.IsChain (fun first next => first.getLast? = next.head?))
    (ordinal : Nat) :
    ordinal ∈ mergeOverlappingJoinChunks chunks ↔ ordinal ∈ chunks.flatten := by
  induction chunks with
  | nil => simp [mergeOverlappingJoinChunks]
  | cons first rest ih =>
    cases rest with
    | nil => simp [mergeOverlappingJoinChunks]
    | cons second tail =>
      have firstExists : first ≠ [] := by
        have length := sizes first (by simp)
        intro empty
        simp [empty] at length
      let shared := first.getLast firstExists
      have firstSplit : first.dropLast ++ [shared] = first :=
        List.dropLast_concat_getLast firstExists
      have nextHead : second.head? = some shared := by
        rw [← overlap.rel, ← firstSplit]
        simp
      obtain ⟨suffix, suffixEq⟩ := List.head?_eq_some_iff.mp nextHead
      have sharedInRest : shared ∈ (second :: tail).flatten := by
        simp [suffixEq]
      rw [mergeOverlappingJoinChunks, List.mem_append,
        ih (fun chunk member => sizes chunk (List.mem_cons_of_mem _ member)) overlap.tail]
      conv_rhs => rw [List.flatten_cons, ← firstSplit]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro (early | later)
        · exact Or.inl (Or.inl early)
        · exact Or.inr later
      · rintro ((early | rfl) | later)
        · exact Or.inl early
        · exact Or.inr sharedInRest
        · exact Or.inr later

theorem joinOrdinalMask_mergeOverlappingJoinChunks (chunks : List (List Nat))
    (sizes : ∀ chunk ∈ chunks, 1 < chunk.length)
    (overlap : chunks.IsChain (fun first next => first.getLast? = next.head?)) :
    joinOrdinalMask (mergeOverlappingJoinChunks chunks) = joinOrdinalMask chunks.flatten := by
  apply Nat.eq_of_testBit_eq
  intro ordinal
  apply Bool.eq_iff_iff.mpr
  simpa only [testBit_joinOrdinalMask] using mem_mergeOverlappingJoinChunks chunks sizes overlap ordinal

theorem joinOrdinalMask_append (left right : List Nat) :
    joinOrdinalMask (left ++ right) = joinOrdinalMask left ||| joinOrdinalMask right := by
  induction left with
  | nil => simp [joinOrdinalMask]
  | cons head tail ih => simp [joinOrdinalMask, ih, Nat.or_assoc]

theorem joinOrdinalMask_flatten (chunks : List (List Nat)) :
    joinOrdinalMask chunks.flatten =
      chunks.foldr (fun chunk mask => joinOrdinalMask chunk ||| mask) 0 := by
  induction chunks with
  | nil => rfl
  | cons head tail ih => rw [List.flatten_cons, joinOrdinalMask_append, ih, List.foldr_cons]

end A394819
