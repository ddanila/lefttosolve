import Mathlib

/-!
For the open inputs of https://oeis.org/A253176, no family of prime divisors with
period dividing lcm(1,...,5000) can block every exponent, even using both signs.
Statement convention from @azmiozgen, upstream statements/oeis-a253176.lean.
Modular squaring adapted from the accepted A253176 R1 reduction:
https://github.com/lefttosolve2/open-math-agents/blob/881349418a1f8355a0b3f6f2c7e4dfc652549aac/reductions/oeis-a253176.R1.lean
-/

namespace OrderCover

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def period : ℕ :=
  38575815313358315688341617482878245303101232570211140290063975370755186777571453577243784573790055344253592769980970722877758779116282339576177257093734990539188330276165894574505835459009772516738081562102367872220641121531388465790024393900930673819565237370342821731109740742855321066308038991245743804469396451416488511861313139671610998554332330221892089732875686233987668146798625012806699072618807626417931006694278495713054655259304013226896247173023370021414485718144495329516466143650377997150870661414792036474320322293492996652816891416241262323199907879007723834934600211171905367306988385755856202613575569100177676100643550730690139710457061209848573095008586036157646073959943672638202279970898199699836260218753456555040061427548558114739293144258835738770928291491362396163505943166942649510698849822292470903047594134437801137074452262606106034075361113985884410097004918207187179258702549058014406699067610758209027176061034032668851637514096307387022341327209953246801807564417954985935884288037335838710343813846767478459836168167354245906260315638058572654832329953241060503403143075810468566533288093555714695704528582087762934871363246020410026016474959444493830564384022345718024568512745917590255845394406891837473007373032624084908887297396423083692842166991405459462600657098870142090294496569722651531792770560363917363702542797564917431220181275290502454394110729688273389527448317515268554928740217786790025172355724831015416034049942792941750019807285034371214916722897112502313869431349041060026086784559987746355005734737802322350529456971366648589335726424016997747803031803868842760440246926183824325917362604439449248211612017269772201312824171901161405460152026334741914323692664622679146896295967366019238679358553980691265367209420355994061541004448763141504599438997819460139541548012445522392689560755566735772448665641988018885433150580809664993226806459991665785754265964186732446072228054815502643844039599953541356902225363906050969443995630478831752949343074978497250983224127779272777291925031382354509782807276065336052056608781021033135098476177102280987997705744930784396277617184018806777036629664236505484465395200000

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

def product (n k : ℕ) := (3*n*2^k + 1) * (3*n*2^k - 1)

def check (n k : ℕ) : Prop :=
  let d := product n k
  Nat.gcd d (modPower 2 period d - 1) = 1

instance (n k : ℕ) : Decidable (check n k) := by unfold check; infer_instance

theorem short_dvd {j : ℕ} (hj : 0 < j) (hj' : j ≤ 5000) : j ∣ period := by
  have all : ∀ i : Fin 5000, i.val + 1 ∣ period := by decide +kernel
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact all ⟨i, by omega⟩

theorem starts (n : ℕ) (hn : n ∈ [37,41,51,53,57,61,63,73,74,75]) :
    ∃ k : ℕ, 0 < k ∧ check n k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2027, by decide, by decide +kernel⟩
  · exact ⟨92, by decide, by decide +kernel⟩
  · exact ⟨88, by decide, by decide +kernel⟩
  · exact ⟨235, by decide, by decide +kernel⟩
  · exact ⟨369, by decide, by decide +kernel⟩
  · exact ⟨52, by decide, by decide +kernel⟩
  · exact ⟨305, by decide, by decide +kernel⟩
  · exact ⟨457, by decide, by decide +kernel⟩
  · exact ⟨2026, by decide, by decide +kernel⟩
  · exact ⟨463, by decide, by decide +kernel⟩

theorem avoid {n k : ℕ} (hn : 0 < n) (h : check n k)
    (t p : ℕ) (hp : 1 < p) (hpow : 2 ^ period ≡ 1 [MOD p]) :
    ¬ p ∣ product n (k + period * t) := by
  intro hd
  have hmod : 3*n*2^(k+period*t) ≡ 3*n*2^k [MOD p] := by
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using ((hpow.pow t).mul_left (2^k)).mul_left (3*n)
  have hc : product n (k+period*t) ≡ product n k [MOD p] :=
    (hmod.add_right 1).mul (hmod.sub (by exact Nat.succ_le_of_lt (by positivity)) (by exact Nat.succ_le_of_lt (by positivity)) (Nat.ModEq.refl 1))
  have hd' := (hc.dvd_iff (dvd_refl p)).mp hd
  have em : modPower 2 period (product n k) ≡ 2 ^ period [MOD product n k] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [cast_modPower, Nat.cast_pow]
  have e := (em.of_dvd hd').trans hpow
  have hdiv : p ∣ modPower 2 period (product n k) - 1 := by
    by_cases hz : modPower 2 period (product n k) = 0
    · simp [hz]
    have hs := e.sub (Nat.one_le_iff_ne_zero.mpr hz) (le_refl 1) (Nat.ModEq.refl 1)
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hs)
  have h1 := Nat.dvd_gcd hd' hdiv
  unfold check at h
  rw [h] at h1
  exact hp.not_ge (Nat.le_of_dvd (by decide) h1)

theorem previous_period : 73513440 ∣ period := by decide +kernel

/-- Arbitrarily large exponents survive even when divisors of unrestricted size
may be used, provided that two raised to the certified period is one modulo each. -/
theorem unbounded_survivors (n : ℕ) (hn : n ∈ [37,41,51,53,57,61,63,73,74,75])
    (B : ℕ) : ∃ e : ℕ, B < e ∧ ∀ p : ℕ, 1 < p → 2 ^ period ≡ 1 [MOD p] →
      ¬ (p ∣ 3*n*2^e+1 ∨ p ∣ 3*n*2^e-1) := by
  obtain ⟨k, hk, hc⟩ := starts n hn
  have pos : 0 < n := by simp at hn; omega
  have hB : B ≤ period * B := Nat.le_mul_of_pos_left B (by decide)
  refine ⟨k+period*B, by omega, ?_⟩
  intro p hp he
  rintro (ha|hb)
  · exact avoid pos hc B p hp he (dvd_mul_of_dvd_left ha _)
  · exact avoid pos hc B p hp he (dvd_mul_of_dvd_right hb _)

/-- The same progression avoids every divisor with any short period, on both signs. -/
theorem no_short_cover (n : ℕ) (hn : n ∈ [37,41,51,53,57,61,63,73,74,75]) :
    ∃ k : ℕ, 0 < k ∧ ∀ t p j : ℕ, 1 < p → 0 < j → j ≤ 5000 →
      2 ^ j ≡ 1 [MOD p] →
      ¬ (p ∣ 3*n*2^(k+period*t)+1 ∨ p ∣ 3*n*2^(k+period*t)-1) := by
  obtain ⟨k, hk, hc⟩ := starts n hn
  have pos : 0 < n := by simp at hn; omega
  refine ⟨k, hk, ?_⟩
  intro t p j hp hj hu he
  have hpow : 2 ^ period ≡ 1 [MOD p] := by
    obtain ⟨b, hb⟩ := short_dvd hj hu
    rw [hb, pow_mul]
    simpa using he.pow b
  rintro (ha|hb)
  · exact avoid pos hc t p hp hpow (dvd_mul_of_dvd_left ha _)
  · exact avoid pos hc t p hp hpow (dvd_mul_of_dvd_right hb _)

end OrderCover

#print axioms OrderCover.no_short_cover
#print axioms OrderCover.unbounded_survivors
