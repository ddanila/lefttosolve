import Sieve

/-! A bound depending only on the number of forbidden primes. -/
namespace DigitSieve

private theorem escape {α : Type} (S : Finset α) (m : ℕ) (lt : S.card < m)
    (bad : ℕ → α → Prop)
    (unique : ∀ i < m, ∀ j < m, ∀ p ∈ S, bad i p → bad j p → i = j) :
    ∃ i < m, ∀ p ∈ S, ¬bad i p := by
  classical
  by_contra! h
  have hh (i : ℕ) : ∃ p, i < m → p ∈ S ∧ bad i p := by
    by_cases hi : i < m
    · obtain ⟨p,hp,b⟩ := h i hi
      exact ⟨p,fun _ => ⟨hp,b⟩⟩
    exact ⟨(h 0 (by omega)).choose,fun hi' => False.elim (hi hi')⟩
  choose f hf using hh
  have maps : Set.MapsTo f ↑(Finset.range m) ↑S := fun i hi => (hf i (Finset.mem_range.mp hi)).1
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using lt : S.card < (Finset.range m).card) maps
  have ti := Finset.mem_range.mp hi
  have tj := Finset.mem_range.mp hj
  exact ne (unique i ti j tj _ (hf i ti).1 (hf i ti).2 (e.symm ▸ (hf j tj).2))

private theorem pair (x B d : ℕ) (hd : 0 < d) (hb : d < B) :
    ∃ l : List ℕ, ((x+d) :: x :: l).Perm (List.range' x B) := by
  let a := List.range' (x+1) (d-1)
  let b := List.range' (x+d+1) (B-d-1)
  have he : List.range' x B = x :: (a ++ (x+d)::b) := by
    rw [show B = (B-1)+1 by omega,List.range'_succ]
    have h := List.range'_append (s:=x+1) (step:=1) (m:=d-1) (n:=B-d)
    rw [one_mul,show x+1+(d-1)=x+d by omega,show d-1+(B-d)=B-1 by omega,
      show B-d = B-d-1+1 by omega, List.range'_succ (s:=x+d)] at h
    exact congrArg (List.cons x) h.symm
  rw [he]
  exact ⟨a++b,(List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons x)⟩

private theorem swaps (n M B m : ℕ) (S : Finset ℕ)
    (hn : 1 < n) (hm : 0 < M) (wide : m*M < B)
    (ok : ∀ p ∈ S, m ≤ p ∧ p.Coprime n)
    (i x : ℕ) (size : S.card*(i-1) < m) :
    ∃ (l : List ℕ) (f : ℕ → ℕ), l.Perm (List.range' x (i*B)) ∧
      (∀ j < i, ∃ v, List.Perm v l ∧
        Nat.ofDigits n v = Nat.ofDigits n l + M*(n-1)*f j) ∧
      (∀ j < i, ∀ k < i, ∀ p ∈ S, f j ≡ f k [MOD p] → j = k) := by
  induction i generalizing x with
  | zero => exact ⟨[],fun _ => 0,by simp,by simp,by simp⟩
  | succ i ih =>
    rw [Nat.succ_sub_one] at size
    obtain ⟨l,f,perm,flip,inj⟩ := ih (x+B) ((Nat.mul_le_mul_left _ (Nat.sub_le i 1)).trans_lt size)
    obtain ⟨t,ht,free⟩ := escape (S ×ˢ Finset.range i) m
      (by rw [Finset.card_product,Finset.card_range]; omega)
      (fun t z => t+1 ≡ n^B*f z.2 [MOD z.1]) (by
        intro u hu v hv z hz a b
        have h := (ok _ (Finset.mem_product.mp hz).1).1
        exact ((a.trans b.symm).add_right_cancel' 1).eq_of_lt_of_lt (by omega) (by omega))
    let d := (t+1)*M
    obtain ⟨r,hr⟩ := pair x B d (by unfold d; positivity)
      ((Nat.mul_le_mul_right M ht).trans_lt wide)
    let L := (x+d)::x::r
    have len : L.length = B := hr.length_eq.trans List.length_range'
    have hsplit : List.range' x ((i+1)*B) = List.range' x B ++ List.range' (x+B) (i*B) := by
      rw [Nat.succ_mul,add_comm,← List.range'_append (s:=x) (step:=1)]
      simp
    refine ⟨L++l,fun j => if j = i then t+1 else n^B*f j,?_,?_,?_⟩
    · rw [hsplit]; exact hr.append perm
    · intro j hj
      dsimp only
      split
      · refine ⟨(x::(x+d)::r)++l,(List.Perm.swap _ _ _).append_right l,?_⟩
        simp only [L,List.cons_append,Nat.ofDigits_cons]
        unfold d
        have h : n = n-1+1 := by omega
        generalize n-1 = k at *
        rw [h]; ring
      · obtain ⟨v,pv,hv⟩ := flip j (by omega)
        refine ⟨L++v,pv.append_left _,?_⟩
        rw [Nat.ofDigits_append,Nat.ofDigits_append,len,hv]
        ring
    · intro j hj k hk p hp eq
      dsimp only at eq
      split at eq <;> split at eq
      · omega
      · exact False.elim (free (p,k) (Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr (by omega)⟩) eq)
      · exact False.elim (free (p,j) (Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr (by omega)⟩) eq.symm)
      · exact inj j (by omega) k (by omega) p hp
          (Nat.ModEq.cancel_left_of_coprime (((ok p hp).2.pow_right B).gcd_eq_one) eq)

private theorem lastDigit (k m M : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (card : (S.filter (fun p => ¬p ∣ M)).card ≤ k) (hm : k+1 ≤ m)
    (big : ∀ p ∈ S, ¬p ∣ M → m ≤ p) :
    ∃ D, 4*M+1 ≤ D ∧ D < (k+4)*M+2 ∧ M.Coprime D ∧ ∀ p ∈ S, ¬p ∣ D := by
  let T := S.filter (fun p => ¬p ∣ M)
  obtain ⟨i,hi,free⟩ := escape T (k+1)
    (Nat.lt_succ_of_le card)
    (fun i p => p ∣ (i+4)*M+1) (by
      intro i hi j hj p hp a b
      obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hp
      have h : (i+4)*M+1 ≡ (j+4)*M+1 [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
      have c : p.Coprime M := (pr p mem).coprime_iff_not_dvd.mpr gt
      have := big p mem gt
      have eq := Nat.ModEq.cancel_right_of_coprime c.gcd_eq_one (h.add_right_cancel' 1)
      exact (eq.add_right_cancel' 4).eq_of_lt_of_lt (by omega) (by omega))
  have unit : M.Coprime ((i+4)*M+1) := by
    apply Nat.coprime_of_dvd
    intro p hp h d
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h (i+4))).mpr d)
  refine ⟨_,Nat.add_le_add_right (Nat.mul_le_mul_right M (by omega : 4 ≤ i+4)) 1,
    by have := Nat.mul_le_mul_right M (by omega : i+4 ≤ k+4); omega,unit,?_⟩
  intro p hp
  by_cases pd : p ∣ M
  · exact (pr p hp).coprime_iff_not_dvd.mp (unit.of_dvd_left pd)
  exact free p (Finset.mem_filter.mpr ⟨hp,pd⟩)

def baseBound (k : ℕ) : ℕ := 14 * k.factorial^2

private theorem strip (k : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime)
    (card : S.card ≤ k) :
    ∃ h M : ℕ, 0 < M ∧ M * h.factorial^2 ≤ k.factorial^2 ∧
      (S.filter (fun p => ¬p ∣ M)).card ≤ h ∧
      ∀ p ∈ S, ¬p ∣ M → h*h+1 ≤ p := by
  induction k generalizing S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨0,1,by simp [this]⟩
  | succ k ih =>
    by_cases large : ∀ p ∈ S, (k+1)*(k+1)+1 ≤ p
    · exact ⟨k+1,1,by decide,by simp,(Finset.card_filter_le _ _).trans card,
        fun p hp _ => large p hp⟩
    push Not at large
    obtain ⟨q,hq,small⟩ := large
    obtain ⟨h,M,pos,cost,ct,big⟩ := ih (S.erase q)
      (fun p hp => pr p (Finset.mem_of_mem_erase hp)) (by rw [Finset.card_erase_of_mem hq]; omega)
    have mem (p : ℕ) (hp : p ∈ S) (nd : ¬p ∣ q*M) : p ∈ S.erase q ∧ ¬p ∣ M :=
      ⟨Finset.mem_erase.mpr ⟨fun e => nd (e ▸ dvd_mul_right q M),hp⟩,
       fun d => nd (dvd_mul_of_dvd_right d q)⟩
    refine ⟨h,q*M,Nat.mul_pos (pr q hq).pos pos,?_,?_,?_⟩
    · rw [mul_assoc,Nat.factorial_succ,mul_pow,sq (k+1)]
      exact Nat.mul_le_mul (by omega) cost
    · apply le_trans _ ct
      apply Finset.card_le_card
      intro p hp
      exact Finset.mem_filter.mpr (mem p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
    · intro p hp nd
      exact big p (mem p hp nd).1 (mem p hp nd).2

private theorem budget (h M : ℕ) (pos : 0 < M) :
    (h+4)*M+2+(h+1)*((h*h+1)*M+1)+1 ≤ 14 * (M*h.factorial^2) := by
  let C (i : ℕ) := i+7+(i+1)*(i*i+2)
  have hc : C h ≤ 14*h.factorial^2 := by
    induction h with
    | zero => decide
    | succ h ih =>
      cases h with
      | zero => decide
      | succ j =>
        rw [Nat.factorial_succ,mul_pow,mul_left_comm]
        apply le_trans _ (Nat.mul_le_mul_left _ ih)
        unfold C
        nlinarith [Nat.zero_le (j^5),Nat.zero_le (j^4),Nat.zero_le (j^3)]
  rw [mul_left_comm]
  apply le_trans _ (Nat.mul_le_mul_left M hc)
  unfold C
  nlinarith

private theorem arrangeUniform (k M n r : ℕ) (S : Finset ℕ)
    (pr : ∀ p ∈ S, p.Prime) (hm : 0 < M)
    (card : (S.filter (fun p => ¬p ∣ M)).card ≤ k)
    (big : ∀ p ∈ S, ¬p ∣ M → k*k+1 ≤ p)
    (bound : (k+4)*M+2+(k+1)*((k*k+1)*M+1)+1 ≤ n)
    (hr : r ≤ 3) (top : List ℕ)
    (sum : ((List.range' r (n-1-r)).sum + top.sum).Coprime (n-1)) :
    ∃ l : List ℕ, l.Perm (List.range' r (n-1-r)) ∧ ∀ p ∈ S, ¬ p ∣ Nat.ofDigits n (l ++ top) := by
  let m := k*k+1
  let H := (k+4)*M+2
  let B := m*M+1
  let K := H+(k+1)*B
  have low : 4*M+2 ≤ H := by unfold H; rw [add_mul]; omega
  change K+1 ≤ n at bound
  have mid : H ≤ K := Nat.le_add_right _ _
  have hn : 1 < n := by omega
  obtain ⟨D,hd,dh,unit,ok⟩ := lastDigit k m M S pr card (by unfold m; nlinarith) big
  change D < H at dh
  let T := S.filter (fun p => ¬p ∣ M ∧ ¬p ∣ n ∧ ¬p ∣ n-1)
  have ct : T.card ≤ k := by
    apply le_trans _ card
    apply Finset.card_le_card
    intro p hp
    obtain ⟨a,b,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨a,b⟩
  obtain ⟨l,f,perm,flip,inj⟩ := swaps n M B m T hn hm (Nat.lt_succ_self _) (by
    intro p hp
    obtain ⟨mem,gt,pn,_⟩ := Finset.mem_filter.mp hp
    exact ⟨big p mem gt,(pr p mem).coprime_iff_not_dvd.mpr pn⟩) (k+1) H
    (Nat.lt_succ_of_le (Nat.mul_le_mul_right _ ct))
  let rest := List.range' K (n-1-K)
  have eq : List.range' r (n-1-r) =
      List.range' r (H-r) ++ (List.range' H ((k+1)*B) ++ rest) := by
    rw [cut_range (b:=H) (by omega) (by omega),
      cut_range (a:=H) (b:=K) mid (by omega),show K-H=(k+1)*B by unfold K; omega]
  rw [eq] at sum ⊢
  obtain ⟨u,pu,head,cop⟩ := arrangeTo M n r D H hm hn (by omega) dh unit
    (l ++ rest ++ top) (by
      simp only [List.sum_append,add_assoc] at sum
      simpa only [List.sum_append,add_assoc,perm.sum_eq] using sum)
  let A := Nat.ofDigits n (u ++ (l ++ rest ++ top))
  let W := n^u.length * (M*(n-1))
  have wc (p : ℕ) (hp : p ∈ T) : p.Coprime W := by
    obtain ⟨mem,gt,a,b⟩ := Finset.mem_filter.mp hp
    have pp := pr p mem
    exact Nat.coprime_mul_iff_right.mpr ⟨(pp.coprime_iff_not_dvd.mpr a).pow_right _,
      Nat.coprime_mul_iff_right.mpr ⟨pp.coprime_iff_not_dvd.mpr gt,pp.coprime_iff_not_dvd.mpr b⟩⟩
  obtain ⟨j,hj,free⟩ := escape T (k+1) (by omega) (fun j p => p ∣ A+W*f j) (by
    intro i hi j hj p hp a b
    have he : A+W*f i ≡ A+W*f j [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
    exact inj i hi j hj p hp (Nat.ModEq.cancel_left_of_coprime
      (wc p hp).gcd_eq_one (he.add_left_cancel' A)))
  obtain ⟨v,pv,hv⟩ := flip j hj
  have pv' := pu.append ((pv.trans perm).append_right rest)
  refine ⟨_,pv',?_⟩
  intro p hp d
  have pp := pr p hp
  have ident : Nat.ofDigits n (u ++ (v ++ rest) ++ top) = A+W*f j := by
    unfold A W
    simp only [List.append_assoc,Nat.ofDigits_append,hv,pv.length_eq]
    ring
  by_cases small : p ∣ M
  · rw [ident] at d
    have hM : p ∣ M := small
    have hW : p ∣ W := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hM _) _
    exact pp.coprime_iff_not_dvd.mp (cop.of_dvd_left hM)
      ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hW _)).mpr d)
  by_cases pn : p ∣ n
  · cases u with
    | nil => simp at head
    | cons x xs =>
      simp only [List.head?_cons,Option.some.injEq] at head
      subst x
      simp only [List.cons_append,Nat.ofDigits_cons] at d
      exact ok p hp ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left pn _)).mpr d)
  by_cases pm : p ∣ n-1
  · have hmod : n%p = 1 := by
      rw [show n = 1+(n-1) by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd pm]
      simp [Nat.mod_eq_of_lt pp.one_lt]
    have e := Nat.ofDigits_modEq n p (u ++ (v ++ rest) ++ top)
    rw [hmod,Nat.ofDigits_one,List.sum_append,pv'.sum_eq] at e
    exact pp.coprime_iff_not_dvd.mp (sum.symm.of_dvd_left pm) ((e.dvd_iff (dvd_refl _)).mp d)
  rw [ident] at d
  exact free p (Finset.mem_filter.mpr ⟨hp,small,pn,pm⟩) d

/-- The excluded primes can be chosen after the base. Only their number matters. -/
theorem uniform_sieve (k n : ℕ) (hn : baseBound k ≤ n)
    (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) (card : S.card ≤ k) :
    ∃ p : ℕ, (∀ q ∈ S, ¬ q ∣ p) ∧ (∀ d < n-1, d ∈ Nat.digits n p) ∧
      n-1 ∉ Nat.digits n p ∧
      (Nat.digits n p).sum = (if n%4 = 3 then 2 else 1) + (n-2)*(n-1)/2 ∧
      p < if n%4 = 3 then ((n^2+2)*n+3)*n^(n-4) else (n^2+2)*n^(n-3) := by
  have large : 7 ≤ n := by
    have : 0 < k.factorial^2 := pow_pos (Nat.factorial_pos _) _
    unfold baseBound at hn
    omega
  obtain ⟨h,M,pos,cost,ct,big⟩ := strip k S pr card
  have bound := (budget h M pos).trans ((Nat.mul_le_mul_left 14 cost).trans hn)
  exact assemble n large (fun x => ∀ p ∈ S, ¬ p ∣ x)
    (fun r hr top hs => arrangeUniform h M n r S pr pos ct big bound hr top hs)

#print axioms uniform_sieve
end DigitSieve
