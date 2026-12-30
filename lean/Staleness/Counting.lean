import Staleness.PolyTime
import Staleness.Tables

/-!
# Counting cells in polynomial time

The number of cells can be exponential, so it is computed in binary: a number is a list of `W` bits,
least significant bit first, and arithmetic is modulo `2 ^ W`.
-/

namespace Staleness

/-- Value of a list of bits, least significant bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * val l

/-- Addition with a carry; the result has as many bits as the first number. -/
def addc : Bool → List Bool → List Bool → List Bool
  | _, [], _ => []
  | c, a :: as, bs =>
    ((a ^^ bs.headD false) ^^ c) ::
      addc ((a && bs.headD false) || (c && (a || bs.headD false))) as bs.tail

theorem addc_length (as : List Bool) : ∀ c bs, (addc c as bs).length = as.length := by
  induction as with
  | nil => intro c bs; rfl
  | cons a as ih => intro c bs; simp [addc, ih]

theorem modEq_of_eq {n a b : ℕ} (h : a = b) : a ≡ b [MOD n] := h ▸ rfl

theorem addc_val (as : List Bool) : ∀ c bs, bs.length = as.length →
    val (addc c as bs) ≡ val as + val bs + c.toNat [MOD 2 ^ as.length] := by
  induction as with
  | nil => intro c bs _; simpa using Nat.modEq_one
  | cons a as ih =>
    intro c bs h
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h1 := ih ((a && b) || (c && (a || b))) bs (by simpa using h)
      have h2 := (Nat.ModEq.mul_left' 2 h1).add_left ((a ^^ b) ^^ c).toNat
      rw [List.length_cons, pow_succ, Nat.mul_comm (2 ^ as.length) 2]
      simp only [addc, val, List.headD_cons, List.tail_cons]
      refine h2.trans (modEq_of_eq ?_)
      cases a <;> cases b <;> cases c <;> simp <;> ring

theorem val_lt (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons b l ih =>
    simp only [val, List.length_cons, pow_succ]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    omega

theorem val_inj : ∀ {l m : List Bool}, l.length = m.length → val l = val m → l = m := by
  intro l
  induction l with
  | nil => intro m h _; exact (List.length_eq_zero_iff.1 h.symm).symm
  | cons b l ih =>
    intro m h hv
    cases m with
    | nil => simp at h
    | cons c m =>
      simp only [val] at hv
      have h1 : b.toNat = c.toNat := by
        have := Bool.toNat_le b; have := Bool.toNat_le c; omega
      have h2 : b = c := by cases b <;> cases c <;> simp_all
      rw [h2, ih (by simpa using h) (by omega)]

/-- The list has `W` bits and represents `v` modulo `2 ^ W`. -/
def Rep (W : ℕ) (l : List Bool) (v : ℕ) : Prop := l.length = W ∧ val l ≡ v [MOD 2 ^ W]

theorem Rep.add {W l m v w} (h : Rep W l v) (h' : Rep W m w) : Rep W (addc false l m) (v + w) := by
  refine ⟨(addc_length _ _ _).trans h.1, ?_⟩
  have := addc_val l false m (h'.1.trans h.1.symm)
  rw [h.1] at this
  simpa using this.trans ((h.2.add h'.2).add_right 0)

theorem val_replicate (n : ℕ) : val (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih]

theorem Rep.zero (W : ℕ) : Rep W (List.replicate W false) 0 := ⟨by simp, by rw [val_replicate]⟩

theorem Rep.one (w : ℕ) : Rep (w + 1) (true :: List.replicate w false) 1 :=
  ⟨by simp, by simp [val, val_replicate, Nat.ModEq]⟩

/-- Multiplication by a small number. -/
def smul (W c : ℕ) (l : List Bool) : List Bool :=
  (fun s => addc false s l)^[c] (List.replicate W false)

theorem Rep.smul {W l v} (h : Rep W l v) (c : ℕ) : Rep W (smul W c l) (c * v) := by
  induction c with
  | zero => simpa [Staleness.smul] using Rep.zero W
  | succ c ih =>
    rw [Staleness.smul, Function.iterate_succ_apply', Nat.succ_mul]
    exact ih.add h

/-- The product of small numbers with `w + 1` bits. -/
def prodB (w : ℕ) (cs : List ℕ) : List Bool :=
  cs.foldr (fun c s => smul (w + 1) c s) (true :: List.replicate w false)

theorem prodB_rep (w : ℕ) (cs : List ℕ) : Rep (w + 1) (prodB w cs) cs.prod := by
  induction cs with
  | nil => exact Rep.one w
  | cons c cs ih => exact ih.smul c

/-- The sum of a list of numbers. -/
def sumB (W : ℕ) (ls : List (List Bool)) : List Bool :=
  ls.foldr (fun l s => addc false s l) (List.replicate W false)

theorem sumB_rep {W : ℕ} {α : Type*} (rs : List α) (f : α → List Bool) (g : α → ℕ)
    (h : ∀ r, Rep W (f r) (g r)) : Rep W (sumB W (rs.map f)) (rs.map g).sum := by
  induction rs with
  | nil => exact Rep.zero W
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_comm]
    exact ih.add (h r)

/-- Two bit lists of length `W` differ. -/
def neqB (W : ℕ) (l m : List Bool) : Bool := (List.range W).any fun i => l.getD i false ^^ m.getD i false

theorem neqB_iff {W l m} (hl : l.length = W) (hm : m.length = W) : neqB W l m = true ↔ l ≠ m := by
  rw [← not_iff_not, not_not, Bool.not_eq_true, neqB, List.any_eq_false]
  constructor
  · intro h
    refine List.ext_getElem (hl.trans hm.symm) fun i h1 h2 => ?_
    have := h i (by simp; omega)
    simpa [List.getD_eq_getElem?_getD, h1, h2] using this
  · rintro rfl i _; simp

/-- Removal of duplicates. -/
def nub (l : List ℕ) : List ℕ := l.foldr (fun a s => bif decide (a ∈ s) then s else a :: s) []

theorem mem_nub {l : List ℕ} {a : ℕ} : a ∈ nub l ↔ a ∈ l := by
  induction l with
  | nil => simp [nub]
  | cons b l ih =>
    have e : nub (b :: l) = bif decide (b ∈ nub l) then nub l else b :: nub l := rfl
    rw [e, List.mem_cons]
    by_cases h : b ∈ nub l
    · simp only [h, decide_true, Bool.cond_true, ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact ih.1 h
        · exact h'
    · simp [h, ih]

theorem nodup_nub (l : List ℕ) : (nub l).Nodup := by
  induction l with
  | nil => simp [nub]
  | cons b l ih =>
    have e : nub (b :: l) = bif decide (b ∈ nub l) then nub l else b :: nub l := rfl
    rw [e]
    by_cases h : b ∈ nub l <;> simp [h, ih]

/-- Number of bits: enough for the number of cells. -/
def width (n : ℕ) (C : List (List ℕ)) : ℕ := ((List.range n).flatMap fun k => side C k).length

/-- The test for a gap: the covered cells do not add up to all cells. -/
def gapB (rs : List Rule) (n : ℕ) (C : List (List ℕ)) : Bool :=
  neqB (width n C + 1)
    (sumB (width n C + 1) (rs.map fun r => prodB (width n C) ((List.range n).map fun k =>
      ((side C k).filter fun a => decide (a ∈ side r.1 k)).length)))
    (prodB (width n C) ((List.range n).map fun k => (side C k).length))

theorem prod_lt (l : List ℕ) : l.prod < 2 ^ (l.sum + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.sum_cons, Nat.add_assoc, pow_add]
    have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    exact Nat.mul_lt_mul_of_lt_of_le h1 ih.le (by positivity)

theorem gapB_iff {rs : List Rule} {n : ℕ} {C : List (List ℕ)} (hC : ∀ k, (side C k).Nodup)
    (hv : rs.Pairwise fun r s => ¬ ∃ x, matches' n r x = true ∧ matches' n s x = true) :
    gapB rs n C = true ↔
      ∃ x : ℕ → ℕ, (∀ k < n, x k ∈ side C k) ∧ ∀ r ∈ rs, matches' n r x = false := by
  rw [gap_iff hC hv]
  have h1 : Rep (width n C + 1) _ _ := sumB_rep rs (fun r => prodB (width n C)
    ((List.range n).map fun k => ((side C k).filter fun a => decide (a ∈ side r.1 k)).length))
    (covered n (side C)) fun r => prodB_rep _ _
  have h2 : Rep (width n C + 1) _ (cells n (side C)) := prodB_rep (width n C) _
  rw [gapB, neqB_iff h1.1 h2.1, not_iff_not]
  have hw : cells n (side C) < 2 ^ (width n C + 1) := by
    have := prod_lt ((List.range n).map fun k => (side C k).length)
    rwa [cells, width, List.length_flatMap]
  have hle : (rs.map (covered n (side C))).sum ≤ cells n (side C) := by
    -- the covered cells are a subset of all cells
    exact covered_sum_le hC hv
  constructor
  · intro h
    have := (h1.2.symm.trans (h ▸ h2.2) : _ ≡ _ [MOD _])
    exact Nat.ModEq.eq_of_lt_of_lt this (hle.trans_lt hw) hw
  · intro h
    refine val_inj (h1.1.trans h2.1.symm) (Nat.ModEq.eq_of_lt_of_lt ?_ (h1.1 ▸ val_lt _) (h2.1 ▸ val_lt _))
    exact h1.2.trans (h ▸ h2.2.symm)

/-! ### Polynomial time -/

namespace PolyTime

variable {α : Type} [Enc α]

theorem sz_bits (l : List Bool) : sz l ≤ 4 * l.length + 1 := by
  have := sz_list_le l 3 fun b _ => sz_bool_le b
  omega

@[fun_prop]
theorem side {f : α → List (List ℕ)} {g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => side (f a) (g a) := by
  unfold Staleness.side; fun_prop

theorem addc_foldl (as : List Bool) : ∀ (c : Bool) (bs o : List Bool),
    (as.foldl (fun (s : Bool × (List Bool × List Bool)) a =>
      ((a && s.2.1.headD false) || (s.1 && (a || s.2.1.headD false)),
        (s.2.1.tail, ((a ^^ s.2.1.headD false) ^^ s.1) :: s.2.2))) (c, (bs, o))).2.2 =
      (addc c as bs).reverse ++ o := by
  induction as with
  | nil => intro c bs o; rfl
  | cons a as ih => intro c bs o; rw [List.foldl_cons, ih]; simp [addc]

@[fun_prop]
theorem addc {f g : α → List Bool} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => addc false (f a) (g a) := by
  have hb : ∀ (as : List Bool) (c : Bool) (bs o : List Bool),
      sz (as.foldl (fun (s : Bool × (List Bool × List Bool)) a =>
        ((a && s.2.1.headD false) || (s.1 && (a || s.2.1.headD false)),
          (s.2.1.tail, ((a ^^ s.2.1.headD false) ^^ s.1) :: s.2.2))) (c, (bs, o))) ≤
      sz bs + sz o + 4 * as.length + 5 := by
    intro as
    induction as with
    | nil => intro c bs o; have := sz_bool_le c; simp only [List.foldl_nil, sz_prod]; omega
    | cons a as ih =>
      intro c bs o
      rw [List.foldl_cons]
      refine (ih _ _ _).trans ?_
      have h1 := sz_le_of_sublist (List.tail_sublist bs)
      have h2 := sz_bool_le ((a ^^ bs.headD false) ^^ c)
      simp only [sz_cons, List.length_cons]; omega
  have := foldl (f := f) (g := fun a => (false, (g a, ([] : List Bool))))
    (h := fun _ (s : Bool × (List Bool × List Bool)) a =>
      ((a && s.2.1.headD false) || (s.1 && (a || s.2.1.headD false)),
        (s.2.1.tail, ((a ^^ s.2.1.headD false) ^^ s.1) :: s.2.2))) hf (by fun_prop) (by fun_prop)
    (S := fun a => sz (g a) + 4 * sz (f a) + 6)
    ((hg.size.add ((PolySize.const 4).mul hf.size)).add (PolySize.const 6)) (by
      intro a l hl
      have h1 := hb l false (g a) []
      have h2 := hl.length_le
      have h3 := length_lt_sz (f a)
      simp only [sz_nil] at h1
      omega)
  have h2 := reverse (snd (snd this))
  convert h2 using 2 with a
  rw [addc_foldl]; simp

@[fun_prop]
theorem smul {f g : α → ℕ} {h : α → List Bool} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime h) : PolyTime fun a => smul (f a) (g a) (h a) := by
  refine iterate (h := fun a s => Staleness.addc false s (h a)) hg (by fun_prop)
    (addc (by fun_prop) (hh.comp (f := fun p : α × List Bool => p.1) (by fun_prop)))
    (S := fun a => 4 * sz (f a) + 1) (((PolySize.const 4).mul hf.size).add (PolySize.const 1)) ?_
  intro a j hj
  clear hj
  have h1 : ((fun s => Staleness.addc false s (h a))^[j] (List.replicate (f a) false)).length = f a := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', addc_length, ih]
  refine (sz_bits _).trans ?_
  rw [h1, sz_nat]; omega

theorem smul_length (W c : ℕ) (l : List Bool) : (Staleness.smul W c l).length = W := by
  induction c with
  | zero => simp [Staleness.smul]
  | succ c ih =>
    rw [Staleness.smul, Function.iterate_succ_apply', addc_length]; exact ih

@[fun_prop]
theorem prodB {f : α → ℕ} {g : α → List ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => prodB (f a) (g a) := by
  refine foldr (h := fun a c s => Staleness.smul (f a + 1) c s) hg (by fun_prop)
    (smul (succ (hf.comp (f := fun p : ℕ × (α × List Bool) => p.2.1) (by fun_prop)))
      (by fun_prop) (by fun_prop))
    (S := fun a => 4 * (sz (f a) + 1) + 1)
    (((PolySize.const 4).mul (hf.size.add (PolySize.const 1))).add (PolySize.const 1)) ?_
  intro a l _
  refine (sz_bits _).trans ?_
  have : (l.foldr (fun c s => Staleness.smul (f a + 1) c s)
      (true :: List.replicate (f a) false)).length = f a + 1 := by
    cases l with
    | nil => simp
    | cons c l => exact smul_length _ _ _
  rw [this, sz_nat]; omega

@[fun_prop]
theorem sumB {f : α → ℕ} {g : α → List (List Bool)} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => sumB (f a) (g a) := by
  refine foldr (h := fun _ l s => Staleness.addc false s l) hg (by fun_prop) (by fun_prop)
    (S := fun a => 4 * sz (f a) + 1) (((PolySize.const 4).mul hf.size).add (PolySize.const 1)) ?_
  intro a l hl
  clear hl
  refine (sz_bits _).trans ?_
  have : (l.foldr (fun l s => Staleness.addc false s l) (List.replicate (f a) false)).length = f a := by
    induction l with
    | nil => simp
    | cons c l ih => rw [List.foldr_cons, addc_length, ih]
  rw [this, sz_nat]; omega

@[fun_prop]
theorem neqB {f : α → ℕ} {g h : α → List Bool} (hf : PolyTime f) (hg : PolyTime g)
    (hh : PolyTime h) : PolyTime fun a => neqB (f a) (g a) (h a) := by
  unfold Staleness.neqB; fun_prop

@[fun_prop]
theorem nub {f : α → List ℕ} (hf : PolyTime f) : PolyTime fun a => nub (f a) := by
  refine foldr (h := fun _ a s => bif decide (a ∈ s) then s else a :: s) hf (by fun_prop)
    (by fun_prop) hf.size ?_
  intro a l hl
  refine le_trans ?_ (sz_le_of_sublist hl.sublist)
  apply sz_le_of_sublist
  induction l with
  | nil => simp
  | cons b l ih =>
    have := ih ((List.suffix_cons b l).trans hl)
    rw [List.foldr_cons]
    cases decide (b ∈ List.foldr (fun a s => bif decide (a ∈ s) then s else a :: s) [] l)
    · exact this.cons_cons b
    · exact this.cons b

@[fun_prop]
theorem gapB {f : α → List Rule} {g : α → ℕ} {h : α → List (List ℕ)} (hf : PolyTime f)
    (hg : PolyTime g) (hh : PolyTime h) : PolyTime fun a => gapB (f a) (g a) (h a) := by
  unfold Staleness.gapB width; fun_prop

end PolyTime

end Staleness
