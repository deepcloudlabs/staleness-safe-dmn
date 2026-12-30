import Staleness.CookLevin
import Staleness.UniqueAlg

/-!
# Theorem 4: safety is coNP-complete for Any, First and Priority
-/

namespace Staleness

open Polynomial

/-! ### Certificates that are lists of numbers -/

/-- A list of bits read as a list of numbers in unary. -/
def unlist (w : List Bool) : List ℕ :=
  w.foldr (fun (b : Bool) (s : List ℕ) => bif b then (s.headD 0 + 1) :: s.tail else 0 :: s) []

def enlist (l : List ℕ) : List Bool := l.flatMap fun n => List.replicate n true ++ [false]

theorem unlist_enlist (l : List ℕ) : unlist (enlist l) = l := by
  have h : ∀ (n : ℕ) (w : List Bool), unlist (List.replicate n true ++ false :: w) = n :: unlist w := by
    intro n w
    induction n with
    | zero => rfl
    | succ n ih =>
      have : unlist (List.replicate (n + 1) true ++ false :: w) =
          ((unlist (List.replicate n true ++ false :: w)).headD 0 + 1) ::
            (unlist (List.replicate n true ++ false :: w)).tail := rfl
      rw [this, ih]; rfl
  induction l with
  | nil => rfl
  | cons n l ih =>
    have : enlist (n :: l) = List.replicate n true ++ false :: enlist l := by simp [enlist]
    rw [this, h, ih]

theorem enlist_length (l : List ℕ) : (enlist l).length ≤ sz l := by
  induction l with
  | nil => simp [enlist]
  | cons n l ih =>
    have : (enlist (n :: l)).length = n + 1 + (enlist l).length := by
      simp only [enlist, List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_singleton]
    rw [this, sz_cons, sz_nat]; omega

theorem PolyTime.unlist {α : Type} [Enc α] {f : α → List Bool} (hf : PolyTime f) :
    PolyTime fun a => unlist (f a) := by
  have h : ∀ w : List Bool, sz (Staleness.unlist w) ≤ 4 * w.length + 1 := by
    intro w
    induction w with
    | nil => simp [Staleness.unlist]
    | cons b w ih =>
      cases b with
      | false =>
        have : Staleness.unlist (false :: w) = 0 :: Staleness.unlist w := rfl
        rw [this, sz_cons, sz_nat, List.length_cons]; omega
      | true =>
        have : Staleness.unlist (true :: w) =
          ((Staleness.unlist w).headD 0 + 1) :: (Staleness.unlist w).tail := rfl
        rw [this, List.length_cons]
        cases hu : Staleness.unlist w with
        | nil => simp only [List.headD_nil, List.tail_nil, sz_cons, sz_nil, sz_nat]; omega
        | cons n l =>
          rw [hu] at ih
          simp only [List.headD_cons, List.tail_cons, sz_cons, sz_nat] at *; omega
  refine foldr (h := fun _ b s => bif b then (s.headD 0 + 1) :: s.tail else 0 :: s) hf (by fun_prop)
    (by fun_prop) (((PolySize.const 4).mul hf.size).add (PolySize.const 1)) fun a l hl => ?_
  have h1 := h l
  have h2 := hl.length_le.trans (length_lt_sz (f a)).le
  exact h1.trans (by omega)

/-- NP with certificates that are lists of numbers. -/
theorem inNP_of_nats {α : Type} [Enc α] {L : α → Prop} (V : α × List ℕ → Bool) (hV : PolyTime V)
    (P : ℕ[X]) (h1 : ∀ a l, V (a, l) = true → L a)
    (h2 : ∀ a, L a → ∃ l, sz l ≤ P.eval (sz a) ∧ V (a, l) = true) : InNP L := by
  refine ⟨fun p => V (p.1, unlist p.2), P, hV.comp (PolyTime.fst'.pair (PolyTime.unlist PolyTime.snd')),
    fun a => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨l, h3, h4⟩ := h2 a h
    exact ⟨enlist l, (enlist_length l).trans h3, by simpa only [unlist_enlist] using h4⟩
  · rintro ⟨w, _, h⟩; exact h1 a _ h

/-! ### Checking validity and evaluating tables -/

def overlap (n : ℕ) (r s : Rule) : Bool :=
  (List.range n).all fun k => (side r.1 k).any fun a => decide (a ∈ side s.1 k)

theorem overlap_iff {n : ℕ} {r s : Rule} :
    overlap n r s = true ↔ ∃ x, matches' n r x = true ∧ matches' n s x = true := by
  simp only [overlap, List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq, matches_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := choose_lt h
    exact ⟨x, fun k hk => (hx k hk).1, fun k hk => (hx k hk).2⟩
  · rintro ⟨x, h1, h2⟩ k hk
    exact ⟨x k, h1 k hk, h2 k hk⟩

/-- All pairs of rules at different positions satisfy a test. -/
def pairwiseB (g : Rule → Rule → Bool) (rs : List Rule) : Bool :=
  (List.range rs.length).all fun j => (List.range j).all fun i => g (rs.getD i ([], 0)) (rs.getD j ([], 0))

theorem pairwiseB_iff {g : Rule → Rule → Bool} {rs : List Rule} :
    pairwiseB g rs = true ↔ rs.Pairwise fun r s => g r s = true := by
  rw [List.pairwise_iff_getElem]
  simp only [pairwiseB, List.all_eq_true, List.mem_range]
  constructor
  · intro h i j hi hj hij
    have := h j hj i hij
    simpa [List.getD_eq_getElem?_getD, hi, hj] using this
  · intro h j hj i hij
    have hi : i < rs.length := hij.trans hj
    simpa [List.getD_eq_getElem?_getD, hi, hj] using h i j hi hj hij

/-- Test of `Valid`. -/
def validB (h : Hit) (T : Table) (n : ℕ) : Bool :=
  match h with
  | .unique => pairwiseB (fun r s => !overlap n r s) T.1
  | .any => pairwiseB (fun r s => !overlap n r s || decide (r.2 = s.2)) T.1
  | .first => true
  | .priority => T.1.all fun r => decide (r.2 ∈ T.2.2)

theorem validB_iff {h : Hit} {T : Table} {n : ℕ} : validB h T n = true ↔ Valid h T n := by
  cases h with
  | unique =>
    simp only [validB, Valid, pairwiseB_iff, Bool.not_eq_true', ← overlap_iff, Bool.not_eq_true]
  | any =>
    simp only [validB, Valid, pairwiseB_iff, ← overlap_iff]
    refine iff_of_eq (congrArg (fun R => List.Pairwise R T.1) ?_)
    funext r s
    cases overlap n r s <;> simp
  | first => simp [validB, Valid]
  | priority => simp [validB, Valid]

namespace PolyTime

variable {α : Type} [Enc α]

@[fun_prop]
theorem overlap {f : α → ℕ} {g h : α → Rule} (hf : PolyTime f) (hg : PolyTime g) (hh : PolyTime h) :
    PolyTime fun a => overlap (f a) (g a) (h a) := by
  unfold Staleness.overlap; fun_prop

@[fun_prop]
theorem validB (h : Hit) {f : α → Table} {g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => validB h (f a) (g a) := by
  cases h <;> simp only [Staleness.validB, pairwiseB] <;> fun_prop

@[fun_prop]
theorem outcome (h : Hit) {f : α → Table} {g : α → ℕ} {l : α → List ℕ} (hf : PolyTime f)
    (hg : PolyTime g) (hl : PolyTime l) : PolyTime fun a => outcome h (f a) (g a) (pt (l a)) := by
  cases h <;> simp only [Staleness.outcome, hits, matches', pt] <;> fun_prop

end PolyTime

/-! ### Membership in coNP -/

/-- The certificate for "not safe" contains two points of the box with different outcomes. -/
def refute (h : Hit) (p : Inst × List ℕ) : Bool :=
  ((List.range p.1.2.length).all fun k => decide (p.2.getD k 0 ∈ side p.1.2 k) &&
    decide (p.2.getD (p.1.2.length + k) 0 ∈ side p.1.2 k)) &&
  !decide (outcome h p.1.1 p.1.2.length (pt p.2) =
    outcome h p.1.1 p.1.2.length (pt (p.2.drop p.1.2.length)))

theorem refute_poly (h : Hit) : PolyTime (refute h) := by unfold refute; fun_prop

theorem pt_append_left {n k : ℕ} (hk : k < n) (p q : ℕ → ℕ) :
    ((List.range n).map p ++ (List.range n).map q).getD k 0 = p k := by
  rw [List.getD_append _ _ _ _ (by simpa using hk)]
  simp [List.getD_eq_getElem?_getD, hk]

theorem pt_append_right {n k : ℕ} (hk : k < n) (p q : ℕ → ℕ) :
    ((List.range n).map p ++ (List.range n).map q).getD (n + k) 0 = q k := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD, hk]

/-- Two points of a box as a list. -/
theorem sz_points {B : List (List ℕ)} {p q : ℕ → ℕ}
    (h : ∀ k < B.length, p k ∈ side B k ∧ q k ∈ side B k) :
    sz ((List.range B.length).map p ++ (List.range B.length).map q) ≤ 2 * sz B * (sz B + 1) + 1 := by
  have hs : ∀ k < B.length, ∀ a ∈ side B k, sz a ≤ sz B := by
    intro k hk a ha
    rw [side, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at ha
    exact (sz_le_of_mem ha).le.trans (sz_le_of_mem (List.getElem_mem hk)).le
  refine (sz_list_le _ (sz B) ?_).trans ?_
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    · exact hs k (List.mem_range.1 hk) _ (h k (List.mem_range.1 hk)).1
    · exact hs k (List.mem_range.1 hk) _ (h k (List.mem_range.1 hk)).2
  · have := length_lt_sz B
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1
    simp only [List.length_append, List.length_map, List.length_range]; omega

/-- Safety is in coNP, also together with a condition that can be checked in polynomial time. -/
theorem safe_inCoNP (h : Hit) {C : Inst → Bool} (hC : PolyTime C) :
    InCoNP fun I => C I = true ∧ SafeInst h I := by
  refine inNP_of_nats (fun p => !C p.1 || refute h p)
    ((hC.comp PolyTime.fst').not.or (refute_poly h)) (2 * X * (X + 1) + 1) ?_ ?_
  · rintro I l hl ⟨h1, h2⟩
    rw [h1, Bool.not_true, Bool.false_or, refute, Bool.and_eq_true] at hl
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hl
    refine hl.2 (safeInst_iff.1 h2 _ _ fun k hk => ⟨(hl.1 k hk).1, ?_⟩)
    have := (hl.1 k hk).2
    simpa [pt, List.getD_eq_getElem?_getD] using this
  · intro I hI
    cases hc : C I with
    | false => exact ⟨[], by simp, by simp [hc]⟩
    | true =>
      have : ¬ SafeInst h I := fun hs => hI ⟨hc, hs⟩
      rw [safeInst_iff] at this
      push Not at this
      obtain ⟨p, q, h1, h2⟩ := this
      refine ⟨(List.range I.2.length).map p ++ (List.range I.2.length).map q, ?_, ?_⟩
      · refine (sz_points h1).trans ?_
        have h3 : sz I.2 ≤ sz I := by obtain ⟨T, B⟩ := I; simp only [sz_prod]; omega
        simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) (by omega)) 1
      · simp only [hc, Bool.not_true, Bool.false_or, refute, Bool.and_eq_true, List.all_eq_true,
          List.mem_range, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨fun k hk => ⟨?_, ?_⟩, ?_⟩
        · rw [pt_append_left hk]; exact (h1 k hk).1
        · rw [pt_append_right hk]; exact (h1 k hk).2
        · have e1 : ∀ k < I.2.length, pt ((List.range I.2.length).map p ++
              (List.range I.2.length).map q) k = p k := fun k hk => pt_append_left hk p q
          have e2 : ∀ k < I.2.length, pt (((List.range I.2.length).map p ++
              (List.range I.2.length).map q).drop I.2.length) k = q k := by
            intro k hk; simp [pt, List.getD_eq_getElem?_getD, hk]
          rwa [outcome_congr e1, outcome_congr e2]

/-! ### The reduction -/

/-- A number that is larger than all variables. -/
def numVars (φ : List Clause) : ℕ :=
  (φ.flatMap fun c => List.range (c.1.1 + 1) ++ (List.range (c.2.1.1 + 1) ++
    List.range (c.2.2.1 + 1))).length

theorem lt_numVars {φ : List Clause} {c : Clause} (hc : c ∈ φ) :
    c.1.1 < numVars φ ∧ c.2.1.1 < numVars φ ∧ c.2.2.1 < numVars φ := by
  induction φ with
  | nil => simp at hc
  | cons d φ ih =>
    have e : numVars (d :: φ) = (d.1.1 + 1) + ((d.2.1.1 + 1) + (d.2.2.1 + 1)) + numVars φ := by
      simp only [numVars, List.flatMap_cons, List.length_append, List.length_range]
    rw [e]
    rcases List.mem_cons.1 hc with rfl | hc
    · omega
    · have := ih hc; omega

/-- The value of a variable that makes the literal false. -/
def falsify (l : Lit) : ℕ := bif l.2 then 0 else 1

/-- Value `v` for variable `i` does not make a literal of the clause true. -/
def allows (c : Clause) (i v : ℕ) : Bool :=
  (!decide (c.1.1 = i) || decide (v = falsify c.1)) &&
  ((!decide (c.2.1.1 = i) || decide (v = falsify c.2.1)) &&
   (!decide (c.2.2.1 = i) || decide (v = falsify c.2.2)))

/-- The rule for a clause.  It matches the assignments that make the clause false, that is, it is a term
of the negated formula.  Input `0` is an extra input that is not tested. -/
def termRule (n : ℕ) (c : Clause) : Rule :=
  ([0, 1] :: (List.range n).map fun i => [0, 1].filter (allows c i), 1)

/-- The table: one rule per term, and one rule that tests only the extra input.  There is no default
output. -/
def redTable (φ : List Clause) : Table :=
  (([1] :: List.replicate (numVars φ) [0, 1], 1) :: φ.map (termRule (numVars φ)), (0, [1]))

/-- The instance: this table and the box of all inputs. -/
def redRaw (φ : List Clause) : Inst := (redTable φ, List.replicate (numVars φ + 1) [0, 1])

/-- The two literals do not contradict each other. -/
def compat (l l' : Lit) : Bool := !(decide (l.1 = l'.1) && (l.2 ^^ l'.2))

/-- The clause does not contain a variable and its negation, so its negation is a satisfiable term. -/
def fine (c : Clause) : Bool := compat c.1 c.2.1 && (compat c.1 c.2.2 && compat c.2.1 c.2.2)

/-- The reduction.  Clauses that are always true, that is, contradictory terms of the negated formula,
are removed first, as in the paper. -/
def red (φ : List Clause) : Inst := redRaw (φ.filter fine)

/-- Removing clauses that are always true does not change satisfiability. -/
theorem sat3_fine (φ : List Clause) : Sat3 (φ.filter fine) ↔ Sat3 φ := by
  refine exists_congr fun a => ⟨fun h c hc => ?_, fun h c hc => h c (List.mem_filter.1 hc).1⟩
  by_cases hf : fine c = true
  · exact h c (List.mem_filter.2 ⟨hc, hf⟩)
  · obtain ⟨⟨i, x⟩, ⟨j, y⟩, ⟨k, z⟩⟩ := c
    simp only [fine, compat, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_and_or, not_or, not_not, Bool.not_eq_false] at hf
    simp only [Clause.Holds, Lit.Holds]
    rcases hf with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases a i <;> cases x <;> cases y <;> simp_all
    · cases a i <;> cases x <;> cases z <;> simp_all
    · cases a j <;> cases y <;> cases z <;> simp_all

/-- For the remaining clauses no test of the rule is empty. -/
theorem fine_cells {c : Clause} (h : fine c = true) (i : ℕ) : [0, 1].filter (allows c i) ≠ [] := by
  obtain ⟨⟨i₁, x⟩, ⟨i₂, y⟩, ⟨i₃, z⟩⟩ := c
  simp only [fine, compat, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  by_cases e1 : i₁ = i <;> by_cases e2 : i₂ = i <;> by_cases e3 : i₃ = i <;>
    cases x <;> cases y <;> cases z <;> simp_all [allows, falsify]

theorem red_poly : PolyTime red := by
  unfold red redRaw fine compat redTable termRule allows falsify numVars; fun_prop

theorem side_cons_zero (a : List ℕ) (l : List (List ℕ)) : side (a :: l) 0 = a := rfl

theorem side_cons_succ (a : List ℕ) (l : List (List ℕ)) (k : ℕ) : side (a :: l) (k + 1) = side l k := rfl

theorem side_replicate {n k : ℕ} (h : k < n) (a : List ℕ) : side (List.replicate n a) k = a := by
  simp [side, List.getD_eq_getElem?_getD, h]

theorem bit_cases {v : ℕ} (h : v ∈ [0, 1]) : v = 0 ∨ v = 1 := by simpa using h

/-- A term matches iff the clause is false. -/
theorem termRule_matches {n : ℕ} {c : Clause} {x : ℕ → ℕ}
    (hx : ∀ k < n + 1, x k ∈ [0, 1]) (hc : c.1.1 < n ∧ c.2.1.1 < n ∧ c.2.2.1 < n) :
    matches' (n + 1) (termRule n c) x = true ↔ ¬ Clause.Holds (fun i => decide (x (i + 1) = 1)) c := by
  have hl : ∀ l : Lit, l.1 < n → (x (l.1 + 1) = falsify l ↔ ¬ Lit.Holds (fun i => decide (x (i + 1) = 1)) l) := by
    rintro ⟨i, b⟩ hi
    rcases bit_cases (hx (i + 1) (by simpa using hi)) with h | h <;> cases b <;>
      simp [falsify, Lit.Holds, h]
  have h1 : matches' (n + 1) (termRule n c) x = true ↔
      ∀ i < n, allows c i (x (i + 1)) = true := by
    rw [matches_iff]
    constructor
    · intro h i hi
      have := h (i + 1) (by omega)
      rw [termRule, side_cons_succ, side_map_range, ite_eq_left hi, List.mem_filter] at this
      exact this.2
    · intro h k hk
      cases k with
      | zero => exact hx 0 hk
      | succ i =>
        have hi : i < n := by omega
        rw [termRule, side_cons_succ, side_map_range, ite_eq_left hi, List.mem_filter]
        exact ⟨hx _ hk, h i hi⟩
  rw [h1, Clause.Holds, not_or, not_or, ← hl _ hc.1, ← hl _ hc.2.1, ← hl _ hc.2.2]
  simp only [allows, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨((h _ hc.1).1.resolve_left (by simp)), ((h _ hc.2.1).2.1.resolve_left (by simp)),
      ((h _ hc.2.2).2.2.resolve_left (by simp))⟩
  · rintro ⟨h1, h2, h3⟩ i _
    refine ⟨?_, ?_, ?_⟩
    · by_cases e : c.1.1 = i
      · exact Or.inr (e ▸ h1)
      · exact Or.inl e
    · by_cases e : c.2.1.1 = i
      · exact Or.inr (e ▸ h2)
      · exact Or.inl e
    · by_cases e : c.2.2.1 = i
      · exact Or.inr (e ▸ h3)
      · exact Or.inl e

/-- If all rules have the output 1 and there is no default output, all hit policies agree. -/
theorem outcome_ones {h : Hit} {T : Table} {n : ℕ} {x : ℕ → ℕ} (h1 : ∀ r ∈ T.1, r.2 = 1)
    (h0 : T.2.1 = 0) :
    outcome h T n x = if ∃ r ∈ T.1, matches' n r x = true then 1 else 0 := by
  by_cases hm : ∃ r ∈ T.1, matches' n r x = true
  · rw [ite_eq_left hm]
    obtain ⟨r, hr, hrx⟩ := hm
    have hall : ∀ o ∈ hits T n x, o = 1 := by
      intro o ho
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ho
      exact h1 s (List.mem_filter.1 hs).1
    have hne : r.2 ∈ hits T n x := List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, hrx⟩, rfl⟩
    have hd : ∀ l : List ℕ, (∀ o ∈ l, o = 1) → r.2 ∈ l → l.headD T.2.1 = 1 := by
      intro l hl hr
      cases l with
      | nil => simp at hr
      | cons o l => exact hl o (by simp)
    cases h
    case priority =>
      refine hd _ (fun o ho => ?_) (List.mem_append_right _ hne)
      rcases List.mem_append.1 ho with ho | ho
      · exact hall o (by simpa using (List.mem_filter.1 ho).2)
      · exact hall o ho
    all_goals exact hd _ hall hne
  · rw [ite_eq_right hm, outcome_default, h0]
    intro r hr
    by_contra hc
    exact hm ⟨r, hr, by simpa using hc⟩

theorem redTable_ones (φ : List Clause) : ∀ r ∈ (redTable φ).1, r.2 = 1 := by
  intro r hr
  simp only [redTable, List.mem_cons, List.mem_map] at hr
  rcases hr with rfl | ⟨c, _, rfl⟩ <;> rfl

theorem redRaw_valid (h : Hit) (hh : h ≠ .unique) (φ : List Clause) :
    Valid h (redRaw φ).1 (redRaw φ).2.length := by
  cases h with
  | unique => exact absurd rfl hh
  | any =>
    refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro r s hr hs _ _
    rw [redTable_ones φ r hr, redTable_ones φ s hs]
  | first => trivial
  | priority => intro r hr; rw [redTable_ones φ r hr]; simp [redRaw, redTable]

theorem red_valid (h : Hit) (hh : h ≠ .unique) (φ : List Clause) :
    Valid h (red φ).1 (red φ).2.length := redRaw_valid h hh _

/-- The box is safe iff the formula is unsatisfiable, that is, iff its negation is a tautology. -/
theorem redRaw_spec (h : Hit) (φ : List Clause) : SafeInst h (redRaw φ) ↔ ¬ Sat3 φ := by
  classical
  have hlen : (redRaw φ).2.length = numVars φ + 1 := by simp [redRaw]
  have hbox : ∀ k < numVars φ + 1, side (redRaw φ).2 k = [0, 1] := fun k hk => side_replicate hk _
  have hout : ∀ x : ℕ → ℕ, (∀ k < numVars φ + 1, x k ∈ [0, 1]) →
      outcome h (redRaw φ).1 (numVars φ + 1) x =
        if x 0 = 1 ∨ ∃ c ∈ φ, ¬ Clause.Holds (fun i => decide (x (i + 1) = 1)) c then 1 else 0 := by
    intro x hx
    rw [show (redRaw φ).1 = redTable φ from rfl, outcome_ones (redTable_ones φ) rfl]
    congr 1
    rw [eq_iff_iff]
    simp only [redTable, List.mem_cons, List.mem_map, exists_eq_or_imp]
    refine or_congr ?_ ?_
    · rw [matches_iff]
      constructor
      · intro h; simpa [side_cons_zero] using h 0 (by omega)
      · intro h k hk
        cases k with
        | zero => simp [side_cons_zero, h]
        | succ i =>
          simp only [side_cons_succ]
          rw [side_replicate (by omega)]; exact hx _ hk
    · constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, hm⟩
        exact ⟨c, hc, (termRule_matches hx (lt_numVars hc)).1 hm⟩
      · rintro ⟨c, hc, hm⟩
        exact ⟨_, ⟨c, hc, rfl⟩, (termRule_matches hx (lt_numVars hc)).2 hm⟩
  rw [safeInst_iff, hlen]
  constructor
  · rintro hs ⟨a, ha⟩
    -- a satisfying assignment, with both values of the extra input
    let x : ℕ → ℕ → ℕ := fun z k => if k = 0 then z else if a (k - 1) then 1 else 0
    have hx : ∀ z ≤ 1, ∀ k < numVars φ + 1, x z k ∈ [0, 1] := by
      intro z hz k _
      simp only [x]; split_ifs <;> simp; omega
    have hax : ∀ z, (fun i => decide (x z (i + 1) = 1)) = a := by
      intro z; funext i; cases hai : a i <;> simp [x, hai]
    have := hs (x 1) (x 0) fun k hk => by
      rw [hbox k hk]; exact ⟨hx 1 le_rfl k hk, hx 0 (by omega) k hk⟩
    rw [hout _ (hx 1 le_rfl), hout _ (hx 0 (by omega)), hax, hax] at this
    have h2 : ¬ ∃ c ∈ φ, ¬ Clause.Holds a c := by push Not; exact ha
    simp [x, h2] at this
  · intro hs p q hpq
    have key : ∀ x : ℕ → ℕ, (∀ k < numVars φ + 1, x k ∈ [0, 1]) →
        outcome h (redRaw φ).1 (numVars φ + 1) x = 1 := by
      intro x hx
      rw [hout x hx, ite_eq_left]
      right
      by_contra hc
      push Not at hc
      exact hs ⟨_, hc⟩
    rw [key p fun k hk => hbox k hk ▸ (hpq k hk).1, key q fun k hk => hbox k hk ▸ (hpq k hk).2]

theorem red_spec (h : Hit) (φ : List Clause) : SafeInst h (red φ) ↔ ¬ Sat3 φ := by
  rw [red, redRaw_spec, sat3_fine]

/-! ### Theorem 4 -/

/-- All sides are non-empty, as the definition of a box demands. -/
def BoxOk (B : List (List ℕ)) : Prop := ∀ k < B.length, side B k ≠ []

def boxOkB (B : List (List ℕ)) : Bool := (List.range B.length).all fun k => !(side B k).isEmpty

theorem boxOkB_iff (B : List (List ℕ)) : boxOkB B = true ↔ BoxOk B := by
  simp only [boxOkB, BoxOk, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]

@[fun_prop]
theorem PolyTime.boxOkB {α : Type} [Enc α] {f : α → List (List ℕ)} (hf : PolyTime f) :
    PolyTime fun a => boxOkB (f a) := by
  unfold Staleness.boxOkB; fun_prop

theorem boxOk_replicate (n : ℕ) : BoxOk (List.replicate n [0, 1]) := by
  intro k hk
  rw [side_replicate (by simpa using hk)]; simp

/-- The instance is legal: a non-empty box, and a table that is legal for the hit policy. -/
def Legal (h : Hit) (I : Inst) : Prop := BoxOk I.2 ∧ Valid h I.1 I.2.length

def legalB (h : Hit) (I : Inst) : Bool := boxOkB I.2 && validB h I.1 I.2.length

theorem legalB_iff (h : Hit) (I : Inst) : legalB h I = true ↔ Legal h I := by
  rw [legalB, Bool.and_eq_true, boxOkB_iff, validB_iff, Legal]

theorem legalB_poly (h : Hit) : PolyTime (legalB h) := by unfold legalB; fun_prop

theorem red_legal (h : Hit) (hh : h ≠ .unique) (φ : List Clause) : Legal h (red φ) :=
  ⟨boxOk_replicate _, red_valid h hh φ⟩

/-- The decision problem of Theorem 4 for a hit policy: the instance is legal and the box is safe. -/
def SAFE (h : Hit) (I : Inst) : Prop := Legal h I ∧ SafeInst h I

/-- Boolean inputs (atoms 0 and 1), all rules with the output 1, and no default output.  In addition,
neither the box nor a test of a rule is empty. -/
def Simple (I : Inst) : Prop :=
  (∀ k < I.2.length, side I.2 k ≠ [] ∧ ∀ a ∈ side I.2 k, a ≤ 1) ∧
  (∀ r ∈ I.1.1, r.2 = 1 ∧ ∀ k < I.2.length, side r.1 k ≠ [] ∧ ∀ a ∈ side r.1 k, a ≤ 1) ∧ I.1.2.1 = 0

def simpleB (I : Inst) : Bool :=
  ((List.range I.2.length).all fun k => !(side I.2 k).isEmpty &&
    (side I.2 k).all fun a => decide (a < 2)) &&
  ((I.1.1.all fun r => decide (r.2 = 1) &&
    (List.range I.2.length).all fun k => !(side r.1 k).isEmpty &&
      (side r.1 k).all fun a => decide (a < 2)) &&
   decide (I.1.2.1 = 0))

theorem simpleB_iff (I : Inst) : simpleB I = true ↔ Simple I := by
  simp only [simpleB, Simple, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff]

theorem simpleB_poly : PolyTime simpleB := by unfold simpleB; fun_prop

theorem red_simple (φ : List Clause) : Simple (red φ) := by
  have hb : ∀ a ∈ [0, 1], a ≤ 1 := by simp
  have hr : ∀ n k, ∀ a ∈ side (List.replicate n [0, 1]) k, a ≤ 1 := by
    intro n k a ha
    by_cases hk : k < n
    · rw [side_replicate hk] at ha; exact hb a ha
    · rw [side, List.getD_eq_default _ _ (by simpa using hk)] at ha; simp at ha
  have hne : ∀ n k, k < n → side (List.replicate n [0, 1]) k ≠ [] := by
    intro n k hk; rw [side_replicate hk]; simp
  refine ⟨fun k hk => ⟨hne _ k (by simpa [red, redRaw] using hk), hr _ k⟩,
    fun r hr' => ⟨redTable_ones _ r hr', fun k hk => ⟨?_, fun a ha => ?_⟩⟩, rfl⟩
  · have hk' : k < numVars (φ.filter fine) + 1 := by simpa [red, redRaw] using hk
    simp only [red, redRaw, redTable, List.mem_cons, List.mem_map] at hr'
    rcases hr' with rfl | ⟨c, hc, rfl⟩
    · cases k with
      | zero => simp [side_cons_zero]
      | succ k => rw [side_cons_succ]; exact hne _ k (by omega)
    · cases k with
      | zero => simp [termRule, side_cons_zero]
      | succ k =>
        rw [termRule, side_cons_succ, side_map_range, ite_eq_left (by omega)]
        exact fine_cells (List.mem_filter.1 hc).2 k
  simp only [red, redRaw, redTable, List.mem_cons, List.mem_map] at hr'
  rcases hr' with rfl | ⟨c, _, rfl⟩
  · cases k with
    | zero => rw [side_cons_zero] at ha; simp at ha; omega
    | succ k => rw [side_cons_succ] at ha; exact hr _ k a ha
  · cases k with
    | zero => exact hb a ha
    | succ k =>
      rw [termRule, side_cons_succ, side_map_range] at ha
      split_ifs at ha
      · exact hb a (List.mem_filter.1 ha).1
      · simp at ha

/-- Such tables have only the outcomes `null` and 1. -/
theorem simple_two_outcomes {h : Hit} {I : Inst} (hI : Simple I) (x : ℕ → ℕ) :
    outcome h I.1 I.2.length x = 0 ∨ outcome h I.1 I.2.length x = 1 := by
  rw [outcome_ones (fun r hr => (hI.2.1 r hr).1) hI.2.2]
  split_ifs <;> simp

theorem InCoNP.congr {α : Type} [Enc α] {L M : α → Prop} (h : InCoNP L) (e : ∀ a, L a ↔ M a) :
    InCoNP M := by
  have : L = M := funext fun a => propext (e a)
  exact this ▸ h

/-- A reduction from unsatisfiability shows coNP-hardness. -/
theorem coNPHard_of_unsat {β : Type} [Enc β] {M : β → Prop} (f : List Clause → β) (hf : PolyTime f)
    (h : ∀ φ, M (f φ) ↔ ¬ Sat3 φ) : CoNPHard M := by
  intro α _ L hL
  obtain ⟨g, hg, hs⟩ := sat3_hard hL
  refine ⟨fun a => f (g a), hf.comp hg, fun a => ?_⟩
  rw [h, ← hs a, not_not]

/-- **Theorem 4.** Deciding whether a box is safe is coNP-complete for each of the hit policies Any,
First and Priority. -/
theorem safe_coNPComplete (h : Hit) (hh : h = .any ∨ h = .first ∨ h = .priority) :
    CoNPComplete (SAFE h) := by
  have hne : h ≠ .unique := by rintro rfl; simp at hh
  refine ⟨(safe_inCoNP h (legalB_poly h)).congr fun I => ?_,
    coNPHard_of_unsat red red_poly fun φ => ?_⟩
  · rw [legalB_iff]; rfl
  · rw [SAFE, red_spec h φ]
    exact and_iff_right (red_legal h hne φ)

/-- **Theorem 4, second sentence.** This holds for Boolean inputs and tables with only two outcomes (see
`simple_two_outcomes`). -/
theorem safe_coNPComplete_simple (h : Hit) (hh : h = .any ∨ h = .first ∨ h = .priority) :
    CoNPComplete fun I => Simple I ∧ SAFE h I := by
  have hne : h ≠ .unique := by rintro rfl; simp at hh
  refine ⟨(safe_inCoNP h (C := fun I => simpleB I && legalB h I)
    (simpleB_poly.and (legalB_poly h))).congr fun I => ?_,
    coNPHard_of_unsat red red_poly fun φ => ?_⟩
  · rw [Bool.and_eq_true, legalB_iff, simpleB_iff, and_assoc]; rfl
  · rw [SAFE, red_spec h φ]
    exact (and_iff_right (red_simple φ)).trans (and_iff_right (red_legal h hne φ))

/-- For comparison: with hit policy Unique the same problem, including the check that the table is
legal, is in P (Theorem 3). -/
theorem safe_unique_inP : InP (SAFE .unique) := by
  obtain ⟨s, hs, h⟩ := unique_safe_polyTime
  refine ⟨fun I => legalB .unique I && s I, .and (legalB_poly _) hs, fun I => ?_⟩
  rw [Bool.and_eq_true, legalB_iff, SAFE]
  exact and_congr_right fun hv => (h I hv.2).symm

/-! ### A check of the complexity classes: satisfiability is NP-complete -/

/-- Satisfiability with three literals per clause is in NP.  Together with `sat3_hard` this is the
Cook–Levin theorem for the machine model used here. -/
theorem sat3_inNP : InNP Sat3 := by
  refine inNP_of_nats (fun p : List Clause × List ℕ => p.1.all fun c =>
      (!(decide (p.2.getD c.1.1 0 = 1) ^^ c.1.2)) ||
      ((!(decide (p.2.getD c.2.1.1 0 = 1) ^^ c.2.1.2)) || !(decide (p.2.getD c.2.2.1 0 = 1) ^^ c.2.2.2)))
    (by fun_prop) (4 * X + 1) ?_ ?_
  · intro φ l h
    refine ⟨fun i => decide (l.getD i 0 = 1), fun c hc => ?_⟩
    have := List.all_eq_true.1 h c hc
    simpa [Clause.Holds, Lit.Holds] using this
  · rintro φ ⟨a, ha⟩
    refine ⟨(List.range (numVars φ)).map fun i => (a i).toNat, ?_, ?_⟩
    · refine (sz_list_le _ 3 ?_).trans ?_
      · intro v hv
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
        cases a i <;> simp [sz_nat]
      · have h1 : numVars φ ≤ sz φ := by
          clear ha
          induction φ with
          | nil => simp [numVars]
          | cons c φ ih =>
            obtain ⟨⟨i, x⟩, ⟨j, y⟩, ⟨k, z⟩⟩ := c
            simp only [numVars, List.flatMap_cons, List.length_append, List.length_range, sz_cons,
              sz_prod, sz_nat] at *
            omega
        simp only [List.length_map, List.length_range, eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
        omega
    · rw [List.all_eq_true]
      intro c hc
      obtain ⟨b1, b2, b3⟩ := lt_numVars hc
      have e : ∀ i < numVars φ, decide (((List.range (numVars φ)).map fun i => (a i).toNat).getD i 0 = 1) =
          a i := by
        intro i hi
        cases hai : a i <;> simp [List.getD_eq_getElem?_getD, hi, hai]
      have := ha c hc
      simp only [e _ b1, e _ b2, e _ b3]
      simpa [Clause.Holds, Lit.Holds] using this

/-! ### The remark after Theorem 4 -/

theorem InP.inNP {α : Type} [Enc α] {L : α → Prop} (h : InP L) : InNP L := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨fun p => f p.1, 0, hf.comp PolyTime.fst', fun a =>
    (h a).trans ⟨fun h => ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ => h⟩⟩

/-- A polynomial-time rewriting of tables with hit policy Any, First or Priority into tables with hit
policy Unique that keeps inputs and outcomes would imply P = NP. -/
theorem rewriting_implies_P_eq_NP (h : Hit) (hh : h = .any ∨ h = .first ∨ h = .priority)
    (g : Table × ℕ → Table) (hg : PolyTime g)
    (hgs : ∀ T n, Valid h T n → Valid .unique (g (T, n)) n ∧
      ∀ x, outcome .unique (g (T, n)) n x = outcome h T n x) :
    ∀ (α : Type) [Enc α] (L : α → Prop), InNP L ↔ InP L := by
  intro α _ L
  refine ⟨fun hL => ?_, InP.inNP⟩
  have hL' : InCoNP fun a => ¬ L a := by
    have : (fun a => ¬ ¬ L a) = L := funext fun a => propext not_not
    show InNP fun a => ¬ ¬ L a
    rw [this]; exact hL
  obtain ⟨f, hf, h1⟩ := (safe_coNPComplete h hh).2 α _ hL'
  obtain ⟨s, hs, h2⟩ := unique_safe_polyTime
  have hv := legalB_poly h
  have hr : PolyTime fun I : Inst => s (g (I.1, I.2.length), I.2) :=
    hs.comp (f := fun I : Inst => (g (I.1, I.2.length), I.2))
      ((hg.comp (f := fun I : Inst => (I.1, I.2.length)) (by fun_prop)).pair (by fun_prop))
  refine ⟨fun a => !(legalB h (f a) && s (g ((f a).1, (f a).2.length), (f a).2)),
    ((hv.and hr).comp hf).not, fun a => ?_⟩
  rw [← not_iff_not]
  refine (h1 a).trans ?_
  simp only
  rw [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, legalB_iff, SAFE]
  refine and_congr_right fun hval => ?_
  obtain ⟨h3, h4⟩ := hgs _ _ hval.2
  rw [h2 (g ((f a).1, (f a).2.length), (f a).2) h3, safeInst_iff, safeInst_iff]
  simp only [h4]

end Staleness
