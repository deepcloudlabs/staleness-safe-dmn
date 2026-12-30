import Staleness.Graph

/-!
# Decision tables over atoms

Section 2 replaces the domain of each input by finitely many atoms, on which all tests are constant.
Atoms are numbered, so a test and a side of a box are finite lists of atom numbers.  Outcomes are
numbers as well, and `0` stands for `null`.  "No default output" is the default `0`.
-/

namespace Staleness

/-- A rule: one test (a finite set of atoms) per input, and an output. -/
abbrev Rule := List (List ℕ) × ℕ

/-- A table: rules in table order, the default output, and the outputs in decreasing order of priority
(only used by the hit policy Priority). -/
abbrev Table := List Rule × (ℕ × List ℕ)

/-- Side `k` of a box, or test `k` of a rule. -/
def side (B : List (List ℕ)) (k : ℕ) : List ℕ := B.getD k []

/-- Rule `r` matches `x` in a table with `n` inputs. -/
def matches' (n : ℕ) (r : Rule) (x : ℕ → ℕ) : Bool :=
  (List.range n).all fun k => decide (x k ∈ side r.1 k)

/-- The single-hit policies. -/
inductive Hit
  | unique | any | first | priority
  deriving DecidableEq

/-- Outputs of the matching rules, in table order. -/
def hits (T : Table) (n : ℕ) (x : ℕ → ℕ) : List ℕ := (T.1.filter fun r => matches' n r x).map Prod.snd

/-- The outcome of a table. -/
def outcome (h : Hit) (T : Table) (n : ℕ) (x : ℕ → ℕ) : ℕ :=
  match h with
  | .priority => ((T.2.2.filter fun o => decide (o ∈ hits T n x)) ++ hits T n x).headD T.2.1
  | _ => (hits T n x).headD T.2.1

/-- What the hit policy demands of the table: for Unique, no two rules match the same input; for Any,
all matching rules have the same output; for Priority, every output has a place in the priority order. -/
def Valid (h : Hit) (T : Table) (n : ℕ) : Prop :=
  match h with
  | .unique => T.1.Pairwise fun r s => ¬ ∃ x, matches' n r x = true ∧ matches' n s x = true
  | .any => T.1.Pairwise fun r s => (∃ x, matches' n r x = true ∧ matches' n s x = true) → r.2 = s.2
  | .first => True
  | .priority => ∀ r ∈ T.1, r.2 ∈ T.2.2

theorem matches_iff {n : ℕ} {r : Rule} {x : ℕ → ℕ} :
    matches' n r x = true ↔ ∀ k < n, x k ∈ side r.1 k := by simp [matches']

theorem matches_congr {n : ℕ} {r : Rule} {x y : ℕ → ℕ} (h : ∀ k < n, x k = y k) :
    matches' n r x = matches' n r y := by
  rw [Bool.eq_iff_iff, matches_iff, matches_iff]
  exact ⟨fun H k hk => h k hk ▸ H k hk, fun H k hk => (h k hk).symm ▸ H k hk⟩

theorem outcome_congr {h : Hit} {T : Table} {n : ℕ} {x y : ℕ → ℕ} (e : ∀ k < n, x k = y k) :
    outcome h T n x = outcome h T n y := by
  have : hits T n x = hits T n y := by
    simp only [hits, fun r => matches_congr (r := r) e]
  cases h <;> simp only [outcome, this]

/-! ### The outcome is the one that Section 2 describes -/

/-- If no rule matches, the outcome is the default output. -/
theorem outcome_default {h : Hit} {T : Table} {n : ℕ} {x : ℕ → ℕ}
    (H : ∀ r ∈ T.1, matches' n r x = false) : outcome h T n x = T.2.1 := by
  have : hits T n x = [] := by
    simp only [hits, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro r hr; simp [H r hr]
  cases h <;> simp [outcome, this]

/-- Unique: the matching rule gives the outcome. -/
theorem outcome_unique {T : Table} {n : ℕ} {x : ℕ → ℕ} (hv : Valid .unique T n) {r : Rule}
    (hr : r ∈ T.1) (hm : matches' n r x = true) : outcome .unique T n x = r.2 := by
  obtain ⟨rs, d⟩ := T
  simp only [outcome, hits, Valid] at *
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hv
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [List.filter_cons, hm]
    · have : matches' n s x = false := by
        by_contra hc
        exact h1 r hr ⟨x, by simpa using hc, hm⟩
      simpa [List.filter_cons, this] using ih h2 hr

/-- Any: every matching rule gives the outcome. -/
theorem outcome_any {T : Table} {n : ℕ} {x : ℕ → ℕ} (hv : Valid .any T n) {r : Rule}
    (hr : r ∈ T.1) (hm : matches' n r x = true) : outcome .any T n x = r.2 := by
  obtain ⟨rs, d⟩ := T
  simp only [outcome, hits, Valid] at *
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hv
    rcases List.mem_cons.1 hr with rfl | hr
    · simp [List.filter_cons, hm]
    · cases hs : matches' n s x with
      | false => simpa [List.filter_cons, hs] using ih h2 hr
      | true => simpa [List.filter_cons, hs] using h1 r hr ⟨x, hs, hm⟩

/-- First: the first matching rule in table order gives the outcome. -/
theorem outcome_first {rs₁ rs₂ : List Rule} {r : Rule} {d : ℕ × List ℕ} {n : ℕ} {x : ℕ → ℕ}
    (h₁ : ∀ s ∈ rs₁, matches' n s x = false) (hm : matches' n r x = true) :
    outcome .first (rs₁ ++ r :: rs₂, d) n x = r.2 := by
  have : rs₁.filter (fun s => matches' n s x) = [] := by
    rw [List.filter_eq_nil_iff]; intro s hs; simp [h₁ s hs]
  simp [outcome, hits, List.filter_append, this, List.filter_cons, hm]

/-- Priority: if `o` is the output of a matching rule, and no output listed before `o` belongs to a
matching rule, then `o` is the outcome. -/
theorem outcome_priority {rs : List Rule} {p₁ p₂ : List ℕ} {o d : ℕ} {n : ℕ} {x : ℕ → ℕ}
    (ho : ∃ r ∈ rs, matches' n r x = true ∧ r.2 = o)
    (h₁ : ∀ o' ∈ p₁, ¬ ∃ r ∈ rs, matches' n r x = true ∧ r.2 = o') :
    outcome .priority (rs, (d, p₁ ++ o :: p₂)) n x = o := by
  have hmem : ∀ o', o' ∈ hits (rs, (d, p₁ ++ o :: p₂)) n x ↔
      ∃ r ∈ rs, matches' n r x = true ∧ r.2 = o' := by
    intro o'; simp [hits, and_assoc]
  have h2 : p₁.filter (fun o' => decide (o' ∈ hits (rs, (d, p₁ ++ o :: p₂)) n x)) = [] := by
    rw [List.filter_eq_nil_iff]; intro o' h; simpa using fun h' => h₁ o' h ((hmem o').1 h')
  simp only [outcome, List.filter_append, h2, List.nil_append]
  rw [List.filter_cons, ite_eq_left (by simpa using (hmem o).2 ho)]
  rfl

/-! ### The function and the box in the sense of Sections 2 and 3 -/

/-- An input vector as a function on all numbers. -/
def ext {n : ℕ} (x : Fin n → ℕ) : ℕ → ℕ := fun k => if h : k < n then x ⟨k, h⟩ else 0

theorem ext_apply {n : ℕ} (x : Fin n → ℕ) (k : Fin n) : ext x k = x k := by simp [ext]

theorem ext_lt {n : ℕ} (x : Fin n → ℕ) {k : ℕ} (h : k < n) : ext x k = x ⟨k, h⟩ := by simp [ext, h]

/-- The total function defined by a table with `n` inputs. -/
def tableFn (h : Hit) (T : Table) (n : ℕ) (x : Fin n → ℕ) : ℕ := outcome h T n (ext x)

/-- The box with the given sides. -/
def boxOf (B : List (List ℕ)) (k : Fin B.length) : Set ℕ := {a | a ∈ side B k}

/-- An instance of the decision problem: a table and a box.  The box fixes the number of inputs. -/
abbrev Inst := Table × List (List ℕ)

/-- The box is safe for the table. -/
def SafeInst (h : Hit) (I : Inst) : Prop :=
  Safe (D := fun _ => ℕ) (tableFn h I.1 I.2.length) (boxOf I.2)

/-- The essential inputs. -/
def EssInst (h : Hit) (I : Inst) : Set (Fin I.2.length) :=
  Ess (D := fun _ => ℕ) (tableFn h I.1 I.2.length) (boxOf I.2)

/-- Safety in terms of functions on all numbers. -/
theorem safeInst_iff {h : Hit} {I : Inst} : SafeInst h I ↔
    ∀ p q : ℕ → ℕ, (∀ k < I.2.length, p k ∈ side I.2 k ∧ q k ∈ side I.2 k) →
      outcome h I.1 I.2.length p = outcome h I.1 I.2.length q := by
  constructor
  · intro H p q hpq
    have := H (fun k => p k) (fun k => (hpq k k.2).1) (fun k => q k) (fun k => (hpq k k.2).2)
    simp only [tableFn] at this
    rw [outcome_congr (y := ext fun k : Fin I.2.length => p k) fun k hk => (ext_lt (fun k : Fin I.2.length => p k) hk).symm, this]
    exact outcome_congr fun k hk => ext_lt (fun k : Fin I.2.length => q k) hk
  · intro H p hp q hq
    refine H _ _ fun k hk => ?_
    rw [ext_lt _ hk, ext_lt _ hk]
    exact ⟨hp ⟨k, hk⟩, hq ⟨k, hk⟩⟩

/-! ### Counting cells -/

/-- Number of cells of the box `C` that rule `r` covers. -/
def covered (n : ℕ) (C : ℕ → List ℕ) (r : Rule) : ℕ :=
  ((List.range n).map fun k => ((C k).filter fun a => decide (a ∈ side r.1 k)).length).prod

/-- Number of cells of the box `C`. -/
def cells (n : ℕ) (C : ℕ → List ℕ) : ℕ := ((List.range n).map fun k => (C k).length).prod

theorem prod_range_eq (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).prod = ∏ k : Fin n, f k := by
  rw [Fin.prod_univ_eq_prod_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

/-- The counting argument of Theorem 3: for disjoint rules, the numbers of covered cells add up to the
number of all cells iff every cell is covered, and to less otherwise. -/
theorem covered_sum {rs : List Rule} {n : ℕ} {C : ℕ → List ℕ} (hC : ∀ k, (C k).Nodup)
    (hv : rs.Pairwise fun r s => ¬ ∃ x, matches' n r x = true ∧ matches' n s x = true) :
    (rs.map (covered n C)).sum ≤ cells n C ∧
    ((∃ x : ℕ → ℕ, (∀ k < n, x k ∈ C k) ∧ ∀ r ∈ rs, matches' n r x = false) ↔
      (rs.map (covered n C)).sum ≠ cells n C) := by
  classical
  let X : Finset (Fin n → ℕ) := Fintype.piFinset fun k => (C k).toFinset
  have hX : X.card = cells n C := by
    simp only [X, Fintype.card_piFinset, cells, prod_range_eq]
    exact Finset.prod_congr rfl fun k _ => List.toFinset_card_of_nodup (hC k)
  have hr : ∀ r : Rule, (X.filter fun x => matches' n r (ext x) = true).card = covered n C r := by
    intro r
    have : (X.filter fun x => matches' n r (ext x) = true) =
        Fintype.piFinset fun k : Fin n => ((C k).filter fun a => decide (a ∈ side r.1 k)).toFinset := by
      ext x
      simp only [X, Finset.mem_filter, Fintype.mem_piFinset, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, matches_iff]
      constructor
      · rintro ⟨h1, h2⟩ k; exact ⟨h1 k, by simpa [ext_apply] using h2 k k.2⟩
      · intro h; exact ⟨fun k => (h k).1, fun k hk => by rw [ext_lt _ hk]; exact (h ⟨k, hk⟩).2⟩
    rw [this, Fintype.card_piFinset, covered, prod_range_eq]
    exact Finset.prod_congr rfl fun k _ => List.toFinset_card_of_nodup ((hC k).filter _)
  have hsum : ∀ rs : List Rule,
      (rs.Pairwise fun r s => ¬ ∃ x, matches' n r x = true ∧ matches' n s x = true) →
      (rs.map (covered n C)).sum = (X.filter fun x => ∃ r ∈ rs, matches' n r (ext x) = true).card := by
    intro rs
    induction rs with
    | nil => intro _; simp
    | cons r rs ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
      rw [List.map_cons, List.sum_cons, ih h2, ← hr, ← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons, exists_eq_or_imp]
        tauto
      · rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨s, hs, hsx⟩ := (Finset.mem_filter.1 hx').2
        exact h1 s hs ⟨_, (Finset.mem_filter.1 hx).2, hsx⟩
  refine ⟨by rw [hsum rs hv, ← hX]; exact Finset.card_filter_le _ _, ?_⟩
  rw [hsum rs hv, ← hX, Ne, Finset.card_filter_eq_iff]
  push Not
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨fun k => x k, by simpa [X] using fun k : Fin n => hx k k.2, fun r hr' => ?_⟩
    rw [matches_congr (y := x) fun k hk => ext_lt _ hk, h r hr']
    simp
  · rintro ⟨x, hx, h⟩
    refine ⟨ext x, fun k hk => ?_, fun r hr' => by simpa using h r hr'⟩
    rw [ext_lt _ hk]
    simpa using Fintype.mem_piFinset.1 hx ⟨k, hk⟩

theorem covered_sum_le {rs : List Rule} {n : ℕ} {C : ℕ → List ℕ} (hC : ∀ k, (C k).Nodup)
    (hv : rs.Pairwise fun r s => ¬ ∃ x, matches' n r x = true ∧ matches' n s x = true) :
    (rs.map (covered n C)).sum ≤ cells n C := (covered_sum hC hv).1

theorem gap_iff {rs : List Rule} {n : ℕ} {C : ℕ → List ℕ} (hC : ∀ k, (C k).Nodup)
    (hv : rs.Pairwise fun r s => ¬ ∃ x, matches' n r x = true ∧ matches' n s x = true) :
    (∃ x : ℕ → ℕ, (∀ k < n, x k ∈ C k) ∧ ∀ r ∈ rs, matches' n r x = false) ↔
      (rs.map (covered n C)).sum ≠ cells n C := (covered_sum hC hv).2

end Staleness
