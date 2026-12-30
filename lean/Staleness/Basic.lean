import Mathlib

/-!
# Safe reuse, essential inputs and lifetimes (Sections 2 and 3 of the paper)

`ι` is the finite set of inputs, `D i` the domain of input `i`, `O` the set of outcomes and
`f : (∀ i, D i) → O` the total function defined by a decision table.  A box is given by its sides
`B : ∀ i, Set (D i)`.
-/

namespace Staleness

open Set

section Safe

variable {ι : Type*} {D : ι → Type*} {O : Type*}

/-- The points of a box: the product of its sides. -/
def box (B : ∀ i, Set (D i)) : Set (∀ i, D i) := {x | ∀ i, x i ∈ B i}

/-- Definition 1. `f` is constant on the box. -/
def Safe (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) : Prop :=
  ∀ p ∈ box B, ∀ q ∈ box B, f p = f q

/-- Definition 2. Input `i` is essential: two points of the box that differ only in input `i` have
different outcomes. -/
def Essential (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (i : ι) : Prop :=
  ∃ p ∈ box B, ∃ q ∈ box B, (∀ j, j ≠ i → p j = q j) ∧ f p ≠ f q

/-- The set of essential inputs. -/
def Ess (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) : Set ι := {i | Essential f B i}

/-- Reading the inputs in `S` settles the outcome, whatever values are read. -/
def Sufficient (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (S : Set ι) : Prop :=
  ∀ p ∈ box B, ∀ q ∈ box B, (∀ i ∈ S, p i = q i) → f p = f q

/-- **Proposition 1.**  All that is known about the current input is that it lies in `B`.  The outcome
can be determined (one answer `o` is right for every possible current input) iff `B` is safe.
Extra assumption: the box is not empty.  It contains the current input, so this always holds. -/
theorem prop_safe (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (hB : (box B).Nonempty) :
    (∃ o, ∀ x ∈ box B, f x = o) ↔ Safe f B := by
  constructor
  · rintro ⟨o, h⟩ p hp q hq
    rw [h p hp, h q hq]
  · intro h
    obtain ⟨x, hx⟩ := hB
    exact ⟨f x, fun y hy => h y hy x hx⟩

/-- The form used in the proof of Proposition 1: for a cached input `x` in the box, the cached outcome
is the current one for every possible current input iff the box is safe. -/
theorem prop_safe_cached (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {x : ∀ i, D i} (hx : x ∈ box B) :
    (∀ y ∈ box B, f y = f x) ↔ Safe f B :=
  ⟨fun h p hp q hq => (h p hp).trans (h q hq).symm, fun h y hy => h y hy x hx⟩

/-- Changing `p` into `q` one input at a time. -/
theorem eq_of_agree_on_ess [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {p q : ∀ i, D i}
    (hp : p ∈ box B) (hq : q ∈ box B) (h : ∀ i ∈ Ess f B, p i = q i) : f p = f q := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, f (fun i => if i ∈ s then q i else p i) = f p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih]
      by_contra hne
      have hmem : ∀ t : Finset ι, (fun i => if i ∈ t then q i else p i) ∈ box B := by
        intro t i
        by_cases hi : i ∈ t
        · simpa [hi] using hq i
        · simpa [hi] using hp i
      have hess : a ∈ Ess f B := by
        refine ⟨_, hmem (insert a s), _, hmem s, ?_, hne⟩
        intro j hj
        simp [Finset.mem_insert, hj]
      apply hne
      congr 1
      funext j
      by_cases hj : j = a
      · subst hj
        simp [ha, h j hess]
      · simp [Finset.mem_insert, hj]
  have := key Finset.univ
  simpa using this.symm

/-- **Theorem 1 (Unique smallest refresh set), first part.** -/
theorem sufficient_iff [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (S : Set ι) :
    Sufficient f B S ↔ Ess f B ⊆ S := by
  constructor
  · rintro h i ⟨p, hp, q, hq, hpq, hne⟩
    by_contra hi
    exact hne (h p hp q hq fun j hj => hpq j fun e => hi (e ▸ hj))
  · intro h p hp q hq hpq
    exact eq_of_agree_on_ess f B hp hq fun i hi => hpq i (h hi)

/-- **Theorem 1, second part.** `Ess f B` is the least sufficient set. -/
theorem ess_isLeast [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) :
    IsLeast {S | Sufficient f B S} (Ess f B) :=
  ⟨(sufficient_iff f B _).2 Subset.rfl, fun S hS => (sufficient_iff f B S).1 hS⟩

/-- **Theorem 1, second part.** It is the only sufficient set that is minimal. -/
theorem ess_unique_minimal [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (S : Set ι) :
    Minimal (Sufficient f B) S ↔ S = Ess f B := by
  constructor
  · intro h
    exact Subset.antisymm (h.2 (ess_isLeast f B).1 ((ess_isLeast f B).2 h.1)) ((ess_isLeast f B).2 h.1)
  · rintro rfl
    exact ⟨(ess_isLeast f B).1, fun S hS _ => (ess_isLeast f B).2 hS⟩

open Classical in
/-- **Theorem 1, third part.** For all positive read costs, every other sufficient set costs more. -/
theorem ess_cheapest [Fintype ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (c : ι → ℝ)
    (hc : ∀ i, 0 < c i) (S : Finset ι) (hS : Sufficient f B (S : Set ι)) (hne : (S : Set ι) ≠ Ess f B) :
    ∑ i ∈ Finset.univ.filter (· ∈ Ess f B), c i < ∑ i ∈ S, c i := by
  have hsub := (sufficient_iff f B _).1 hS
  obtain ⟨j, hj, hj'⟩ : ∃ j ∈ S, j ∉ Ess f B := by
    by_contra hcon
    push Not at hcon
    exact hne (Subset.antisymm (fun i hi => hcon i hi) hsub)
  refine Finset.sum_lt_sum_of_subset (i := j) ?_ hj ?_ (hc j) fun i _ _ => (hc i).le
  · intro i hi
    exact hsub (by simpa using hi)
  · simpa using hj'

/-- `B` is safe iff no input is essential. -/
theorem safe_iff_ess_empty [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) :
    Safe f B ↔ Ess f B = ∅ := by
  rw [← subset_empty_iff, ← sufficient_iff]
  simp [Safe, Sufficient]

/-! ### Corollary 1 -/

/-- The box after input `i` has been read with result `v`. -/
def read [DecidableEq ι] (B : ∀ i, Set (D i)) (i : ι) (v : D i) : ∀ i, Set (D i) :=
  Function.update B i {v}

theorem mem_box_read [DecidableEq ι] {B : ∀ i, Set (D i)} {i : ι} {v : D i} (hv : v ∈ B i)
    {x : ∀ i, D i} : x ∈ box (read B i v) ↔ x ∈ box B ∧ x i = v := by
  constructor
  · intro h
    have hi : x i = v := by simpa [read] using h i
    refine ⟨fun j => ?_, hi⟩
    by_cases hj : j = i
    · subst hj; rw [hi]; exact hv
    · simpa [read, hj] using h j
  · rintro ⟨h, hi⟩ j
    by_cases hj : j = i
    · subst hj; simp [read, hi]
    · simpa [read, hj] using h j

/-- **Corollary 1 (a), essential inputs.** Reading a non-essential input does not change them. -/
theorem ess_read [Finite ι] [DecidableEq ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {i : ι}
    (hi : i ∉ Ess f B) {v : D i} (hv : v ∈ B i) : Ess f (read B i v) = Ess f B := by
  ext j
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨p, ((mem_box_read hv).1 hp).1, q, ((mem_box_read hv).1 hq).1, h⟩
  · rintro ⟨p, hp, q, hq, hpq, hne⟩
    have hji : j ≠ i := fun e => hi (e ▸ ⟨p, hp, q, hq, hpq, hne⟩)
    have hup : ∀ x ∈ box B, Function.update x i v ∈ box B := by
      intro x hx k
      by_cases hk : k = i
      · subst hk; simpa using hv
      · simpa [hk] using hx k
    have hf : ∀ x ∈ box B, f (Function.update x i v) = f x := by
      intro x hx
      refine eq_of_agree_on_ess f B (hup x hx) hx fun k hk => ?_
      have : k ≠ i := fun e => hi (e ▸ hk)
      simp [this]
    refine ⟨Function.update p i v, (mem_box_read hv).2 ⟨hup p hp, by simp⟩,
      Function.update q i v, (mem_box_read hv).2 ⟨hup q hq, by simp⟩, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · simpa [hki] using hpq k hk
    · rwa [hf p hp, hf q hq]

/-- **Corollary 1 (a), safety.** Reading a non-essential input does not change safety. -/
theorem safe_read [Finite ι] [DecidableEq ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {i : ι}
    (hi : i ∉ Ess f B) {v : D i} (hv : v ∈ B i) : Safe f (read B i v) ↔ Safe f B := by
  rw [safe_iff_ess_empty, safe_iff_ess_empty, ess_read f B hi hv]

/-- A deterministic strategy that reads inputs one by one: it either answers or reads an input and
continues in a way that may depend on the value. -/
inductive Strategy (D : ι → Type*) (O : Type*)
  | answer (o : O) : Strategy D O
  | read (i : ι) (next : D i → Strategy D O) : Strategy D O

namespace Strategy

/-- The answer for the current input `x`. -/
def result : Strategy D O → (∀ i, D i) → O
  | answer o, _ => o
  | read i next, x => (next (x i)).result x

/-- The inputs that are read when the current input is `x`. -/
def reads : Strategy D O → (∀ i, D i) → Set ι
  | answer _, _ => ∅
  | read i next, x => insert i ((next (x i)).reads x)

/-- The strategy gives the right outcome for every possible current input. -/
def Correct (s : Strategy D O) (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) : Prop :=
  ∀ x ∈ box B, s.result x = f x

theorem result_eq (s : Strategy D O) {p q : ∀ i, D i} (h : ∀ i ∈ s.reads p, p i = q i) :
    s.result p = s.result q := by
  induction s with
  | answer o => rfl
  | read i next ih =>
    have hi : p i = q i := h i (by simp [reads])
    have := ih (p i) fun j hj => h j (by simp [reads, hj])
    simpa [result, ← hi] using this

end Strategy

/-- **Corollary 1 (b).** For each essential input there is a current input for which every correct
strategy reads it. -/
theorem essential_unavoidable (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {i : ι} (hi : i ∈ Ess f B) :
    ∃ p ∈ box B, ∀ s : Strategy D O, s.Correct f B → i ∈ s.reads p := by
  obtain ⟨p, hp, q, hq, hpq, hne⟩ := hi
  refine ⟨p, hp, fun s hs => ?_⟩
  by_contra hr
  have := s.result_eq (p := p) (q := q) fun j hj => hpq j fun e => hr (e ▸ hj)
  exact hne ((hs p hp).symm.trans (this.trans (hs q hq)))

/-! ### Atoms: replacing each envelope by the atoms that it meets -/

/-- Section 2, "Cells" and "Envelopes".  `atom i` maps a value to its atom, and the table function `f`
depends only on atoms.  Then safety for envelopes `E` is safety for the box of atoms they meet. -/
theorem safe_atoms {A : ι → Type*} (atom : ∀ i, D i → A i) (g : (∀ i, A i) → O)
    (E : ∀ i, Set (D i)) :
    Safe (fun x => g fun i => atom i (x i)) E ↔ Safe g (fun i => atom i '' E i) := by
  constructor
  · intro h p hp q hq
    choose p' hp' ep using hp
    choose q' hq' eq using hq
    simpa [ep, eq] using h p' hp' q' hq'
  · intro h p hp q hq
    exact h _ (fun i => ⟨_, hp i, rfl⟩) _ fun i => ⟨_, hq i, rfl⟩

/-- The same for the essential inputs. -/
theorem ess_atoms {A : ι → Type*} (atom : ∀ i, D i → A i) (g : (∀ i, A i) → O)
    (E : ∀ i, Set (D i)) :
    Ess (fun x => g fun i => atom i (x i)) E = Ess g (fun i => atom i '' E i) := by
  classical
  ext i
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hne⟩
    exact ⟨_, fun i => ⟨_, hp i, rfl⟩, _, fun i => ⟨_, hq i, rfl⟩, fun j hj => by
      simp only [hpq j hj], hne⟩
  · rintro ⟨p, hp, q, hq, hpq, hne⟩
    choose p' hp' ep using hp
    choose q' hq' eq using hq
    refine ⟨p', hp', fun j => if j = i then q' j else p' j, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst hj; simpa using hq' j
      · simpa [hj] using hp' j
    · intro j hj; simp [hj]
    · have h1 : (fun j => atom j (p' j)) = p := funext ep
      have h2 : (fun j => atom j (if j = i then q' j else p' j)) = q := by
        funext j
        by_cases hj : j = i
        · simp [hj, eq]
        · simp [hj, ep, hpq j hj]
      simpa [h1, h2] using hne

end Safe

/-! ### Theorem 2: the lifetime of a decision -/

section Lifetime

open scoped ENNReal NNReal

variable {ι : Type*} {D : ι → Type*} {O : Type*}

/-- `ρ_i(M)`, the infimum of the times at which the envelope meets `M`, in `[0, ∞]`.  It is `∞` if the
envelope never meets `M`. -/
noncomputable def reach {X : Type*} (E : ℝ≥0 → Set X) (M : Set X) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : (E t ∩ M).Nonempty), (t : ℝ≥0∞)

/-- The lifetime `T = min_j max_i ρ_i(R^j_i)`.  Without any box it is `∞`. -/
noncomputable def lifetime {κ : Type*} (E : ∀ i, ℝ≥0 → Set (D i)) (R : κ → ∀ i, Set (D i)) : ℝ≥0∞ :=
  ⨅ j, ⨆ i, reach (E i) (R j i)

/-- The outcome `o` is certain at time `t`: every possible current input has it. -/
def CertainAt (f : (∀ i, D i) → O) (E : ∀ i, ℝ≥0 → Set (D i)) (o : O) (t : ℝ≥0) : Prop :=
  ∀ y ∈ box (fun i => E i t), f y = o

/-- **Theorem 2 (Lifetime).** The envelopes grow, and the boxes `R j` cover exactly the points whose
outcome differs from `f x`.  The outcome is certain at every time before `T` and uncertain at every
time after `T`. -/
theorem lifetime_spec {κ : Type*} (f : (∀ i, D i) → O) (x : ∀ i, D i)
    (E : ∀ i, ℝ≥0 → Set (D i)) (hE : ∀ i, Monotone (E i)) (R : κ → ∀ i, Set (D i))
    (hR : ∀ y, f y ≠ f x ↔ ∃ j, y ∈ box (R j)) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < lifetime E R → CertainAt f E (f x) t) ∧
    (∀ t : ℝ≥0, lifetime E R < t → ¬ CertainAt f E (f x) t) := by
  constructor
  · intro t ht y hy
    by_contra hne
    obtain ⟨j, hj⟩ := (hR y).1 hne
    have h1 : (t : ℝ≥0∞) < ⨆ i, reach (E i) (R j i) := lt_of_lt_of_le ht (iInf_le _ j)
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 h1
    exact absurd (iInf₂_le (f := fun (t : ℝ≥0) (_ : (E i t ∩ R j i).Nonempty) => (t : ℝ≥0∞))
      t ⟨y i, hy i, hj i⟩) (not_le.2 hi)
  · intro t ht hc
    obtain ⟨j, hj⟩ := iInf_lt_iff.1 ht
    have hmeet : ∀ i, (E i t ∩ R j i).Nonempty := by
      intro i
      have h1 : reach (E i) (R j i) < t := lt_of_le_of_lt (le_iSup (fun i => reach (E i) (R j i)) i) hj
      obtain ⟨s, hs⟩ := iInf_lt_iff.1 h1
      obtain ⟨⟨z, hz, hz'⟩, hst⟩ := iInf_lt_iff.1 hs
      exact ⟨z, hE i (by exact_mod_cast hst.le) hz, hz'⟩
    choose y hy hy' using hmeet
    exact (hR y).2 ⟨j, hy'⟩ (hc y hy)

/-- If the cached input lies in the envelopes, "certain" is the same as "the box is safe". -/
theorem certainAt_iff_safe (f : (∀ i, D i) → O) (x : ∀ i, D i) (E : ∀ i, ℝ≥0 → Set (D i)) (t : ℝ≥0)
    (hx : ∀ i, x i ∈ E i t) : CertainAt f E (f x) t ↔ Safe f (fun i => E i t) :=
  prop_safe_cached f _ hx

/-- "If there are none, the lifetime is infinite." -/
theorem lifetime_empty {κ : Type*} [IsEmpty κ] (E : ∀ i, ℝ≥0 → Set (D i)) (R : κ → ∀ i, Set (D i)) :
    lifetime E R = ⊤ := by simp [lifetime]

/-- For finitely many boxes the infimum is a minimum, as written in the paper. -/
theorem lifetime_attained {κ : Type*} [Finite κ] [Nonempty κ] (E : ∀ i, ℝ≥0 → Set (D i))
    (R : κ → ∀ i, Set (D i)) : ∃ j, lifetime E R = ⨆ i, reach (E i) (R j i) := by
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j => ⨆ i, reach (E i) (R j i))
  exact ⟨j, hj.symm⟩

end Lifetime

/-! ### "Uncertain envelopes": the union bound -/

section Union

open MeasureTheory

/-- Section 3, "Uncertain envelopes".  `X` is the random current input and `x` the cached one.  If each
`X i` leaves its side with probability at most `α i` and the box is safe, the reused outcome is wrong
with probability at most `∑ α i`. -/
theorem wrong_reuse_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι] {D : ι → Type*}
    {O : Type*} (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (hB : Safe f B) {x : ∀ i, D i}
    (hx : x ∈ box B) (X : Ω → ∀ i, D i) (α : ι → ENNReal) (hα : ∀ i, μ {ω | X ω i ∉ B i} ≤ α i) :
    μ {ω | f (X ω) ≠ f x} ≤ ∑ i, α i := by
  calc μ {ω | f (X ω) ≠ f x} ≤ μ (⋃ i, {ω | X ω i ∉ B i}) := by
        refine measure_mono fun ω hω => ?_
        by_contra hcon
        simp only [mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hcon
        exact hω (hB _ hcon _ hx)
    _ ≤ ∑ i, μ {ω | X ω i ∉ B i} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ i, α i := Finset.sum_le_sum fun i _ => hα i

end Union

end Staleness
