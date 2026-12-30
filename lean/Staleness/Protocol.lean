import Staleness.Basic

/-!
# Using the results in a cache (Section 6 of the paper)

The properties of the function `f` from Section 3 do not yet say that a cache answers correctly.  This file
states what the cache does after it has built a box or has read some inputs, and proves that the answer is the
outcome of the current input `cur`.
-/

namespace Staleness

open Set

section Protocol

variable {ι : Type*} {D : ι → Type*} {O : Type*}

/-- **Reuse.**  If the box is safe and contains the current input, then *any* point `z` of the box gives the
current outcome.  The cached input may be used as `z` only if it lies in the box itself. -/
theorem reuse_correct {f : (∀ i, D i) → O} {B : ∀ i, Set (D i)} (hB : Safe f B) {cur z : ∀ i, D i}
    (hcur : cur ∈ box B) (hz : z ∈ box B) : f z = f cur :=
  hB z hz cur hcur

/-- The assumption on `z` is needed: a safe box, a current input in it, and a cached input outside it whose
outcome is wrong. -/
theorem reuse_needs_membership :
    ∃ (f : (Unit → ℕ) → Bool) (B : Unit → Set ℕ) (cur cached : Unit → ℕ),
      Safe f B ∧ cur ∈ box B ∧ cached ∉ box B ∧ f cached ≠ f cur := by
  refine ⟨fun x => decide (1 ≤ x ()), fun _ => Icc 1 2, fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq
    have h1 := (hp ()).1
    have h2 := (hq ()).1
    simp [h1, h2]
  · intro i; simp
  · intro h; have := (h ()).1; simp at this
  · simp

open Classical in
/-- The box after the inputs in `S` have been read: their sides shrink to the values that were read. -/
noncomputable def afterRead (B : ∀ i, Set (D i)) (S : Set ι) (cur : ∀ i, D i) : ∀ i, Set (D i) :=
  fun i => if i ∈ S then {cur i} else B i

/-- **Partial refresh.**  Let the inputs in `S` have been read.  Nothing is assumed about their old envelopes: the
values may lie outside.  If the new box is safe and the inputs that were not read lie in their envelopes, every
point of the new box gives the current outcome. -/
theorem refresh_correct {f : (∀ i, D i) → O} {B : ∀ i, Set (D i)} {S : Set ι} {cur z : ∀ i, D i}
    (hsafe : Safe f (afterRead B S cur)) (hcur : ∀ i ∉ S, cur i ∈ B i) (hz : z ∈ box (afterRead B S cur)) :
    f z = f cur := by
  refine hsafe z hz cur fun i => ?_
  by_cases hi : i ∈ S
  · simp [afterRead, hi]
  · simpa [afterRead, hi] using hcur i hi

/-- **One round is enough inside the envelopes.**  If the current input lies in `B` and all essential inputs are
read, the new box is safe. -/
theorem afterRead_safe [Finite ι] {f : (∀ i, D i) → O} {B : ∀ i, Set (D i)} {S : Set ι} {cur : ∀ i, D i}
    (hS : Ess f B ⊆ S) (hcur : cur ∈ box B) : Safe f (afterRead B S cur) := by
  have mem : ∀ {p : ∀ i, D i}, p ∈ box (afterRead B S cur) → p ∈ box B ∧ ∀ i ∈ S, p i = cur i := by
    intro p hp
    have key : ∀ i ∈ S, p i = cur i := fun i hi => by simpa [afterRead, hi] using hp i
    refine ⟨fun i => ?_, key⟩
    by_cases hi : i ∈ S
    · rw [key i hi]; exact hcur i
    · simpa [afterRead, hi] using hp i
  intro p hp q hq
  exact (sufficient_iff f B S).2 hS p (mem hp).1 q (mem hq).1
    fun i hi => ((mem hp).2 i hi).trans ((mem hq).2 i hi).symm

/-- **One round and time.**  Proposition 2 (b) speaks about one box `B`, that is, about one instant.  If the side of an
input that was not read grows from `B` to `B'` while the others are read, reading `Ess(B)` need not be enough for the
later instant, although the current input lies in both boxes: `a ∧ b` with `B = {0,1} × {1}` and `B' = {0,1} × {0,1}`. -/
theorem one_round_needs_one_instant :
    ∃ (f : (Bool → Bool) → Bool) (B B' : Bool → Set Bool) (cur : Bool → Bool),
      (∀ i, B i ⊆ B' i) ∧ Ess f B ⊆ {false} ∧ cur ∈ box B ∧ cur ∈ box B' ∧
        Safe f (afterRead B {false} cur) ∧ ¬ Safe f (afterRead B' {false} cur) := by
  have hE : Ess (fun x : Bool → Bool => x false && x true) (fun i => if i = true then {true} else univ) ⊆ {false} := by
    rintro i ⟨p, hp, q, hq, hpq, hne⟩
    cases i
    · rfl
    · exfalso
      have h1 : p true = true := by simpa using hp true
      have h2 : q true = true := by simpa using hq true
      have h3 := hpq false (by simp)
      exact hne (by simp [h1, h2, h3])
  have hc : (fun _ => true : Bool → Bool) ∈ box (D := fun _ => Bool) (fun i => if i = true then {true} else univ) := by
    intro i; cases i <;> simp
  refine ⟨fun x => x false && x true, fun i => if i = true then {true} else univ, fun _ => univ, fun _ => true,
    fun i => subset_univ _, hE, hc, fun i => mem_univ _, afterRead_safe hE hc, ?_⟩
  intro h
  have := h (fun _ => true) (fun i => by cases i <;> simp [afterRead]) (fun i => !i)
    (fun i => by cases i <;> simp [afterRead])
  simp at this

/-- Keeping the old value of an input that was not read can be wrong even if that input is not essential, namely if
the old value lies outside its envelope: exclusive or, old input `(0,0)`, box `{1} × {0,1}`. -/
theorem old_value_wrong :
    ∃ (f : (Bool → Bool) → Bool) (B : Bool → Set Bool) (old : Bool → Bool),
      Ess f B ⊆ {true} ∧ ∀ cur ∈ box B, f (fun i => if i = true then cur i else old i) ≠ f cur := by
  refine ⟨fun x => xor (x false) (x true), fun i => if i = true then univ else {true}, fun _ => false, ?_, ?_⟩
  · rintro i ⟨p, hp, q, hq, hpq, hne⟩
    cases i
    · exfalso
      have h1 : p false = true := by simpa using hp false
      have h2 : q false = true := by simpa using hq false
      have h3 := hpq true (by simp)
      exact hne (by simp [h1, h2, h3])
    · rfl
  · intro cur hcur
    have h1 : cur false = true := by simpa using hcur false
    cases h : cur true <;> simp [h1, h]

end Protocol

/-! ### One by one can need fewer reads in every case -/

/-- The function `if s then a else b`: all three inputs are essential, yet a strategy that reads one input after the
other never needs more than two reads.  So `Ess(B)` is the smallest *fixed* set, not a bound for adaptive reading. -/
theorem selector :
    ∃ f : (Fin 3 → Bool) → Bool, Ess f (fun _ => univ) = univ ∧
      ∃ s : Strategy (fun _ : Fin 3 => Bool) Bool, s.Correct f (fun _ => univ) ∧
        ∀ x, (s.reads x).ncard ≤ 2 := by
  refine ⟨fun x => if x 0 then x 1 else x 2, ?_, ?_⟩
  · refine eq_univ_of_forall fun i => ?_
    fin_cases i
    · exact ⟨![true, true, false], fun _ => trivial, ![false, true, false], fun _ => trivial, by decide, by decide⟩
    · exact ⟨![true, true, false], fun _ => trivial, ![true, false, false], fun _ => trivial, by decide, by decide⟩
    · exact ⟨![false, false, true], fun _ => trivial, ![false, false, false], fun _ => trivial, by decide, by decide⟩
  · refine ⟨.read 0 fun s => if s then .read 1 fun a => .answer a else .read 2 fun b => .answer b, ?_, ?_⟩
    · intro x _
      cases h : x 0 <;> simp [Strategy.result, h]
    · intro x
      cases h : x 0
      · have : ({0, 2} : Set (Fin 3)).ncard ≤ 2 := (ncard_insert_le _ _).trans (by simp)
        simpa [Strategy.reads, h, insert_comm] using this
      · have : ({0, 1} : Set (Fin 3)).ncard ≤ 2 := (ncard_insert_le _ _).trans (by simp)
        simpa [Strategy.reads, h, insert_comm] using this

/-! ### Lists of boxes can be exponential although a shared diagram is small -/

/-- Outcome of the table with one rule per pair: some pair has both inputs true. -/
def pairs (n : ℕ) (x : Fin n × Bool → Bool) : Bool := decide (∃ i, x (i, false) = true ∧ x (i, true) = true)

/-- Every list of boxes that covers exactly the inputs with outcome `false` has at least `2 ^ n` members. -/
theorem two_pow_le_boxes (n : ℕ) {κ : Type*} [Fintype κ] (R : κ → Fin n × Bool → Set Bool)
    (hR : ∀ x, pairs n x = false ↔ ∃ k, x ∈ box (D := fun _ => Bool) (R k)) : 2 ^ n ≤ Fintype.card κ := by
  classical
  let pt : (Fin n → Bool) → Fin n × Bool → Bool := fun s q => decide (s q.1 = q.2)
  have hpt : ∀ s, pairs n (pt s) = false := by
    intro s
    simp only [pairs, pt, decide_eq_false_iff_not, not_exists]
    intro i
    cases s i <;> simp
  choose g hg using fun s => (hR (pt s)).1 (hpt s)
  have inj : Function.Injective g := by
    intro s s' h
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    -- mix the two points: on pair `i` take both ones
    let m : Fin n × Bool → Bool := fun q => if s q.1 = q.2 then pt s q else pt s' q
    have hm : m ∈ box (D := fun _ => Bool) (R (g s)) := by
      intro q
      by_cases hq : s q.1 = q.2
      · simpa [m, hq] using hg s q
      · have := hg s' q
        rw [← h] at this
        simpa [m, hq] using this
    have h0 : pairs n m = false := (hR m).2 ⟨_, hm⟩
    have h1 : pairs n m = true := by
      simp only [pairs, decide_eq_true_eq]
      refine ⟨i, ?_, ?_⟩ <;> cases h1 : s i <;> cases h2 : s' i <;> simp_all [m, pt]
    simp [h0] at h1
  have := Fintype.card_le_of_injective g inj
  simpa using this

/-! ### Uncertain envelopes, in the situations in which the cache reuses -/

section Conditional

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {D : ι → Type*} {O : Type*}

/-- `U` is the event that the cache answers without reading.  Box, answer and current input are random.  On `U` the box
is safe and the answer is the outcome of a point of the box.  Then a wrong answer on `U` needs an envelope that was
left *on `U`*. -/
theorem wrong_and_reused_le (μ : Measure Ω) (f : (∀ i, D i) → O) (U : Set Ω) (B : Ω → ∀ i, Set (D i))
    (z X : Ω → ∀ i, D i) (hU : ∀ ω ∈ U, Safe f (B ω) ∧ z ω ∈ box (B ω)) :
    μ (U ∩ {ω | f (X ω) ≠ f (z ω)}) ≤ ∑ i, μ (U ∩ {ω | X ω i ∉ B ω i}) := by
  refine (measure_mono (t := ⋃ i, U ∩ {ω | X ω i ∉ B ω i}) ?_).trans (measure_iUnion_fintype_le μ _)
  rintro ω ⟨hω, hne⟩
  by_contra hcon
  simp only [mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hcon
  exact hne ((hU ω hω).1 _ (fun i => hcon i hω) _ (hU ω hω).2)

/-- The same bound for the conditional probability given reuse, `P(wrong | U) ≤ ∑ P(input i left its envelope | U)`. -/
theorem wrong_given_reused_le (μ : Measure Ω) (f : (∀ i, D i) → O) {U : Set Ω} (hmeas : MeasurableSet U)
    (B : Ω → ∀ i, Set (D i)) (z X : Ω → ∀ i, D i) (hU : ∀ ω ∈ U, Safe f (B ω) ∧ z ω ∈ box (B ω)) :
    μ[|U] {ω | f (X ω) ≠ f (z ω)} ≤ ∑ i, μ[|U] {ω | X ω i ∉ B ω i} := by
  simp only [cond_apply hmeas, ← Finset.mul_sum]
  gcongr
  exact wrong_and_reused_le μ f U B z X hU

end Conditional

end Staleness
