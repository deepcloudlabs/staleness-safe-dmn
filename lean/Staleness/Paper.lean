import Staleness.GraphAlg
import Staleness.Protocol

/-!
# The theorems of the paper

This file repeats every numbered statement of the paper in one place, in the order of the paper.  The
proofs refer to the files in which the work is done.  Deviations from the wording of the paper are marked
with "Assumption" and are explained in `README.md`.
-/

namespace Staleness.Paper

open Set
open scoped ENNReal NNReal

section Section3

variable {ι : Type*} {D : ι → Type*} {O : Type*}

/-- **Proposition 1.** If all that is known about the current input is that it lies in `B`, then the
outcome can be determined if and only if `B` is safe.
Assumption: `B` is not empty (it contains the current input). -/
theorem proposition_1 (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (hB : (box B).Nonempty) :
    (∃ o, ∀ x ∈ box B, f x = o) ↔ Safe f B :=
  prop_safe f B hB

/-- **Proposition 1, second part.** In that case the outcome of every point of `B` is the current one.  The cached
outcome may be reused if the cached input lies in `B`; `reuse_needs_membership` shows that this cannot be dropped. -/
theorem proposition_1_reuse (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (hB : Safe f B) {cur : ∀ i, D i}
    (hcur : cur ∈ box B) : ∀ z ∈ box B, f z = f cur :=
  fun _ hz => reuse_correct hB hcur hz

open Classical in
/-- **Theorem 1 (Unique smallest refresh set).** `S` is sufficient for `B` if and only if `Ess(B) ⊆ S`.
Hence `Ess(B)` is the unique smallest sufficient set, and the cheapest one for all positive read
costs. -/
theorem theorem_1 [Fintype ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) :
    (∀ S : Set ι, Sufficient f B S ↔ Ess f B ⊆ S) ∧
    IsLeast {S | Sufficient f B S} (Ess f B) ∧
    (∀ S : Set ι, Minimal (Sufficient f B) S ↔ S = Ess f B) ∧
    ∀ c : ι → ℝ, (∀ i, 0 < c i) → ∀ S : Finset ι, Sufficient f B (S : Set ι) → (S : Set ι) ≠ Ess f B →
      ∑ i ∈ Finset.univ.filter (· ∈ Ess f B), c i < ∑ i ∈ S, c i :=
  ⟨sufficient_iff f B, ess_isLeast f B, ess_unique_minimal f B, ess_cheapest f B⟩

/-- "In particular, `B` is safe if and only if `Ess(B) = ∅`." -/
theorem safe_iff [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) : Safe f B ↔ Ess f B = ∅ :=
  safe_iff_ess_empty f B

/-- **Corollary 1 (a).** Reading an input outside `Ess(B)` never helps: whatever value `v` is read, it
changes neither safety nor the essential inputs. -/
theorem corollary_1a [Finite ι] [DecidableEq ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {i : ι}
    (hi : i ∉ Ess f B) {v : D i} (hv : v ∈ B i) :
    (Safe f (read B i v) ↔ Safe f B) ∧ Ess f (read B i v) = Ess f B :=
  ⟨safe_read f B hi hv, ess_read f B hi hv⟩

/-- **Corollary 1 (b).** For each `i ∈ Ess(B)` there is a current input in `B` for which no correct
strategy can avoid reading `i`, even if it reads inputs one by one. -/
theorem corollary_1b (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) {i : ι} (hi : i ∈ Ess f B) :
    ∃ p ∈ box B, ∀ s : Strategy D O, s.Correct f B → i ∈ s.reads p :=
  essential_unavoidable f B hi

/-- **Proposition 2 (Refresh).** The inputs in `S` have been read, and `afterRead B S cur` is `B` with these sides
replaced by the values that were read.  (a) If the inputs that were not read lie in their envelopes and the new box
is safe, every point of it gives the current outcome, even if a value that was read lies outside its envelope.
(b) If all inputs lie in their envelopes and `Ess(B) ⊆ S`, the new box is safe. -/
theorem proposition_2 [Finite ι] (f : (∀ i, D i) → O) (B : ∀ i, Set (D i)) (S : Set ι) (cur : ∀ i, D i) :
    ((∀ i ∉ S, cur i ∈ B i) → Safe f (afterRead B S cur) → ∀ z ∈ box (afterRead B S cur), f z = f cur) ∧
    (cur ∈ box B → Ess f B ⊆ S → Safe f (afterRead B S cur)) :=
  ⟨fun hcur hsafe _ hz => refresh_correct hsafe hcur hz, fun hcur hS => afterRead_safe hS hcur⟩

/-- **Theorem 2 (Lifetime).** Let `T = min_j max_i ρ_i(R^j_i)`.  The outcome `o = f(x)` is certain at every
time `t < T` and uncertain at every time `t > T`. -/
theorem theorem_2 {κ : Type*} (f : (∀ i, D i) → O) (x : ∀ i, D i) (E : ∀ i, ℝ≥0 → Set (D i))
    (hE : ∀ i, Monotone (E i)) (R : κ → ∀ i, Set (D i)) (hR : ∀ y, f y ≠ f x ↔ ∃ j, y ∈ box (R j)) :
    (∀ t : ℝ≥0, (t : ℝ≥0∞) < lifetime E R → CertainAt f E (f x) t) ∧
    (∀ t : ℝ≥0, lifetime E R < t → ¬ CertainAt f E (f x) t) :=
  lifetime_spec f x E hE R hR

end Section3

/-! ### Section 4 -/

/-- **Theorem 3.** For tables with hit policy Unique, safety of a box and `Ess(B)` can be computed in
polynomial time. -/
theorem theorem_3 :
    (∃ s : Inst → Bool, PolyTime s ∧
      ∀ I, Valid .unique I.1 I.2.length → (s I = true ↔ SafeInst .unique I)) ∧
    ∃ e : Inst → List ℕ, PolyTime e ∧
      ∀ I, Valid .unique I.1 I.2.length → ∀ i : Fin I.2.length, (i : ℕ) ∈ e I ↔ i ∈ EssInst .unique I :=
  ⟨unique_safe_polyTime, unique_ess_polyTime⟩

/-- **Theorem 4.** Deciding whether a box is safe is coNP-complete for each of the hit policies Any, First
and Priority.  This holds for Boolean inputs and tables with only two outcomes. -/
theorem theorem_4 (h : Hit) (hh : h = .any ∨ h = .first ∨ h = .priority) :
    CoNPComplete (SAFE h) ∧ CoNPComplete (fun I => Simple I ∧ SAFE h I) ∧
    ∀ I, Simple I → ∀ x, outcome h I.1 I.2.length x = 0 ∨ outcome h I.1 I.2.length x = 1 :=
  ⟨safe_coNPComplete h hh, safe_coNPComplete_simple h hh, fun _ hI x => simple_two_outcomes hI x⟩

/-- **The remark after Theorem 4.** A polynomial-time rewriting from Any, First or Priority into Unique
that keeps inputs and outcomes would imply P = NP. -/
theorem remark_4 (h : Hit) (hh : h = .any ∨ h = .first ∨ h = .priority) (g : Table × ℕ → Table)
    (hg : PolyTime g) (hgs : ∀ T n, Valid h T n → Valid .unique (g (T, n)) n ∧
      ∀ x, outcome .unique (g (T, n)) n x = outcome h T n x) :
    ∀ (α : Type) [Enc α] (L : α → Prop), InNP L ↔ InP L :=
  rewriting_implies_P_eq_NP h hh g hg hgs

/-! ### Section 5 -/

/-- **Theorem 5 (a).** `Ess(B) ⊆ Êss(B)`, so `Êss(B)` is sufficient for `B`, and `B` is safe if it is
empty.  The tables may be arbitrary functions. -/
theorem theorem_5a {ι V : Type*} [Finite ι] (d : V) (ns : List (Graph.Node ι V)) (B : ι → Set V) :
    Ess (D := fun _ => V) (Graph.top d ns) B ⊆ Graph.hatEss d ns B ∧
    Sufficient (D := fun _ => V) (Graph.top d ns) B (Graph.hatEss d ns B) ∧
    (Graph.hatEss d ns B = ∅ → Safe (D := fun _ => V) (Graph.top d ns) B) :=
  ⟨Graph.ess_subset_hatEss d ns B, Graph.hatEss_sufficient d ns B, Graph.safe_of_hatEss_empty d ns B⟩

/-- **Theorem 5 (b).** If each free input and each intermediate outcome is used in only one place, then
`Êss(B) = Ess(B)`.
Assumption: `B` is not empty (it contains the current input).  `Graph.empty_box_counterexample` shows
that the statement is false without it. -/
theorem theorem_5b {ι V : Type*} (d : V) (ns : List (Graph.Node ι V)) (hu : Graph.UsedOnce ns)
    (B : ι → Set V) (hB : (box (D := fun _ => V) B).Nonempty) :
    Graph.hatEss d ns B = Ess (D := fun _ => V) (Graph.top d ns) B :=
  Graph.hatEss_eq_ess d ns hu B hB

/-- **Theorem 5 (c).** If all tables have hit policy Unique, `Êss(B)` can be computed in polynomial
time. -/
theorem theorem_5c : ∃ e : GInst → List ℕ, PolyTime e ∧ ∀ I, GValid I →
    ∀ i : Fin I.2.length, (i : ℕ) ∈ e I ↔ i ∈ Graph.hatEss 0 (absGraph I) (boxOf I.2) :=
  hatEss_polyTime

/-- **Theorem 5 (d).** Deciding whether a box is safe for a DRG is coNP-complete, even if all tables are
Unique and have at most three inputs. -/
theorem theorem_5d : CoNPComplete GSAFE ∧
    CoNPComplete fun I : GInst => (∀ nd ∈ I.1, nd.2.length ≤ 3) ∧ GSAFE I :=
  ⟨graph_safe_coNPComplete, graph_safe_coNPComplete_three⟩

end Staleness.Paper
