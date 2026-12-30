# Machine-checked proofs

Lean 4 proofs of all numbered statements of the paper: Propositions 1 and 2, Theorem 1, Corollary 1, and Theorems 2 to 5. Every statement is repeated in the order of the paper in [Staleness/Paper.lean](Staleness/Paper.lean). Start reading there.

Versions: Lean 4.37.1, Mathlib v4.37.1. The exact commits are in `lake-manifest.json`.

## Statements

| Paper | Lean (`Staleness.Paper.…`) | Compared with the paper |
|---|---|---|
| Proposition 1, first part | `proposition_1` | The outcome can be determined iff the box is safe. Non-empty by definition, see correction 1 |
| Proposition 1, second part | `proposition_1_reuse` | Every point of a safe box has the outcome of the current input |
| Proposition 2 (a), (b) | `proposition_2` | Same. `afterRead` keeps the values read, the paper their atoms (`safe_atoms`) |
| Theorem 1 | `theorem_1` | Same |
| Corollary 1 (a), (b) | `corollary_1a`, `corollary_1b` | Same. Strategies are deterministic |
| Theorem 2 | `theorem_2` | Same, also for infinitely many boxes R^j |
| Theorem 3 | `theorem_3` | Same |
| Theorem 4 | `theorem_4` | Same |
| Remark after Theorem 4 (P = NP) | `remark_4` | Same |
| Theorem 5 (a) | `theorem_5a` | Same, for arbitrary functions as tables |
| Theorem 5 (b) | `theorem_5b` | Same, the box is non-empty by definition, see correction 2 |
| Theorem 5 (c), (d) | `theorem_5c`, `theorem_5d` | Same |

### Existence of an outcome and correctness of a cached one

These are two statements, and the first version of the paper mixed them up in a proof.

```
theorem proposition_1 (f) (B) (hB : (box B).Nonempty) : (∃ o, ∀ x ∈ box B, f x = o) ↔ Safe f B
theorem proposition_1_reuse (f) (B) (hB : Safe f B) {cur} (hcur : cur ∈ box B) : ∀ z ∈ box B, f z = f cur
```

The first says that one answer is right for every possible current input. The second says which inputs may be evaluated to get it. A cached input may be used if it lies in the box. `reuse_needs_membership` proves that this assumption cannot be dropped, and `old_value_wrong` proves the same for old values after a partial refresh.

### Unnumbered claims

| Claim | Lean |
|---|---|
| Envelopes may be replaced by the atoms they meet (Sect. 2) | `safe_atoms`, `ess_atoms` |
| "If s then a else b": three essential inputs, two reads are always enough (Sect. 3) | `selector` |
| "a and b": if the envelope of b grows while a is read, one round is not enough (Sect. 6) | `one_round_needs_one_instant` |
| Exclusive or with the old value is wrong for every current input (Sect. 3) | `old_value_wrong` |
| P(wrong and reused) ≤ Σ P(reused and input i left its envelope), box and answer random | `wrong_and_reused_le` |
| P(wrong given reused) ≤ Σ P(input i left its envelope given reused) (Sect. 3) | `wrong_given_reused_le` |
| Every list of boxes needs at least 2^k null boxes for the table with k pairs (Sect. 4) | `two_pow_le_boxes` |

`wrong_reuse_le` is an older bound for one fixed box and an unconditional probability. The paper uses `wrong_given_reused_le`.

## Corrections

The formalisation showed that two statements need a non-empty box. The definition of a box in Sect. 2 of the paper now says so. In Lean it is an explicit assumption.

1. **Proposition 1 needs a non-empty box.** If no input is possible, every answer is vacuously right.
2. **Theorem 5 (b) needs a non-empty box.** Without it the statement is false. If the side of an unused input is empty, pair propagation can report another input although no input is essential. `Graph.empty_box_counterexample` proves this.

The box in the paper always contains the current input, so no result was affected. Theorem 5 (a), (c) and (d) do not need this assumption.

## Modelling decisions

**Polynomial time.** Mathlib has no complexity classes that could be used here, so `Machine.lean` defines them. Data are binary trees. Programs are written in a small WHILE language with pairing, projections, case distinction and loops. Every step costs at least the size of the data it copies, so a program cannot build large data cheaply. The size is that of the unfolded tree: a subtree that occurs twice is counted twice, there is no discount for sharing. After t repetitions of x := (x, x) the size and the cost exceed 2^t (`Run.size_le`: size of the output ≤ time). There is no built-in equality test for trees, it is a program with loops. P, NP (certificates are bit lists of polynomial length), coNP, reductions and coNP-completeness are defined on top of this. That this model and Turing machines define the same classes is a standard result. **It is not proved here.** The reason in short: a Turing machine stores a tree as a string of the length of its size and simulates one step by copying and comparing strings, which takes polynomial time in the current size. As every step costs at least the size of the data it copies, sizes are bounded by the total cost, so a program of polynomial cost is simulated in polynomial time. In the other direction, a tape is a pair of lists, and one step of the machine changes the ends of these lists in a constant number of steps, plus the cost of copying them, which is at most their size.

**No assumption about SAT.** Hardness does not rest on an assumed NP-complete problem. `CookLevin.lean` proves that every problem in NP, in the sense above, reduces to satisfiability with three literals per clause (`sat3_hard`). `sat3_inNP` shows that this problem is in NP.

**Sizes.** The paper measures sizes in atoms. Atoms, inputs, outputs and nodes are numbers, written in unary. This does not make the problems easier: an instance lists all its rules and the atoms of each test, so numbers that are numbered consecutively are not larger than the instance. Nothing is lost if they are numbered consecutively. The hardness results need only the atoms 0 and 1 and outcomes up to 2. The cell counts of Theorem 3 can be exponential, so the algorithm computes them in binary.

**Tables.** Theorems 3, 4 and 5 (c), (d) are about tables whose tests are finite lists of atoms, as in Sect. 2. The outcome `null` is the number 0. The lemmas `outcome_unique`, `outcome_any`, `outcome_first`, `outcome_priority` and `outcome_default` show that `outcome` is what Sect. 2 describes. Under Priority, every output must occur in the priority order.

**Decision problems.** An instance is accepted if the box is non-empty, the table (or graph) is legal for its hit policy, and the box is safe. Legality is checked in polynomial time. The paper states the problems for legal tables (a promise). The Lean language also decides illegal codes: it rejects them. As legality is decidable in polynomial time, both versions have the same complexity.

**Lifetime.** Time is a non-negative real number. ρ and T may be infinite. For finitely many boxes the infimum in T is a minimum (`lifetime_attained`). The infimum of the empty set is infinite, so a region that is never reached does not limit the lifetime. The envelopes must grow with time, which is an assumption of the theorem. The theorem says nothing about t = T, where both cases occur.

## Where the proofs differ from the paper

* *Theorem 3.* The counting of cells is the one of the paper. It is applied to pairs of related points instead of a widened box, so that one algorithm serves Theorems 3 and 5 (c). Both test the same property. Let r be a rule and let input i vary. The points related to a point of r ∩ B (equal except in input i) are exactly the points of r ∩ B with side i widened to B_i. This product contains a gap iff the rules cover fewer of its cells than it has.
* *Theorem 4.* The reduction starts from unsatisfiability of a CNF formula, which is the same as tautology of the negated formula in DNF. A fresh input with a rule of its own ensures that outcome 1 occurs. The paper uses a satisfiable term for this. Contradictory terms are removed as in the paper.
* *Theorem 5 (d).* The fresh input comes first in the chain instead of last. The outcomes false and true are the numbers 1 and 2, because 0 is `null`. So outcome 0 of the paper is 1 in Lean and outcome 1 is 2. Clauses with a literal and its negation never become false, and the Lean version handles them in the table of the clause instead of dropping them first.

## Not covered

* The step from constants in a DMN file to atoms, for tables and for graphs. It is tested, see `experiments/test_semantics.py`.
* The sentence about Collect with minimum and maximum, and the decision diagrams of Sect. 4, apart from the bound 2^k.
* The Python code of the experiments. The proofs are about the mathematical algorithms, not about this code.

## Build

```
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan), which installs the right Lean version. The first command downloads the compiled Mathlib. After that, the build takes about a minute.

The build includes an audit (`Audit.lean`). It fails if any declaration of the project uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. This excludes `sorry`, `admit` and `native_decide`. `bash check.sh` runs everything in about four minutes: a clean build, a replay of all modules in the Lean kernel with `leanchecker`, and a negative test in which the audit must reject a file with `sorry`, an own axiom and `native_decide`. Any failure gives a non-zero exit code. The logs of the last run are in `logs/`: `build.txt` (versions, list of the 15 audited modules, axioms of every main statement; the audit is the 16th module and imports the others, so it does not list itself), `kernel_replay.txt` and `negative_test.txt`.

Some Windows computers block Lean because its programs are not signed (Smart App Control). A Linux container works there.

## Files

| File | Content |
|---|---|
| `Basic.lean` | Sections 2 and 3 |
| `Protocol.lean` | Reuse and refresh in a cache, selector, bound 2^k, conditional bound |
| `Graph.lean` | Theorem 5 (a), (b) |
| `Machine.lean`, `PolyTime.lean` | Machine model, complexity classes, polynomial-time building blocks |
| `Circuit.lean`, `Symbolic.lean`, `SymbolicPoly.lean`, `CookLevin.lean` | Cook–Levin theorem |
| `Tables.lean`, `Counting.lean`, `UniqueAlg.lean` | Tables, counting of cells, Theorem 3 |
| `Hardness.lean` | Theorem 4 |
| `GraphAlg.lean` | Theorem 5 (c), (d) |
| `Paper.lean`, `Audit.lean` | All statements in one place, axiom audit |
