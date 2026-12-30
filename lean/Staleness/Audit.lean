import Staleness.Paper

/-!
# Axiom audit

The build fails if any declaration of this project depends on an axiom other than the three standard
ones of Lean and Mathlib.  In particular, `sorry` (`sorryAx`) and `native_decide` (`Lean.ofReduceBool`,
`Lean.trustCompiler`) are excluded, and so are axioms declared in the project itself.
-/

open Lean Elab Command

/-- The axioms that are allowed. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Check all declarations of the imported modules whose name starts with `root`. -/
elab "#audit " root:ident : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Array Name := #[]
  let mut bad : Array (Name × Array Name) := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if root.getId.isPrefixOf m then
      modules := modules.push m
      for c in d.constNames do
        count := count + 1
        let axs ← liftCoreM (collectAxioms c)
        let extra := axs.filter fun a => !allowedAxioms.contains a
        unless extra.isEmpty do bad := bad.push (c, extra)
  if count = 0 then throwError "no declarations found"
  unless bad.isEmpty do throwError "forbidden axioms: {bad}"
  logInfo m!"{count} declarations in {modules.size} modules checked, only the axioms {allowedAxioms} are used"
  for m in modules do logInfo m!"module audited: {m}"

#audit Staleness

#print axioms Staleness.Paper.proposition_1
#print axioms Staleness.Paper.proposition_1_reuse
#print axioms Staleness.Paper.proposition_2
#print axioms Staleness.Paper.theorem_1
#print axioms Staleness.Paper.corollary_1a
#print axioms Staleness.Paper.corollary_1b
#print axioms Staleness.Paper.theorem_2
#print axioms Staleness.Paper.theorem_3
#print axioms Staleness.Paper.theorem_4
#print axioms Staleness.Paper.remark_4
#print axioms Staleness.Paper.theorem_5a
#print axioms Staleness.Paper.theorem_5b
#print axioms Staleness.Paper.theorem_5c
#print axioms Staleness.Paper.theorem_5d
#print axioms Staleness.selector
#print axioms Staleness.two_pow_le_boxes
#print axioms Staleness.one_round_needs_one_instant
#print axioms Staleness.wrong_and_reused_le
#print axioms Staleness.wrong_given_reused_le
#print axioms Staleness.sat3_hard
