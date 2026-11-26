import PermanentalDominanceExtensions
import PDMatchingF20
import Lean.Util.CollectAxioms

/-! # Transitive axiom audit for the complete project -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `PermanentalDominanceN5RevisionChecked,
    `PDMatchingGroup,
    `PDMatchingWeights,
    `PDMatchingCharacter,
    `PDMatchingMatrix,
    `PDMatchingLiebBlocks,
    `PDMatchingNormalization,
    `PDMatchingHomogeneous,
    `PDMatchingTriangle,
    `PDMatchingRotations,
    `PDMatchingShortCycles,
    `PDMatchingOddCycles,
    `PDMatchingPointwise,
    `PDMatchingDominance,
    `PDMatchingFamilies,
    `PDMatchingThresholds,
    `PDMatchingF20,
    `PermanentalDominanceExtensions]
  for mod in modules do
    unless (env.getModuleIdx? mod).isSome do
      throwError "Missing project module {mod}"
  let mut visited : CollectAxioms.State := {}
  let mut theoremCount := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[index.toNat]! do continue
    if let .thmInfo _ := info then
      theoremCount := theoremCount + 1
      let (_, next) := ((CollectAxioms.collect name).run env).run visited
      visited := next
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let extra := visited.axioms.filter (fun name => !allowed.contains name)
  unless extra.isEmpty do
    throwError "Unexpected transitive axiom dependencies {extra}"
  logInfo m!"Checked {theoremCount} kernel theorem declarations across {modules.size} project modules (including generated lemmas). Axioms {visited.axioms}."

#print axioms UniversalMatching.homogeneous_support_bound
#print axioms UniversalMatching.dominance_of_block_sum
#print axioms UniversalMatching.regular_action_dominance
#print axioms UniversalMatching.prime_order_dominance
#print axioms UniversalMatching.polygon_dominance
#print axioms UniversalMatching.affine_line_dominance
#print axioms UniversalMatching.projective_line_dominance
#print axioms PDMatchingF20.standardFDRep_dominance
#print axioms PDMatchingF20.standardFDRep_char_norm_square_sum

