import TheoremBBridge.BowenShift
import TheoremBBridge.CrossWord
import TheoremBBridge.CountingDimension
import TheoremBBridge.BowenPlaques
import TheoremBBridge.BowenUniform
import TheoremBBridge.ShiftDimension
import CenterRectangles
import Lean

#print axioms InvariantGraphs.theoremB
#print axioms InvariantGraphs.theoremB_exact
#print axioms InvariantGraphs.FactorFlag.ofFastProfiles
#print axioms InvariantGraphs.FastProjection.AtCut.observed
#print axioms LedrappierYoung.centeredWord_rates
#print axioms InvariantGraphs.TwoSided.forget
#print axioms InvariantGraphs.TwoSided.pair_rate
#print axioms InvariantGraphs.TwoSided.dimension_sum
#print axioms InvariantGraphs.TwoSided.Coding.exact
#print axioms InvariantGraphs.TwoSided.at_center
#print axioms InvariantGraphs.theoremB_rectangles
#print axioms InvariantGraphs.Center.center_exact_of_rectangles
#print axioms InvariantGraphs.ShiftModel.shift_exact
#print axioms InvariantGraphs.ShiftModel.shift_factor_exact

#print axioms InvariantGraphs.Bowen.Bounds.of_product
#print axioms InvariantGraphs.Bowen.Bounds.coding
#print axioms InvariantGraphs.Bowen.Bounds.exact
#print axioms InvariantGraphs.Bowen.factor_exact

#print axioms InvariantGraphs.FastProjection.observed_of_leaf_inclusion
#print axioms InvariantGraphs.Bowen.Bounds.coding_of_plaques
#print axioms InvariantGraphs.TwoSided.condition
#print axioms LedrappierYoung.crossWord_rates
#print axioms InvariantGraphs.TwoSided.TransverseCoding.exact
#print axioms InvariantGraphs.theoremB_counting

#print axioms InvariantGraphs.Bowen.Product.exact
#print axioms InvariantGraphs.Bowen.Product.projection
#print axioms InvariantGraphs.Bowen.Shifts.exact
#print axioms InvariantGraphs.Bowen.Shifts.projection

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `TheoremBBridge.Comparison, `TheoremBBridge.Mass, `TheoremBBridge.Uniform,
    `TheoremBBridge.ConditionalBalls, `TheoremBBridge.FactorDimension,
    `TheoremBBridge.FactorComparison, `TheoremB, `CenterEntropy,
    `CenterFromFlag, `TheoremBBridge.BlockProduct, `TheoremBBridge.WordRate,
    `TheoremBBridge.Rectangles, `TheoremBBridge.FastProjection,
    `TheoremBBridge.LocalTrace, `TheoremBBridge.DiagonalDimension,
    `TheoremBBridge.ShiftDimension, `TheoremBRectangles, `CenterRectangles,
    `TheoremBBridge.BowenGeometry, `TheoremBBridge.BowenDimension, `TheoremBBridge.BowenUniform,
    `TheoremBBridge.BowenPlaques,
    `TheoremBBridge.CountingTransfer, `TheoremBBridge.CountingIncidence, `TheoremBBridge.CountingProduct, `TheoremBBridge.CountingDimension,
    `TheoremBBridge.CrossWord,
    `TheoremBBridge.BowenCoordinates,
    `TheoremBBridge.BowenFactor,
    `TheoremBBridge.BowenGap,
    `TheoremBBridge.BowenJoining,
    `TheoremBBridge.BowenJointRate,
    `TheoremBBridge.BowenPowers,
    `TheoremBBridge.BowenProduct,
    `TheoremBBridge.BowenPullback,
    `TheoremBBridge.BowenShift,
    `TheoremBBridge.BowenWeighted]
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let source := env.header.moduleNames[idx.toNat]!
    unless expected.contains source do continue
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} from {source}"
    counts := counts.insert source (counts.getD source 0 + 1)
    total := total + 1
  for m in expected do
    unless counts.contains m do throwError "No declarations from {m}"
    logInfo m!"{m}  {counts.getD m 0}"
  logInfo m!"PASS. Audited {total} application declarations."
