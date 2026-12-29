import TheoremB
import CenterJoint
import PesinBridge
import Lean

#print axioms InvariantGraphs.LedrappierYoung.finite_flag
#print axioms InvariantGraphs.theoremA
#print axioms InvariantGraphs.theoremC
#print axioms InvariantGraphs.theoremB
#print axioms InvariantGraphs.theoremB_exact
#print axioms InvariantGraphs.FactorFlag.ofGeometry
#print axioms InvariantGraphs.theoremD_of_slope_comparisons
#print axioms InvariantGraphs.Center.center_exact_of_geometry
#print axioms InvariantGraphs.center_graph_from_geometry

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `TheoremBBridge.Comparison, `TheoremBBridge.Mass, `TheoremBBridge.Uniform,
    `TheoremBBridge.ConditionalBalls, `TheoremBBridge.FactorDimension,
    `TheoremBBridge.FactorComparison, `TheoremB, `CenterEntropy,
    `CenterFromFlag, `CenterJoint]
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
