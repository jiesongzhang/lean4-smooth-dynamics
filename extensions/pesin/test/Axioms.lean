import PesinBridge
import Lean

#print axioms RenormalisationCLT.Pesin.pesin_unstable
#print axioms SmoothDynamics.Pesin.paired_gap_linearData
#print axioms SmoothDynamics.Pesin.LocalSteps.fast_manifold
#print axioms InvariantGraphs.fastLeaf_first_gap
#print axioms InvariantGraphs.fastLeaf_gap
#print axioms InvariantGraphs.fastLeaf_off_spectrum
#print axioms InvariantGraphs.paired_fast_leaves
#print axioms InvariantGraphs.fastLeaf_gap_uniform
#print axioms InvariantGraphs.fast_projection_of_submersion
#print axioms InvariantGraphs.bijective_fast_projection
#print axioms InvariantGraphs.graph_germ_criterion

/- Check every declaration in the bridge and the three paper modules,
including private theorems, by the source module in the environment. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `PesinBridge.Affine, `PesinBridge.Atlas, `PesinBridge.Backwards,
    `PesinBridge.Band, `PesinBridge.BiLipschitz, `PesinBridge.Blocks,
    `PesinBridge.Center, `PesinBridge.Composition, `PesinBridge.Discs,
    `PesinBridge.Entire, `PesinBridge.Germ, `PesinBridge.Global,
    `PesinBridge.Immersion, `PesinBridge.Intrinsic, `PesinBridge.Inverse,
    `PesinBridge.Leaves, `PesinBridge.Lift, `PesinBridge.LinearFast,
    `PesinBridge.LocalInverse, `PesinBridge.Manifold, `PesinBridge.Nonlinear,
    `PesinBridge.Orbit, `PesinBridge.Paired, `PesinBridge.Paper,
    `PesinBridge.Plateau, `PesinBridge.Projection, `PesinBridge.Rates,
    `PesinBridge.Saturation, `PesinBridge.Shift, `PesinBridge.SmoothFactor,
    `PesinBridge.Spectrum, `PesinBridge.Submersion, `PesinBridge.Support,
    `PesinBridge.Transfer, `PesinBridge.Tube, `PesinBridge.TubeGlobal,
    `PesinBridge.TubeLocal, `PesinBridge.TubeMeasurable, `PesinBridge.Uniform,
    `PesinBridge.UniformPair, `PesinBridge.Whole,
    `InvariantGraphs.Leaves, `InvariantGraphs.Spectrum, `InvariantGraphs.Projection]
  let mut stats : NameMap Nat := {}
  let mut total : Nat := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let source := env.header.moduleNames[idx.toNat]!
    unless (`PesinBridge).isPrefixOf source || (`InvariantGraphs).isPrefixOf source do continue
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} from {source}"
    stats := stats.insert source (stats.getD source 0 + 1)
    total := total + 1
  for m in expected do
    unless stats.contains m do throwError "No declarations from {m}"
    logInfo m!"{m}  {stats.getD m 0}"
  logInfo m!"PASS. Audited {total} declarations in the bridge and the paper modules."
