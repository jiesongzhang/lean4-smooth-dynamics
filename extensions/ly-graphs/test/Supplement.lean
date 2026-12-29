import TheoremDPerturbation
import TheoremDAngle
import Lean

#print axioms LedrappierYoung.Vertical.FlatQuotient.radius
#print axioms LedrappierYoung.Vertical.FlatQuotient.projected_arcs
#print axioms LedrappierYoung.Vertical.FlatQuotient.strong_graphs
#print axioms LedrappierYoung.Vertical.HasBaseSurfaces.sheets
#print axioms LedrappierYoung.Vertical.ProjectiveModel.reverse_close
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_lattice_surfaces
#print axioms LedrappierYoung.Vertical.ProjectiveModel.twin_arcs
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_perturbation
#print axioms LedrappierYoung.Vertical.chordAngle_eq_arccos
#print axioms LedrappierYoung.Vertical.observed_eq_arccos
#print axioms LedrappierYoung.Vertical.chordAngle_bounds
#print axioms LedrappierYoung.Vertical.log_comparable
#print axioms LedrappierYoung.Vertical.compare_osc
#print axioms LedrappierYoung.Vertical.arcAngleOsc_limit
#print axioms LedrappierYoung.Vertical.ProjectiveModel.PositiveConclusion.angle
#print axioms LedrappierYoung.Vertical.ProjectiveModel.NegativeConclusion.angle

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `TheoremBBridge.ArcAngle,
    `TheoremBBridge.ArcLog,
    `TheoremBBridge.ArcOscCompare,
    `TheoremBBridge.ArcPair,
    `TheoremBBridge.ArcQuotient,
    `TheoremBBridge.ArcReverse,
    `TheoremBBridge.ArcWindow,
    `TheoremBBridge.LiftedStrongArc,
    `TheoremBBridge.SlopeUnstableArc,
    `TheoremBBridge.SlopeUnstableBack,
    `TheoremBBridge.SlopeUnstableData,
    `TheoremBBridge.SlopeUnstableField,
    `TheoremBBridge.SlopeUnstableFixed,
    `TheoremBBridge.SlopeUnstableGraph,
    `TheoremBBridge.SlopeUnstableLength,
    `TheoremBBridge.SlopeUnstableLift,
    `TheoremBBridge.SlopeUnstableLimit,
    `TheoremBBridge.SlopeUnstableModel,
    `TheoremBBridge.SlopeUnstableOrbit,
    `TheoremBBridge.SlopeUnstableSmooth,
    `TheoremBBridge.SlopeUnstableTangent,
    `TheoremBBridge.SlopeUnstableTangentLine,
    `TheoremBBridge.SlopeUnstableTorus,
    `TheoremBBridge.VerticalBaseSurface,
    `TheoremBBridge.VerticalSurfaces,
    `TheoremBBridge.VerticalTangency,
    `TheoremDAngle,
    `TheoremDPerturbation]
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
