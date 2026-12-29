import TheoremBExact
import TheoremBBridge.SpectrumCenter
import TheoremBBridge.TerminalLaw
import TheoremBBridge.CountingExact
import TheoremBGeneral
import CenterSmooth
import TheoremBBase
import TheoremBNeutral
import TheoremBBridge.AmbientLocal
import TheoremBBridge.ProjectionLikelihood
import TheoremBBridge.ProjectionCost
import TheoremBSum
import TheoremBRelative
import TheoremBPointwise
import TheoremBBridge.GainIntrinsic
import Lean

#print axioms LedrappierYoung.TangentSpectrum.factor_surjective
#print axioms LedrappierYoung.NoZeroRate.factor
#print axioms LedrappierYoung.RiemannianFormula.simple_of_realized
#print axioms LedrappierYoung.RatesRealized.centerLift
#print axioms LedrappierYoung.TangentSpectrum.leafSpectrum
#print axioms LedrappierYoung.UnstableFlag.aligned
#print axioms LedrappierYoung.UnstableFlag.factor
#print axioms LedrappierYoung.tangent_factors
#print axioms LedrappierYoung.theoremB_smooth
#print axioms LedrappierYoung.counting_direction
#print axioms LedrappierYoung.UnstableFlag.direction_or_atoms
#print axioms InvariantGraphs.TwoSided.Counting.Direction.exact
#print axioms LedrappierYoung.hyperbolic_exact_dimension
#print axioms LedrappierYoung.theoremB_hyperbolic
#print axioms LedrappierYoung.ledrappier_young_general
#print axioms LedrappierYoung.ledrappier_young_two_sided_general
#print axioms LedrappierYoung.tangent_factors_general
#print axioms LedrappierYoung.theoremB_general
#print axioms LedrappierYoung.FastPartition.zero_of_graph
#print axioms LedrappierYoung.FastEntropy.unique
#print axioms LedrappierYoung.center_of_rates

#print axioms LedrappierYoung.riemannian_lowerHD_le
#print axioms LedrappierYoung.general_lower_dimension
#print axioms LedrappierYoung.theoremB_base_hyperbolic
#print axioms LedrappierYoung.theoremB_neutral
#print axioms LedrappierYoung.theoremB_sum
#print axioms LedrappierYoung.theoremB_relative
#print axioms LedrappierYoung.theoremB_pointwise
#print axioms LedrappierYoung.RelativePointwise.local_iff
#print axioms LedrappierYoung.RelativePointwise.exact_iff
#print axioms LedrappierYoung.TangentComparison.gain_unique
#print axioms LedrappierYoung.TangentComparison.gain_comp
#print axioms LedrappierYoung.CenterRank.vertical_zero_iff
#print axioms InvariantGraphs.TwoSided.Counting.ae_dilation
#print axioms LedrappierYoung.excess_bound_ae
#print axioms LedrappierYoung.CenterRank.factor_exact
#print axioms LedrappierYoung.TangentComparison.upper_relative
#print axioms InvariantGraphs.TwoSided.Counting.relative_upper
#print axioms LedrappierYoung.general_pointwise_dimension
#print axioms LedrappierYoung.general_ambient_dimension
#print axioms LedrappierYoung.TangentComparison.projected_cost
#print axioms InvariantGraphs.TwoSided.Counting.projected_pair

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `CenterSmooth,
    `TheoremBBase,
    `TheoremBBridge.Alignment,
    `TheoremBBridge.AmbientBoth,
    `TheoremBBridge.AmbientBound,
    `TheoremBBridge.AmbientChart,
    `TheoremBBridge.AmbientCombine,
    `TheoremBBridge.AmbientComparison,
    `TheoremBBridge.AmbientCone,
    `TheoremBBridge.AmbientCost,
    `TheoremBBridge.AmbientGain,
    `TheoremBBridge.AmbientGeometry,
    `TheoremBBridge.AmbientGrowth,
    `TheoremBBridge.AmbientHausdorff,
    `TheoremBBridge.AmbientJoint,
    `TheoremBBridge.AmbientLocal,
    `TheoremBBridge.AmbientLower,
    `TheoremBBridge.AmbientManifold,
    `TheoremBBridge.AmbientMass,
    `TheoremBBridge.AmbientOverlap,
    `TheoremBBridge.AmbientPadded,
    `TheoremBBridge.AmbientPast,
    `TheoremBBridge.AmbientPatch,
    `TheoremBBridge.AmbientPlaque,
    `TheoremBBridge.AmbientPointwise,
    `TheoremBBridge.AmbientRank,
    `TheoremBBridge.AmbientRefinement,
    `TheoremBBridge.AmbientRelative,
    `TheoremBBridge.AmbientRelativeBase,
    `TheoremBBridge.AmbientRelativeChord,
    `TheoremBBridge.AmbientRelativeCompare,
    `TheoremBBridge.AmbientRelativeEnvelope,
    `TheoremBBridge.AmbientRelativeFrame,
    `TheoremBBridge.AmbientRelativeFrequent,
    `TheoremBBridge.AmbientRelativeGeometry,
    `TheoremBBridge.AmbientRelativeMass,
    `TheoremBBridge.AmbientRelativePatch,
    `TheoremBBridge.AmbientRelativeTest,
    `TheoremBBridge.AmbientRelativeTransfer,
    `TheoremBBridge.AmbientRelativeUpper,
    `TheoremBBridge.AmbientRelativeVolume,
    `TheoremBBridge.AmbientSeen,
    `TheoremBBridge.AmbientTerminal,
    `TheoremBBridge.AmbientTests,
    `TheoremBBridge.AmbientTriple,
    `TheoremBBridge.AmbientTripleBall,
    `TheoremBBridge.AmbientUpper,
    `TheoremBBridge.AmbientVolume,
    `TheoremBBridge.AmbientWindow,
    `TheoremBBridge.BallComparison,
    `TheoremBBridge.BallDilation,
    `TheoremBBridge.BaseSeen,
    `TheoremBBridge.CenterRates,
    `TheoremBBridge.CountingDirection,
    `TheoremBBridge.CountingExact,
    `TheoremBBridge.CountingMarker,
    `TheoremBBridge.CountingObservation,
    `TheoremBBridge.CountingReset,
    `TheoremBBridge.CountingTransverse,
    `TheoremBBridge.CountingVisit,
    `TheoremBBridge.CountingWindow,
    `TheoremBBridge.ErgodicDimension,
    `TheoremBBridge.FactorBall,
    `TheoremBBridge.FactorLocal,
    `TheoremBBridge.FactorSeen,
    `TheoremBBridge.FactorUpper,
    `TheoremBBridge.FastEntropy,
    `TheoremBBridge.FastGraph,
    `TheoremBBridge.GainIntrinsic,
    `TheoremBBridge.GapControl,
    `TheoremBBridge.LeafSpectrum,
    `TheoremBBridge.NeutralBlock,
    `TheoremBBridge.NeutralControl,
    `TheoremBBridge.NeutralCuts,
    `TheoremBBridge.NeutralDelay,
    `TheoremBBridge.NeutralDisks,
    `TheoremBBridge.NeutralEntropy,
    `TheoremBBridge.NeutralFlag,
    `TheoremBBridge.NeutralFormula,
    `TheoremBBridge.NeutralMarker,
    `TheoremBBridge.ProjectedProfile,
    `TheoremBBridge.ProjectionCost,
    `TheoremBBridge.ProjectionLikelihood,
    `TheoremBBridge.RelativeLocalCover,
    `TheoremBBridge.RelativeLocalInterpolate,
    `TheoremBBridge.RelativeLocalLower,
    `TheoremBBridge.RelativeLocalMass,
    `TheoremBBridge.RelativeLocalOverlap,
    `TheoremBBridge.RelativeLocalRadii,
    `TheoremBBridge.RelativeLocalSpread,
    `TheoremBBridge.RelativeLocalUpper,
    `TheoremBBridge.RelativeSlope,
    `TheoremBBridge.RelativeTransfer,
    `TheoremBBridge.SpectralFactor,
    `TheoremBBridge.SpectralProfile,
    `TheoremBBridge.Spectrum,
    `TheoremBBridge.SpectrumCenter,
    `TheoremBBridge.SpectrumCore,
    `TheoremBBridge.SpectrumExcess,
    `TheoremBBridge.SpectrumExcessAlgebra,
    `TheoremBBridge.SpectrumExcessBand,
    `TheoremBBridge.SpectrumExcessMeasure,
    `TheoremBBridge.SpectrumExcessMidpoint,
    `TheoremBBridge.SpectrumExcessOrbit,
    `TheoremBBridge.SpectrumExcessRank,
    `TheoremBBridge.SpectrumExcessSplit,
    `TheoremBBridge.SpectrumExcessTangent,
    `TheoremBBridge.SpectrumMetric,
    `TheoremBBridge.SpectrumRank,
    `TheoremBBridge.SumCases,
    `TheoremBBridge.TangentDirection,
    `TheoremBBridge.TerminalLaw,
    `TheoremBBridge.VerticalZero,
    `TheoremBExact,
    `TheoremBGeneral,
    `TheoremBNeutral,
    `TheoremBPointwise,
    `TheoremBRelative,
    `TheoremBSmooth,
    `TheoremBSum]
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
