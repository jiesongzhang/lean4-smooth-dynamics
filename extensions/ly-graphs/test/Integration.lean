import CenterOrbits
import MeasurableSection
import ConditionalInvariance
import CenterIntrinsic
import TheoremBBridge.VerticalArc
import TheoremBBridge.VerticalMap
import TheoremBBridge.VerticalChord
import TheoremDPatches
import TheoremBBridge.VerticalLocal
import ConditionalTransport
import TheoremDFlat
import TheoremDCone
import TheoremDIntegral
import Lean

#print axioms LedrappierYoung.center_base_of_volume
#print axioms LedrappierYoung.center_base_of_lines
#print axioms LedrappierYoung.center_data_of_orbits
#print axioms LedrappierYoung.center_of_volume
#print axioms LedrappierYoung.theoremD_of_compatible_orbits
#print axioms LedrappierYoung.FastEntropy.step_at_cut
#print axioms LedrappierYoung.equal_cut_entropies
#print axioms LedrappierYoung.comparison_of_section
#print axioms LedrappierYoung.common_measurable_lift
#print axioms LedrappierYoung.measurable_graph_equality
#print axioms InvariantGraphs.conditional_invariance_of_factor
#print axioms InvariantGraphs.factor_bijective_fast_projection
#print axioms InvariantGraphs.exists_fast_refinement
#print axioms LedrappierYoung.compare_subordinate_lift
#print axioms LedrappierYoung.intrinsic_cut_of_gap
#print axioms LedrappierYoung.conditional_invariance
#print axioms LedrappierYoung.CenterResult.intrinsic
#print axioms LedrappierYoung.StrongArc.LineFrame.ae_direction
#print axioms LedrappierYoung.Vertical.LineFibers.diffeo_map
#print axioms LedrappierYoung.Vertical.ProjectiveModel.center_result_holder
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_negative_endpoint
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_endpoint
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_negative
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_of_lines
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_local
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_local_endpoint
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_local_negative
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_local_negative_endpoint
#print axioms LedrappierYoung.Vertical.supported_patch
#print axioms LedrappierYoung.conditional_invariance_of_dimension
#print axioms LedrappierYoung.transport_law
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_flat
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_flat_negative
#print axioms LedrappierYoung.Vertical.ProjectiveBundle.connected
#print axioms LedrappierYoung.Vertical.FlatLift.local_patches
#print axioms LedrappierYoung.StrongArc.arc_continue
#print axioms LedrappierYoung.Vertical.IntegralArcs.included
#print axioms LedrappierYoung.Vertical.IntegralArcs.inverse_germ
#print axioms LedrappierYoung.Vertical.FlatQuotient.surjective
#print axioms LedrappierYoung.Vertical.FlatQuotient.descends
#print axioms LedrappierYoung.Vertical.FlatQuotient.regular_descended
#print axioms LedrappierYoung.Vertical.FlatQuotient.lifts
#print axioms LedrappierYoung.Vertical.HasGraphDisks.immersed
#print axioms LedrappierYoung.Vertical.HasSheets.disks
#print axioms LedrappierYoung.Vertical.DiskContraction.ae_contract
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_cone
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_relabel
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_window
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_graph_window
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_automatic
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_automatic_immersed
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_near_product
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_lattice
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_sheets
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_near_product_sheets
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_lattice_sheets
#print axioms LedrappierYoung.Vertical.ProjectiveModel.theoremD_integral


open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `CenterIntrinsic,
    `CenterOrbits,
    `CenterVolume,
    `ConditionalInvariance,
    `ConditionalTransport,
    `MeasurableSection,
    `TheoremBBridge.ArcContinue,
    `TheoremBBridge.ArcGerm,
    `TheoremBBridge.ArcStrong,
    `TheoremBBridge.EntropyCut,
    `TheoremBBridge.EqualCut,
    `TheoremBBridge.FlatDescent,
    `TheoremBBridge.FlatLifts,
    `TheoremBBridge.FlatQuotient,
    `TheoremBBridge.GeneralLiftCut,
    `TheoremBBridge.GeneralLiftDisks,
    `TheoremBBridge.GeneralLiftEntire,
    `TheoremBBridge.GeneralLiftEntropy,
    `TheoremBBridge.GeneralLiftIntrinsic,
    `TheoremBBridge.GeneralLiftLabel,
    `TheoremBBridge.GeneralLiftProjection,
    `TheoremBBridge.GeneralLiftSubordinate,
    `TheoremBBridge.GraphConditional,
    `TheoremBBridge.GraphLabels,
    `TheoremBBridge.LiftTransport,
    `TheoremBBridge.MeasurableLift,
    `TheoremBBridge.SlopeAngle,
    `TheoremBBridge.SlopeArc,
    `TheoremBBridge.SlopeArcSpeed,
    `TheoremBBridge.SlopeArcs,
    `TheoremBBridge.SlopeAssembly,
    `TheoremBBridge.SlopeAt,
    `TheoremBBridge.SlopeBand,
    `TheoremBBridge.SlopeCanonical,
    `TheoremBBridge.SlopeChart,
    `TheoremBBridge.SlopeComparisons,
    `TheoremBBridge.SlopeCondition,
    `TheoremBBridge.SlopeConstruct,
    `TheoremBBridge.SlopeCoverage,
    `TheoremBBridge.SlopeDerivative,
    `TheoremBBridge.SlopeDirection,
    `TheoremBBridge.SlopeDisk,
    `TheoremBBridge.SlopeDistortion,
    `TheoremBBridge.SlopeFastGap,
    `TheoremBBridge.SlopeFastLog,
    `TheoremBBridge.SlopeFrame,
    `TheoremBBridge.SlopeGeometry,
    `TheoremBBridge.SlopeIndependence,
    `TheoremBBridge.SlopeIntrinsic,
    `TheoremBBridge.SlopeInverse,
    `TheoremBBridge.SlopeLines,
    `TheoremBBridge.SlopeLocal,
    `TheoremBBridge.SlopeMotion,
    `TheoremBBridge.SlopeObservation,
    `TheoremBBridge.SlopeOscillation,
    `TheoremBBridge.SlopeParameter,
    `TheoremBBridge.SlopePast,
    `TheoremBBridge.SlopeProducts,
    `TheoremBBridge.SlopeRadial,
    `TheoremBBridge.SlopeRates,
    `TheoremBBridge.SlopeScale,
    `TheoremBBridge.SlopeTracking,
    `TheoremBBridge.SlopeTube,
    `TheoremBBridge.SlopeUnitMap,
    `TheoremBBridge.SlopeUnitSpeed,
    `TheoremBBridge.SlopeWindow,
    `TheoremBBridge.SlopeWindowAssign,
    `TheoremBBridge.SlopeWindowBasis,
    `TheoremBBridge.SlopeWindowBounds,
    `TheoremBBridge.SlopeWindowCone,
    `TheoremBBridge.SlopeWindowCreate,
    `TheoremBBridge.SlopeWindowFixed,
    `TheoremBBridge.SlopeWindowFrame,
    `TheoremBBridge.SlopeWindowHeight,
    `TheoremBBridge.SlopeWindowLocate,
    `TheoremBBridge.SlopeWindowNormalize,
    `TheoremBBridge.SlopeWindowOrder,
    `TheoremBBridge.SlopeWindowRates,
    `TheoremBBridge.SlopeWindowResidual,
    `TheoremBBridge.SlopeWindowUnique,
    `TheoremBBridge.SlopeWindowUpdate,
    `TheoremBBridge.SlopeWindowWinner,
    `TheoremBBridge.SpectrumVolumeCenter,
    `TheoremBBridge.SpectrumVolumeChart,
    `TheoremBBridge.SpectrumVolumeDCenter,
    `TheoremBBridge.SpectrumVolumeEntropy,
    `TheoremBBridge.SpectrumVolumeFubini,
    `TheoremBBridge.SpectrumVolumeLine,
    `TheoremBBridge.SpectrumVolumeLines,
    `TheoremBBridge.SpectrumVolumeMass,
    `TheoremBBridge.SpectrumVolumeOrbit,
    `TheoremBBridge.SpectrumVolumePure,
    `TheoremBBridge.SpectrumVolumeRank,
    `TheoremBBridge.VerticalAction,
    `TheoremBBridge.VerticalAffine,
    `TheoremBBridge.VerticalArc,
    `TheoremBBridge.VerticalArcCone,
    `TheoremBBridge.VerticalAtlas,
    `TheoremBBridge.VerticalBundle,
    `TheoremBBridge.VerticalCenter,
    `TheoremBBridge.VerticalCenterCurves,
    `TheoremBBridge.VerticalChord,
    `TheoremBBridge.VerticalCoefficient,
    `TheoremBBridge.VerticalCone,
    `TheoremBBridge.VerticalConnected,
    `TheoremBBridge.VerticalCoordinates,
    `TheoremBBridge.VerticalCurves,
    `TheoremBBridge.VerticalDensity,
    `TheoremBBridge.VerticalDerivative,
    `TheoremBBridge.VerticalDirectional,
    `TheoremBBridge.VerticalDisk,
    `TheoremBBridge.VerticalFamily,
    `TheoremBBridge.VerticalFlat,
    `TheoremBBridge.VerticalFlow,
    `TheoremBBridge.VerticalGeometry,
    `TheoremBBridge.VerticalGerm,
    `TheoremBBridge.VerticalGerms,
    `TheoremBBridge.VerticalGraph,
    `TheoremBBridge.VerticalGraphTrace,
    `TheoremBBridge.VerticalGraphs,
    `TheoremBBridge.VerticalHolder,
    `TheoremBBridge.VerticalHolderLift,
    `TheoremBBridge.VerticalImmersion,
    `TheoremBBridge.VerticalInverse,
    `TheoremBBridge.VerticalJet,
    `TheoremBBridge.VerticalKernel,
    `TheoremBBridge.VerticalLift,
    `TheoremBBridge.VerticalLiftedArc,
    `TheoremBBridge.VerticalLocal,
    `TheoremBBridge.VerticalMap,
    `TheoremBBridge.VerticalModel,
    `TheoremBBridge.VerticalNatural,
    `TheoremBBridge.VerticalNear,
    `TheoremBBridge.VerticalOrient,
    `TheoremBBridge.VerticalOscillation,
    `TheoremBBridge.VerticalPast,
    `TheoremBBridge.VerticalPatch,
    `TheoremBBridge.VerticalPesin,
    `TheoremBBridge.VerticalPlanar,
    `TheoremBBridge.VerticalPlane,
    `TheoremBBridge.VerticalProjection,
    `TheoremBBridge.VerticalProjective,
    `TheoremBBridge.VerticalPropagation,
    `TheoremBBridge.VerticalQuotient,
    `TheoremBBridge.VerticalRates,
    `TheoremBBridge.VerticalRegular,
    `TheoremBBridge.VerticalReparam,
    `TheoremBBridge.VerticalReturn,
    `TheoremBBridge.VerticalSheet,
    `TheoremBBridge.VerticalSheets,
    `TheoremBBridge.VerticalSmooth,
    `TheoremBBridge.VerticalStrict,
    `TheoremBBridge.VerticalStrong,
    `TheoremBBridge.VerticalSupported,
    `TheoremBBridge.VerticalTangent,
    `TheoremBBridge.VerticalTheoremD,
    `TheoremBBridge.VerticalTrace,
    `TheoremBBridge.VerticalTransform,
    `TheoremBBridge.VerticalTube,
    `TheoremBBridge.VerticalTypical,
    `TheoremBBridge.VerticalVelocity,
    `TheoremBBridge.VerticalVolume,
    `TheoremBBridge.VerticalWindow,
    `TheoremDAutomatic,
    `TheoremDCone,
    `TheoremDEndpoint,
    `TheoremDFlat,
    `TheoremDIntegral,
    `TheoremDIntrinsic,
    `TheoremDLines,
    `TheoremDNegative,
    `TheoremDPatches,
    `TheoremDRegularity,
    `TheoremDTorus,
    `TheoremDWindow]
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
