import FourierExamples
import FourierDensity
import FourierSeparation
import TheoremBBridge.ApproxHausdorff
import TheoremBBridge.ApproxPieces
import TheoremBBridge.CUFinalHolder
import TheoremBBridge.CUIntersection
import TheoremBBridge.ExampleHolderSharp
import TheoremBBridge.ExampleLift
import TheoremBBridge.ExampleSharpEntropy
import TheoremDArcLength
import TheoremDCenterGraphs
import TheoremDLocal
import Lean

/-! The concrete torus, projective bundle, and invariant graph applications. -/

#print axioms LedrappierYoung.Vertical.theoremD_product
#print axioms LedrappierYoung.Vertical.theoremD_center_circles
#print axioms LedrappierYoung.Vertical.theoremD_center_graphs
#print axioms LedrappierYoung.Vertical.theoremD_final
#print axioms LedrappierYoung.Vertical.theoremD_arc_length
#print axioms LedrappierYoung.Vertical.theoremD_holder
#print axioms LedrappierYoung.CatModel.two_smooth_graphs
#print axioms LedrappierYoung.CatModel.haar_skew
#print axioms LedrappierYoung.CatModel.ambient_limit
#print axioms LedrappierYoung.CatModel.pointwise_holder_iff
#print axioms LedrappierYoung.CatModel.fast_threshold
#print axioms LedrappierYoung.CatModel.bijective_projection
#print axioms LedrappierYoung.CatModel.translation_hasSum
#print axioms LedrappierYoung.CatModel.joint_translation
#print axioms LedrappierYoung.CatModel.entropy_separation
#print axioms LedrappierYoung.CatModel.not_hasFastEntropy_boundary
#print axioms LedrappierYoung.CatModel.two_graph_box_dimensions
#print axioms LedrappierYoung.CatModel.graph_dimH_le
#print axioms LedrappierYoung.CatModel.uniform_frostman
#print axioms LedrappierYoung.CatModel.selected_gain
#print axioms LedrappierYoung.CatModel.graph_exact
#print axioms LedrappierYoung.CatModel.sharp_entropy
#print axioms LedrappierYoung.Fourier.fourier_examples
#print axioms LedrappierYoung.Fourier.scalar_concentration
#print axioms LedrappierYoung.Fourier.scalar_failure_uniform
#print axioms LedrappierYoung.Fourier.lift_failure_uniform
#print axioms LedrappierYoung.Fourier.eventually_separated_examples
#print axioms LedrappierYoung.Fourier.fast_leaf_iff
#print axioms LedrappierYoung.Fourier.section_threshold
#print axioms LedrappierYoung.Fourier.projection_iff
#print axioms LedrappierYoung.Fourier.lift_box_dimensions
#print axioms LedrappierYoung.Fourier.strict_dimension
#print axioms LedrappierYoung.Oscillation.strict_gain
#print axioms LedrappierYoung.Vertical.theoremD_local

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `FourierExamples,
    `FourierDensity,
    `FourierSeparation,
    `TheoremBBridge.FamilyConcentration,
    `TheoremBBridge.FamilyUniform,
    `TheoremBBridge.ApproxDensity,
    `TheoremBBridge.ApproxFlat,
    `TheoremBBridge.ApproxHausdorff,
    `TheoremBBridge.ApproxPieces,
    `TheoremBBridge.ApproxVolume,
    `TheoremBBridge.ArcUnitCompare,
    `TheoremBBridge.ArcUnitField,
    `TheoremBBridge.ArcUnitGeometry,
    `TheoremBBridge.ArcUnitLimits,
    `TheoremBBridge.ArcUnitSigns,
    `TheoremBBridge.CJAlong,
    `TheoremBBridge.CJColumns,
    `TheoremBBridge.CJContinuous,
    `TheoremBBridge.CJCover,
    `TheoremBBridge.CJDescent,
    `TheoremBBridge.CJField,
    `TheoremBBridge.CJFrame,
    `TheoremBBridge.CJLimit,
    `TheoremBBridge.CJManifold,
    `TheoremBBridge.CJMetric,
    `TheoremBBridge.CJMetricCone,
    `TheoremBBridge.CJMetricLocal,
    `TheoremBBridge.CJSmooth,
    `TheoremBBridge.CJTransform,
    `TheoremBBridge.CLAxis,
    `TheoremBBridge.CLCenter,
    `TheoremBBridge.CLCircle,
    `TheoremBBridge.CLCompact,
    `TheoremBBridge.CLDescent,
    `TheoremBBridge.CLFixed,
    `TheoremBBridge.CLFlat,
    `TheoremBBridge.CLFlow,
    `TheoremBBridge.CLFoliation,
    `TheoremBBridge.CLGraph,
    `TheoremBBridge.CLIntegral,
    `TheoremBBridge.CLJoint,
    `TheoremBBridge.CLLimit,
    `TheoremBBridge.CLMatching,
    `TheoremBBridge.CLOrbit,
    `TheoremBBridge.CLPeriod,
    `TheoremBBridge.CLQuotient,
    `TheoremBBridge.CLSecant,
    `TheoremBBridge.CLShadowWindow,
    `TheoremBBridge.CLTangent,
    `TheoremBBridge.CLTolerance,
    `TheoremBBridge.CUAutomorphism,
    `TheoremBBridge.CUBlockSpectrum,
    `TheoremBBridge.CUCanonical,
    `TheoremBBridge.CUCrossing,
    `TheoremBBridge.CUEigen,
    `TheoremBBridge.CUField,
    `TheoremBBridge.CUFinal,
    `TheoremBBridge.CUFinalAngle,
    `TheoremBBridge.CUFinalHolder,
    `TheoremBBridge.CUFinalPower,
    `TheoremBBridge.CUFixed,
    `TheoremBBridge.CUFlags,
    `TheoremBBridge.CUFoliation,
    `TheoremBBridge.CUGraph,
    `TheoremBBridge.CUHyperbolic,
    `TheoremBBridge.CUIntersection,
    `TheoremBBridge.CULattice,
    `TheoremBBridge.CULimit,
    `TheoremBBridge.CUOrbit,
    `TheoremBBridge.CUPlane,
    `TheoremBBridge.CUProduct,
    `TheoremBBridge.CUTorusAtlas,
    `TheoremBBridge.CUTorusDescent,
    `TheoremBBridge.CUTorusFrame,
    `TheoremBBridge.CUTorusHaar,
    `TheoremBBridge.CUTorusHausdorff,
    `TheoremBBridge.CUTorusLipschitz,
    `TheoremBBridge.CUTorusMetric,
    `TheoremBBridge.CUTorusModel,
    `TheoremBBridge.CUTorusSmooth,
    `TheoremBBridge.CUTorusSplit,
    `TheoremBBridge.CUTorusVolume,
    `TheoremBBridge.ExampleAction,
    `TheoremBBridge.ExampleAmbient,
    `TheoremBBridge.ExampleArea,
    `TheoremBBridge.ExampleBaseLeaf,
    `TheoremBBridge.ExampleBoundary,
    `TheoremBBridge.ExampleChartTail,
    `TheoremBBridge.ExampleCircle,
    `TheoremBBridge.ExampleConditionalRate,
    `TheoremBBridge.ExampleCylinders,
    `TheoremBBridge.ExampleDrop,
    `TheoremBBridge.ExampleDropPower,
    `TheoremBBridge.ExampleEntropyCut,
    `TheoremBBridge.ExampleExact,
    `TheoremBBridge.ExampleExactLimit,
    `TheoremBBridge.ExampleFast,
    `TheoremBBridge.ExampleFiber,
    `TheoremBBridge.ExampleFrostman,
    `TheoremBBridge.ExampleGain,
    `TheoremBBridge.ExampleGap,
    `TheoremBBridge.ExampleGlobal,
    `TheoremBBridge.ExampleHaar,
    `TheoremBBridge.ExampleHaarAverage,
    `TheoremBBridge.ExampleHaarCode,
    `TheoremBBridge.ExampleHaarDefect,
    `TheoremBBridge.ExampleHaarDifference,
    `TheoremBBridge.ExampleHaarEntropy,
    `TheoremBBridge.ExampleHaarGraphs,
    `TheoremBBridge.ExampleHaarLaw,
    `TheoremBBridge.ExampleHaarLeaf,
    `TheoremBBridge.ExampleHaarLift,
    `TheoremBBridge.ExampleHaarLoss,
    `TheoremBBridge.ExampleHaarPair,
    `TheoremBBridge.ExampleHaarPartition,
    `TheoremBBridge.ExampleHaarSlice,
    `TheoremBBridge.ExampleHaarSupport,
    `TheoremBBridge.ExampleHaarTracking,
    `TheoremBBridge.ExampleHaarTube,
    `TheoremBBridge.ExampleHolder,
    `TheoremBBridge.ExampleHolderBox,
    `TheoremBBridge.ExampleHolderDimension,
    `TheoremBBridge.ExampleHolderSharp,
    `TheoremBBridge.ExampleHolderStrip,
    `TheoremBBridge.ExampleHoles,
    `TheoremBBridge.ExampleJointRadius,
    `TheoremBBridge.ExampleJointSeries,
    `TheoremBBridge.ExampleLaw,
    `TheoremBBridge.ExampleLift,
    `TheoremBBridge.ExampleLineBlocks,
    `TheoremBBridge.ExampleLoss,
    `TheoremBBridge.ExampleMass,
    `TheoremBBridge.ExampleMetric,
    `TheoremBBridge.ExampleOffset,
    `TheoremBBridge.ExamplePatch,
    `TheoremBBridge.ExamplePlane,
    `TheoremBBridge.ExampleRate,
    `TheoremBBridge.ExampleRatioLaw,
    `TheoremBBridge.ExampleRatioLawMass,
    `TheoremBBridge.ExampleSeries,
    `TheoremBBridge.ExampleSharpEntropy,
    `TheoremBBridge.ExampleStableArea,
    `TheoremBBridge.ExampleStableLine,
    `TheoremBBridge.ExampleStableProduct,
    `TheoremBBridge.ExampleStableTransfer,
    `TheoremBBridge.ExampleUpperHausdorff,
    `TheoremBBridge.ExampleVerticalBound,
    `TheoremBBridge.ExampleWindowCut,
    `TheoremBBridge.FamilyBaseLeaf,
    `TheoremBBridge.FamilyBaseLift,
    `TheoremBBridge.FamilyBijection,
    `TheoremBBridge.FamilyBox,
    `TheoremBBridge.FamilyBoxLower,
    `TheoremBBridge.FamilyData,
    `TheoremBBridge.FamilyDense,
    `TheoremBBridge.FamilyFast,
    `TheoremBBridge.FamilyFiberMetric,
    `TheoremBBridge.FamilyFiberRates,
    `TheoremBBridge.FamilyFlags,
    `TheoremBBridge.FamilyHaar,
    `TheoremBBridge.FamilyHolder,
    `TheoremBBridge.FamilyHolderGrowth,
    `TheoremBBridge.FamilyHolderLinear,
    `TheoremBBridge.FamilyHolderSharp,
    `TheoremBBridge.FamilyMeasure,
    `TheoremBBridge.FamilyOffsets,
    `TheoremBBridge.FamilyPower,
    `TheoremBBridge.FamilySeries,
    `TheoremBBridge.FamilySeriesLift,
    `TheoremBBridge.FamilySystem,
    `TheoremBBridge.FamilyTorus,
    `TheoremBBridge.FamilyUnique,
    `TheoremBBridge.GraphBound,
    `TheoremBBridge.GraphBoundLocal,
    `TheoremBBridge.LocalBox,
    `TheoremBBridge.LocalBoxPacking,
    `TheoremBBridge.LocalDensity,
    `TheoremBBridge.RealProjectiveChart,
    `TheoremBBridge.RealProjectiveMap,
    `TheoremBBridge.RealProjectiveMetric,
    `TheoremBBridge.RealProjectiveModel,
    `TheoremBBridge.RealProjectivePack,
    `TheoremBBridge.RealProjectivePlane,
    `TheoremBBridge.RealProjectiveSmooth,
    `TheoremBBridge.RealProjectiveTotal,
    `TheoremBBridge.RegularityTorus,
    `TheoremBBridge.SurfaceConstruction,
    `TheoremBBridge.SurfaceFrame,
    `TheoremBBridge.SurfaceJets,
    `TheoremBBridge.SurfaceOrbit,
    `TheoremBBridge.SurfacePair,
    `TheoremBBridge.SurfaceStrong,
    `TheoremBBridge.SurfaceWindow,
    `TheoremBBridge.TorusWindow,
    `TheoremDArcLength,
    `TheoremDCenterGraphs,
    `TheoremDFlatModel,
    `TheoremDLocal,
    `TheoremDProduct]
  let selected : NameSet := expected.foldl (fun t n => t.insert n) {}
  let mut counts : NameMap Nat := {}
  let mut total : Nat := 0
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let source := env.header.moduleNames[idx.toNat]!
    unless selected.contains source do continue
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} from {source}"
    counts := counts.insert source (counts.getD source 0 + 1)
    total := total + 1
  for m in expected do
    unless counts.contains m do throwError "No declarations from {m}"
  logInfo m!"PASS. Audited {total} distinct application declarations from {expected.length} modules."
