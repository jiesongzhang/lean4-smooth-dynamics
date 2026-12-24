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

#print axioms InvariantGraphs.exists_increasing_lift_label
#print axioms InvariantGraphs.nameGenerates_of_fast
#print axioms InvariantGraphs.finiteStep_iff_bddAbove
#print axioms InvariantGraphs.entropy_rigidity
#print axioms InvariantGraphs.FastRefinement.conditional_invariance
#print axioms InvariantGraphs.FastRefinement.graph_subordinate
#print axioms InvariantGraphs.FastRefinement.comparison
#print axioms InvariantGraphs.conditional_fast_iff_saturation
#print axioms InvariantGraphs.BasePartition.loss_dichotomy
#print axioms InvariantGraphs.SubordinateMod.cross_positive
#print axioms InvariantGraphs.mean_transfer
#print axioms InvariantGraphs.stepRate_of_overlap
#print axioms InvariantGraphs.IncreasingSubordinate.same_rate
#print axioms InvariantGraphs.HasFastEntropy.unique
#print axioms InvariantGraphs.HasFastEntropy.unique_in_gap
#print axioms InvariantGraphs.theoremA_entropy
#print axioms InvariantGraphs.measurable_hausdorff_fiber
#print axioms InvariantGraphs.ae_finite_tube_volume
#print axioms InvariantGraphs.exists_fast_partition
#print axioms InvariantGraphs.ae_tube_subset_fastLeaf
#print axioms InvariantGraphs.FastAtoms.reference
#print axioms InvariantGraphs.countable_fast_labels
#print axioms InvariantGraphs.fastFubini_of_plaque_chart
#print axioms InvariantGraphs.FastFubini.law_ac
#print axioms InvariantGraphs.ae_fastLeaf_area
#print axioms InvariantGraphs.LeafJacobian.density
#print axioms InvariantGraphs.LeafJacobian.entropy
#print axioms InvariantGraphs.theoremA_partitions
#print axioms InvariantGraphs.theoremA_density
#print axioms InvariantGraphs.exists_fast_box
#print axioms InvariantGraphs.FastBox.holonomy_spec
#print axioms InvariantGraphs.FastBox.cont_holonomy
#print axioms InvariantGraphs.FastBox.holonomyHomeomorph
#print axioms InvariantGraphs.FastBox.comparison_of_approximation
#print axioms InvariantGraphs.FastBox.comparison_of_covers
#print axioms InvariantGraphs.PositiveChartVolume.of_extChartAt
#print axioms InvariantGraphs.PositiveChartVolume.measureClass
#print axioms InvariantGraphs.hausdorff_finite_and_lower_balls
#print axioms InvariantGraphs.ac_of_averaged_ball
#print axioms InvariantGraphs.overlap_of_positive_scales
#print axioms InvariantGraphs.FastBox.fastFubini_of_local
#print axioms InvariantGraphs.ae_sublinear_visits
#print axioms InvariantGraphs.ForwardHolderBlock.past
#print axioms InvariantGraphs.ae_area_bound
#print axioms InvariantGraphs.FastAtoms.volumeJacobian_of_block
#print axioms InvariantGraphs.theoremA_box
#print axioms SmoothDynamics.Pesin.absolute_continuity_gap_holonomy
#print axioms SmoothDynamics.Pesin.GapSequence.IsFastHolonomy.measureClass
#print axioms SmoothDynamics.Pesin.GapSequence.IsFastHolonomy.comp
#print axioms SmoothDynamics.Pesin.exists_uniform_patches
#print axioms SmoothDynamics.Pesin.UniformPatches.volume_of_covers
#print axioms SmoothDynamics.Pesin.exists_uniform_det_bound
#print axioms InvariantGraphs.exists_tracked_subbox
#print axioms InvariantGraphs.FastBox.recurrent_slices
#print axioms InvariantGraphs.FastBox.fastFubini_of_return_packing
#print axioms InvariantGraphs.theoremA_packing
#print axioms SmoothDynamics.Pesin.GapSequence.past_le_of_section
#print axioms SmoothDynamics.Pesin.GapSequence.past_le_of_section_tracks
#print axioms SmoothDynamics.Pesin.exists_separated_centers
#print axioms SmoothDynamics.Pesin.exists_multiplicity_bound
#print axioms SmoothDynamics.Pesin.exists_packet_bound
#print axioms SmoothDynamics.Pesin.GapSequence.terminalDist_le
#print axioms SmoothDynamics.Pesin.terminalComparison_of_charts
#print axioms InvariantGraphs.FastBox.returnPacking_of_terminal
#print axioms InvariantGraphs.exists_aligned_projection_family
#print axioms InvariantGraphs.FastDisk.exists_aligned_patch
#print axioms InvariantGraphs.exists_outer_projection_block
#print axioms InvariantGraphs.exists_aligned_box
#print axioms InvariantGraphs.exists_return_anchors
#print axioms InvariantGraphs.FastBox.packet_of_chart
#print axioms InvariantGraphs.FastBox.returnPacking_of_charts
#print axioms InvariantGraphs.FastBox.fastFubini_of_charts
#print axioms InvariantGraphs.fastFubini_of_frames
#print axioms InvariantGraphs.fastFubini_of_gap
#print axioms InvariantGraphs.theoremA_fubini
#print axioms SmoothDynamics.Pesin.GapLinearData.exists_chart_pairs
#print axioms SmoothDynamics.Pesin.GapLinearData.exists_return_scale
#print axioms SmoothDynamics.Pesin.GapLinearData.Realizes.lift_window
#print axioms SmoothDynamics.Pesin.GapLinearData.Realizes.return_chart
#print axioms InvariantGraphs.fastLeaf_gap_control_topology
#print axioms InvariantGraphs.measurable_tubeLogJacobian
#print axioms InvariantGraphs.exists_plaque_ratio
#print axioms InvariantGraphs.TubeTopology.transportJacobian
#print axioms InvariantGraphs.ae_tube_jacobian
#print axioms InvariantGraphs.fastFubini_of_spectrum
#print axioms InvariantGraphs.tubeLogJacobian_iterate
#print axioms InvariantGraphs.PairAtlas.exists_J_bound
#print axioms InvariantGraphs.PairAtlas.initial_window
#print axioms InvariantGraphs.PairAtlas.orbit_tangent
#print axioms InvariantGraphs.PairAtlas.exists_metric_bound
#print axioms InvariantGraphs.PairAtlas.exists_log_area_bound
#print axioms InvariantGraphs.fast_pointwise_holder
#print axioms InvariantGraphs.forwardHolderBlock_of_pointwise
#print axioms InvariantGraphs.forwardHolderBlock_of_gap
#print axioms InvariantGraphs.theoremA_formula
#print axioms InvariantGraphs.fast_entropy_of_spectrum
#print axioms InvariantGraphs.holder_of_lift
#print axioms InvariantGraphs.holder_parameter_lift
#print axioms InvariantGraphs.DiskProjection.center_lower
#print axioms InvariantGraphs.ae_tubeLower_all_radii
#print axioms InvariantGraphs.injective_deriv_of_lower
#print axioms InvariantGraphs.holder_symm_of_bijective
#print axioms InvariantGraphs.holder_equiv_of_tubeLower
#print axioms InvariantGraphs.ae_regular_fast_pair
#print axioms InvariantGraphs.theoremA_zero
#print axioms InvariantGraphs.weakFlag_gain
#print axioms InvariantGraphs.weakFlag_dimension
#print axioms InvariantGraphs.FastRefinement.projected_loss_rate
#print axioms InvariantGraphs.lowerHD_graph_of_conditional_exponents
#print axioms InvariantGraphs.FastAtoms.diameter_blocks
#print axioms InvariantGraphs.ae_lowerExponent_of_ac_hausdorff
#print axioms InvariantGraphs.window_mass_le
#print axioms InvariantGraphs.LocalLossTest.dimension
#print axioms InvariantGraphs.WindowTracking.loss_test
#print axioms InvariantGraphs.WindowTracking.separation
#print axioms InvariantGraphs.windowGeometry_sharp
#print axioms InvariantGraphs.windowBlocking
#print axioms InvariantGraphs.ae_vertical_tangent_bound
#print axioms InvariantGraphs.vertical_secant
#print axioms InvariantGraphs.verticalWindowBound_of_rates
#print axioms InvariantGraphs.window_packing
#print axioms InvariantGraphs.window_gain
#print axioms InvariantGraphs.theoremA
#print axioms InvariantGraphs.theoremC
#print axioms InvariantGraphs.theoremD_of_slope_comparisons
#print axioms InvariantGraphs.no_gain_leaf_Lipschitz_C1
#print axioms InvariantGraphs.strict_gain_of_rough_C1
#print axioms InvariantGraphs.CenterArc.Flow.Typical.witness
#print axioms InvariantGraphs.CenterArc.InvariantLine.singular
#print axioms InvariantGraphs.CenterProjective.InvariantFrame.vertical_rates
#print axioms InvariantGraphs.WindowTracking.tube_of_no_gain
#print axioms InvariantGraphs.SlopeSum.signed_error
#print axioms InvariantGraphs.ExampleCat.two_graphs
#print axioms InvariantGraphs.ExampleProjective.compact_plane
#print axioms InvariantGraphs.ExampleProjective.skew_rates
#print axioms InvariantGraphs.ae_leafBall_topology
#print axioms InvariantGraphs.critical_disk_rate
#print axioms InvariantGraphs.ae_leafBall_separation
#print axioms InvariantGraphs.ae_leafBall_upper
#print axioms InvariantGraphs.tube_lift_of_vertical_positive

/- Check every declaration in the bridge and the three paper modules,
including private theorems, by the source module in the environment. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `PesinBridge.DArcAE,
    `PesinBridge.DArcCenter,
    `PesinBridge.DArcCross,
    `PesinBridge.DArcEstimates,
    `PesinBridge.DArcFlow,
    `PesinBridge.DArcLength,
    `PesinBridge.DArcODE,
    `PesinBridge.DArcPatch,
    `PesinBridge.DArcSingular,
    `PesinBridge.DArcWitness,
    `PesinBridge.DBase,
    `PesinBridge.DBox,
    `PesinBridge.DCenter,
    `PesinBridge.DFastClosed,
    `PesinBridge.DFastCode,
    `PesinBridge.DFastLabel,
    `PesinBridge.DFastLip,
    `PesinBridge.DFastSupport,
    `PesinBridge.DFromAngle,
    `PesinBridge.DGain,
    `PesinBridge.DOscillation,
    `PesinBridge.DOscillationAE,
    `PesinBridge.DOscillationRate,
    `PesinBridge.DOscillationVisit,
    `PesinBridge.DProjective,
    `PesinBridge.DProjectiveChart,
    `PesinBridge.DProjectiveIntrinsic,
    `PesinBridge.DProjectiveRates,
    `PesinBridge.DRegularity,
    `PesinBridge.DSlopeComparisons,
    `PesinBridge.DSlopeError,
    `PesinBridge.DSlopeSum,
    `PesinBridge.DVertical,
    `PesinBridge.DVerticalCharts,
    `PesinBridge.DVerticalGrowth,
    `PesinBridge.ExampleCat,
    `PesinBridge.ExampleGraphs,
    `PesinBridge.ExampleOscillation,
    `PesinBridge.ExampleProjective,
    `PesinBridge.ExampleProjectiveChart,
    `PesinBridge.ExampleProjectiveSkew,
    `PesinBridge.ExampleRecurrence,
    `PesinBridge.ExampleScalar,
    `PesinBridge.ExampleSeparation,
    `PesinBridge.ExampleSpectrum,
    `PesinBridge.ExampleSpectrumDefs,
    `PesinBridge.ExampleUpper,
    `PesinBridge.CChoose,
    `PesinBridge.CFlag,
    `PesinBridge.CGaps,
    `PesinBridge.CGapsChart,
    `PesinBridge.CGapsLower,
    `PesinBridge.CGapsPast,
    `PesinBridge.CGapsReturn,
    `PesinBridge.CGapsWitness,
    `PesinBridge.CGeometry,
    `PesinBridge.CInnerBlocks,
    `PesinBridge.CInnerDecay,
    `PesinBridge.CInnerInverse,
    `PesinBridge.CInnerLeaf,
    `PesinBridge.CInnerPositive,
    `PesinBridge.CInnerSelection,
    `PesinBridge.CInnerSmooth,
    `PesinBridge.CInnerVertical,
    `PesinBridge.CLength,
    `PesinBridge.CLengthBlock,
    `PesinBridge.CLengthCone,
    `PesinBridge.CLengthDisk,
    `PesinBridge.CLengthLift,
    `PesinBridge.CLengthLocal,
    `PesinBridge.CLengthMeas,
    `PesinBridge.CLengthPair,
    `PesinBridge.CLengthTopology,
    `PesinBridge.CLengthUpper,
    `PesinBridge.CPointwise,
    `PesinBridge.CResult,
    `PesinBridge.CSelect,
    `PesinBridge.TheoremC,
    `PesinBridge.AEPast, `PesinBridge.AbsoluteHolonomy, `PesinBridge.Affine,
    `PesinBridge.AffinePatch, `PesinBridge.AlignedBox, `PesinBridge.AlignedProjection,
    `PesinBridge.AreaBound, `PesinBridge.Atlas, `PesinBridge.AtomBound,
    `PesinBridge.AveragedTube, `PesinBridge.Backwards, `PesinBridge.BallDomination,
    `PesinBridge.Band, `PesinBridge.BiLipschitz, `PesinBridge.BlockJacobian,
    `PesinBridge.Blocks, `PesinBridge.BorelLift, `PesinBridge.BoxApproximation,
    `PesinBridge.BoxComparison, `PesinBridge.BoxCoordinates, `PesinBridge.BoxHolonomy,
    `PesinBridge.BoxTransfer, `PesinBridge.Center, `PesinBridge.CenterLower,
    `PesinBridge.ChangeRate, `PesinBridge.ChartPairs, `PesinBridge.ChartPatch,
    `PesinBridge.ChartTopology, `PesinBridge.CollarDerivative, `PesinBridge.CollarPatch,
    `PesinBridge.CompactBlock, `PesinBridge.CompactHausdorff, `PesinBridge.CompactImageBound,
    `PesinBridge.ComplementProjection, `PesinBridge.Composition, `PesinBridge.Conditioning,
    `PesinBridge.CrossPositive, `PesinBridge.DenseProjection, `PesinBridge.Discs,
    `PesinBridge.DisjointPatches, `PesinBridge.DiskProjectionPatch, `PesinBridge.Entire,
    `PesinBridge.EntropyGap, `PesinBridge.EntropyRigidity, `PesinBridge.FastArea,
    `PesinBridge.FastAtoms, `PesinBridge.FastBox, `PesinBridge.FastBoxConstruction,
    `PesinBridge.FastBoxShrink, `PesinBridge.FastBoxSweep, `PesinBridge.FastDensity,
    `PesinBridge.FastEntropyFormula, `PesinBridge.FastFubini, `PesinBridge.FastGeneration,
    `PesinBridge.FastPartition, `PesinBridge.FiberDomination, `PesinBridge.FiniteLift,
    `PesinBridge.FiniteNames, `PesinBridge.FiniteRate, `PesinBridge.FiniteShannon,
    `PesinBridge.FlatCoordinates, `PesinBridge.FrameDimension, `PesinBridge.FrameFubini,
    `PesinBridge.FrequentMass, `PesinBridge.FubiniAtoms, `PesinBridge.FubiniCharts,
    `PesinBridge.GapCone, `PesinBridge.GapFubini, `PesinBridge.GapHolonomy,
    `PesinBridge.GapPartner, `PesinBridge.GapSequence, `PesinBridge.GapTopology,
    `PesinBridge.GeneratingLaws, `PesinBridge.Germ, `PesinBridge.Gibbs,
    `PesinBridge.Global, `PesinBridge.GraphBall, `PesinBridge.GraphBallBase,
    `PesinBridge.GraphBallComparison, `PesinBridge.GraphBallDistribution, `PesinBridge.GraphBallWindow,
    `PesinBridge.GraphEntropy, `PesinBridge.GraphLoss, `PesinBridge.GraphSubordinate,
    `PesinBridge.HolderLift, `PesinBridge.HolonomyApproximation, `PesinBridge.HolonomyLimit,
    `PesinBridge.Immersion, `PesinBridge.InitialTangent, `PesinBridge.InitialWindow,
    `PesinBridge.Intrinsic, `PesinBridge.IntrinsicArea, `PesinBridge.Inverse,
    `PesinBridge.IteratedPlaque, `PesinBridge.JacobianBlock, `PesinBridge.JacobianDistortion,
    `PesinBridge.JacobianEntropy, `PesinBridge.JacobianIterate, `PesinBridge.JoinMass,
    `PesinBridge.KernelCode, `PesinBridge.LabelRate, `PesinBridge.LabelRateCompact,
    `PesinBridge.LabelRateDiameter, `PesinBridge.LabelRateTest, `PesinBridge.LawCode,
    `PesinBridge.LeafDiffeomorphism, `PesinBridge.LeafLift, `PesinBridge.LeafVolumeSupport,
    `PesinBridge.Leaves, `PesinBridge.Lift, `PesinBridge.LiftEntropy,
    `PesinBridge.LiftLabel, `PesinBridge.LinearFast, `PesinBridge.LocalComparison,
    `PesinBridge.LocalInverse, `PesinBridge.LossDichotomy, `PesinBridge.LowerBalls,
    `PesinBridge.LowerDerivative, `PesinBridge.Manifold, `PesinBridge.MassRatio,
    `PesinBridge.MatchedSections, `PesinBridge.MeanTransfer, `PesinBridge.MeasurableAnchor,
    `PesinBridge.Nonlinear, `PesinBridge.Orbit, `PesinBridge.OrbitTangent,
    `PesinBridge.OrbitTopology, `PesinBridge.OrbitWindow, `PesinBridge.OuterBlock,
    `PesinBridge.PairCoordinates, `PesinBridge.PairMetric, `PesinBridge.Paired,
    `PesinBridge.PairedAtlas, `PesinBridge.Paper, `PesinBridge.ParallelSections,
    `PesinBridge.PartialEntropy, `PesinBridge.PatchCover, `PesinBridge.PlaqueRatio,
    `PesinBridge.Plateau, `PesinBridge.PointwiseBlock, `PesinBridge.PointwiseHolder,
    `PesinBridge.PositiveStep, `PesinBridge.Projection, `PesinBridge.ProjectionBlock,
    `PesinBridge.RateWindow, `PesinBridge.Rates, `PesinBridge.RealPacket,
    `PesinBridge.RecurrentComparison, `PesinBridge.RecurrentProjection, `PesinBridge.RecurrentSlices,
    `PesinBridge.RelativeArea, `PesinBridge.ReturnAnchors, `PesinBridge.ReturnChart,
    `PesinBridge.ReturnDistortion, `PesinBridge.ReturnPacking, `PesinBridge.ReturnRealization,
    `PesinBridge.ReturnScale, `PesinBridge.ReturnShrink, `PesinBridge.Saturation,
    `PesinBridge.SaturationLaws, `PesinBridge.SeparatedCenters, `PesinBridge.SequenceAtlas,
    `PesinBridge.SequenceBlock, `PesinBridge.SequenceBounds, `PesinBridge.SequenceCharts,
    `PesinBridge.SequenceConjugacy, `PesinBridge.SequenceCutoff, `PesinBridge.SequencePast,
    `PesinBridge.SequenceSmall, `PesinBridge.SequenceTracks, `PesinBridge.SequenceWindow,
    `PesinBridge.SequenceZoom, `PesinBridge.ShannonLimit, `PesinBridge.SheetParameter,
    `PesinBridge.Shift, `PesinBridge.SliceTransfer, `PesinBridge.SlowCone,
    `PesinBridge.SmoothFactor, `PesinBridge.SmoothVolumeClass, `PesinBridge.Spectrum,
    `PesinBridge.SublinearVisits, `PesinBridge.Submersion, `PesinBridge.Support,
    `PesinBridge.SupportGerm, `PesinBridge.TangentGrowth, `PesinBridge.TerminalComparison,
    `PesinBridge.TerminalOrbit, `PesinBridge.TerminalPacking, `PesinBridge.TheoremA,
    `PesinBridge.TheoremABox, `PesinBridge.TheoremADensity, `PesinBridge.TheoremAEntropy,
    `PesinBridge.TheoremAFormula, `PesinBridge.TheoremAFubini, `PesinBridge.TheoremAPacking,
    `PesinBridge.TheoremAPartitions, `PesinBridge.TheoremAZero, `PesinBridge.TrackedBox,
    `PesinBridge.TrackedSubbox, `PesinBridge.TrackedWindows, `PesinBridge.Transfer,
    `PesinBridge.Tube, `PesinBridge.TubeBlock, `PesinBridge.TubeClearance,
    `PesinBridge.TubeCode, `PesinBridge.TubeCountable, `PesinBridge.TubeDistance,
    `PesinBridge.TubeFinite, `PesinBridge.TubeGlobal, `PesinBridge.TubeIterate,
    `PesinBridge.TubeKernel, `PesinBridge.TubeLabel, `PesinBridge.TubeLeaf,
    `PesinBridge.TubeLocal, `PesinBridge.TubeLower, `PesinBridge.TubeMeasurable,
    `PesinBridge.TubePartner, `PesinBridge.TubePositive, `PesinBridge.TubeRatio,
    `PesinBridge.TubeRatioLimit, `PesinBridge.TubeReference, `PesinBridge.TubeSlicing,
    `PesinBridge.TubeTest, `PesinBridge.TubeTopology, `PesinBridge.Uniform,
    `PesinBridge.UniformJacobian, `PesinBridge.UniformPair, `PesinBridge.UniformSlope,
    `PesinBridge.VolumeJacobian, `PesinBridge.WeakFlag, `PesinBridge.Whole,
    `PesinBridge.WindowBirkhoff, `PesinBridge.WindowBlocking, `PesinBridge.WindowCharts,
    `PesinBridge.WindowCut, `PesinBridge.WindowDimension, `PesinBridge.WindowExcursion,
    `PesinBridge.WindowGain, `PesinBridge.WindowGeometry, `PesinBridge.WindowLimit,
    `PesinBridge.WindowLinear, `PesinBridge.WindowMajorant, `PesinBridge.WindowOuter,
    `PesinBridge.WindowPacking, `PesinBridge.WindowReverse, `PesinBridge.WindowSecant,
    `PesinBridge.WindowSelection, `PesinBridge.WindowSeparation, `PesinBridge.WindowSmooth,
    `PesinBridge.WindowTangent, `PesinBridge.WindowTower, `PesinBridge.WindowTracking,
    `PesinBridge.WindowTrackingStep, `PesinBridge.WindowVertical,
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
