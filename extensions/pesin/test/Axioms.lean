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

/- Check every declaration in the bridge and the three paper modules,
including private theorems, by the source module in the environment. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let expected := [
    `PesinBridge.AEPast, `PesinBridge.AbsoluteHolonomy, `PesinBridge.Affine,
    `PesinBridge.AffinePatch, `PesinBridge.AreaBound, `PesinBridge.Atlas,
    `PesinBridge.AtomBound, `PesinBridge.AveragedTube, `PesinBridge.Backwards,
    `PesinBridge.BallDomination, `PesinBridge.Band, `PesinBridge.BiLipschitz,
    `PesinBridge.BlockJacobian, `PesinBridge.Blocks, `PesinBridge.BorelLift,
    `PesinBridge.BoxApproximation, `PesinBridge.BoxComparison, `PesinBridge.BoxCoordinates,
    `PesinBridge.BoxHolonomy, `PesinBridge.BoxTransfer, `PesinBridge.Center,
    `PesinBridge.ChangeRate, `PesinBridge.ChartPatch, `PesinBridge.CompactBlock,
    `PesinBridge.CompactHausdorff, `PesinBridge.CompactImageBound, `PesinBridge.ComplementProjection,
    `PesinBridge.Composition, `PesinBridge.Conditioning, `PesinBridge.CrossPositive,
    `PesinBridge.DenseProjection, `PesinBridge.Discs, `PesinBridge.DisjointPatches,
    `PesinBridge.DiskProjectionPatch, `PesinBridge.Entire, `PesinBridge.EntropyGap,
    `PesinBridge.EntropyRigidity, `PesinBridge.FastArea, `PesinBridge.FastAtoms,
    `PesinBridge.FastBox, `PesinBridge.FastBoxConstruction, `PesinBridge.FastBoxShrink,
    `PesinBridge.FastBoxSweep, `PesinBridge.FastDensity, `PesinBridge.FastFubini,
    `PesinBridge.FastGeneration, `PesinBridge.FastPartition, `PesinBridge.FiberDomination,
    `PesinBridge.FiniteNames, `PesinBridge.FiniteRate, `PesinBridge.FiniteShannon,
    `PesinBridge.FlatCoordinates, `PesinBridge.FrameDimension, `PesinBridge.FrequentMass,
    `PesinBridge.FubiniAtoms, `PesinBridge.GapCone, `PesinBridge.GapHolonomy,
    `PesinBridge.GapPartner, `PesinBridge.GapSequence, `PesinBridge.GeneratingLaws,
    `PesinBridge.Germ, `PesinBridge.Gibbs, `PesinBridge.Global,
    `PesinBridge.GraphEntropy, `PesinBridge.GraphLoss, `PesinBridge.GraphSubordinate,
    `PesinBridge.HolonomyApproximation, `PesinBridge.HolonomyLimit, `PesinBridge.Immersion,
    `PesinBridge.Intrinsic, `PesinBridge.Inverse, `PesinBridge.JacobianDistortion,
    `PesinBridge.JacobianEntropy, `PesinBridge.JacobianIterate, `PesinBridge.JoinMass,
    `PesinBridge.KernelCode, `PesinBridge.LawCode, `PesinBridge.LeafVolumeSupport,
    `PesinBridge.Leaves, `PesinBridge.Lift, `PesinBridge.LiftEntropy,
    `PesinBridge.LiftLabel, `PesinBridge.LinearFast, `PesinBridge.LocalComparison,
    `PesinBridge.LocalInverse, `PesinBridge.LossDichotomy, `PesinBridge.LowerBalls,
    `PesinBridge.Manifold, `PesinBridge.MassRatio, `PesinBridge.MatchedSections,
    `PesinBridge.MeanTransfer, `PesinBridge.MeasurableAnchor, `PesinBridge.Nonlinear,
    `PesinBridge.Orbit, `PesinBridge.Paired, `PesinBridge.Paper,
    `PesinBridge.ParallelSections, `PesinBridge.PartialEntropy, `PesinBridge.PatchCover,
    `PesinBridge.Plateau, `PesinBridge.PositiveStep, `PesinBridge.Projection,
    `PesinBridge.ProjectionBlock, `PesinBridge.Rates, `PesinBridge.RecurrentComparison,
    `PesinBridge.RecurrentSlices, `PesinBridge.ReturnDistortion, `PesinBridge.ReturnShrink,
    `PesinBridge.Saturation, `PesinBridge.SaturationLaws, `PesinBridge.SeparatedCenters,
    `PesinBridge.SequenceAtlas, `PesinBridge.SequenceBlock, `PesinBridge.SequenceBounds,
    `PesinBridge.SequenceCharts, `PesinBridge.SequenceConjugacy, `PesinBridge.SequenceCutoff,
    `PesinBridge.SequencePast, `PesinBridge.SequenceSmall, `PesinBridge.SequenceTracks,
    `PesinBridge.SequenceWindow, `PesinBridge.SequenceZoom, `PesinBridge.ShannonLimit,
    `PesinBridge.SheetParameter, `PesinBridge.Shift, `PesinBridge.SliceTransfer,
    `PesinBridge.SlowCone, `PesinBridge.SmoothFactor, `PesinBridge.SmoothVolumeClass,
    `PesinBridge.Spectrum, `PesinBridge.SublinearVisits, `PesinBridge.Submersion,
    `PesinBridge.Support, `PesinBridge.SupportGerm, `PesinBridge.TerminalComparison,
    `PesinBridge.TerminalOrbit, `PesinBridge.TerminalPacking, `PesinBridge.TheoremABox,
    `PesinBridge.TheoremADensity, `PesinBridge.TheoremAEntropy, `PesinBridge.TheoremAPacking,
    `PesinBridge.TheoremAPartitions, `PesinBridge.TrackedBox, `PesinBridge.TrackedSubbox,
    `PesinBridge.TrackedWindows, `PesinBridge.Transfer, `PesinBridge.Tube,
    `PesinBridge.TubeBlock, `PesinBridge.TubeClearance, `PesinBridge.TubeCode,
    `PesinBridge.TubeCountable, `PesinBridge.TubeDistance, `PesinBridge.TubeFinite,
    `PesinBridge.TubeGlobal, `PesinBridge.TubeKernel, `PesinBridge.TubeLabel,
    `PesinBridge.TubeLeaf, `PesinBridge.TubeLocal, `PesinBridge.TubeMeasurable,
    `PesinBridge.TubePartner, `PesinBridge.TubeReference, `PesinBridge.TubeSlicing,
    `PesinBridge.Uniform, `PesinBridge.UniformJacobian, `PesinBridge.UniformPair,
    `PesinBridge.UniformSlope, `PesinBridge.VolumeJacobian, `PesinBridge.Whole,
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
