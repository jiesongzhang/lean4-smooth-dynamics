/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import SmoothDynamics
import Lean

/- Audit by source module, including private and generated declarations. -/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut byModule : NameMap Nat := {}
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`SmoothDynamics).isPrefixOf mod do continue
    byModule := byModule.insert mod (byModule.getD mod 0 + 1)
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} ({mod})"
    n := n + 1
  for mod in [`SmoothDynamics.BallVolume, `SmoothDynamics.BoundaryClearance,
      `SmoothDynamics.ConditionalCylinder, `SmoothDynamics.ConditionalPlaques,
      `SmoothDynamics.ConditionalTower, `SmoothDynamics.ConditionalTransport,
      `SmoothDynamics.DerivativeCocycle, `SmoothDynamics.EntropyDimension,
      `SmoothDynamics.FastLeaves, `SmoothDynamics.GraphDimension,
      `SmoothDynamics.GrowthTransport, `SmoothDynamics.InfoLimit,
      `SmoothDynamics.LocalDimension, `SmoothDynamics.PesinBlocks,
      `SmoothDynamics.QuotientFlags, `SmoothDynamics.StableGraph,
      `SmoothDynamics.Subordinate, `SmoothDynamics.TwoSpeed, `SmoothDynamics.RectangleMass,
      `SmoothDynamics.TransverseDimension, `SmoothDynamics.ConeRates, `SmoothDynamics.ErgodicGraph,
      `SmoothDynamics.GraphPacking, `SmoothDynamics.HolderRemainder, `SmoothDynamics.PartialGrowth,
      `SmoothDynamics.JacobianDistortion, `SmoothDynamics.IntervalVelocity, `SmoothDynamics.TorusShear,
      `SmoothDynamics.Frame, `SmoothDynamics.RiemannianVolume, `SmoothDynamics.Submersion,
      `SmoothDynamics.WeightedPlaque,
      `SmoothDynamics.RankOne.Absorption,
      `SmoothDynamics.RankOne.Blocks,
      `SmoothDynamics.RankOne.ChainRule,
      `SmoothDynamics.RankOne.Chart,
      `SmoothDynamics.RankOne.Displacement,
      `SmoothDynamics.RankOne.Endpoint,
      `SmoothDynamics.RankOne.Fitting,
      `SmoothDynamics.RankOne.Growth,
      `SmoothDynamics.RankOne.Interpolation,
      `SmoothDynamics.RankOne.JetEmbedding,
      `SmoothDynamics.RankOne.JetLimit,
      `SmoothDynamics.RankOne.JetProper,
      `SmoothDynamics.RankOne.JetRegularity,
      `SmoothDynamics.RankOne.Plaque,
      `SmoothDynamics.RankOne.Projection,
      `SmoothDynamics.RankOne.QuotientAction,
      `SmoothDynamics.RankOne.SecondOrder,
      `SmoothDynamics.RankOne.Splitting,
      `SmoothDynamics.RankOne.Wall] do
    unless byModule.contains mod do throwError "No declarations audited for {mod}"
    logInfo m!"{mod}: {byModule.getD mod 0} declarations"
  logInfo m!"Axiom audit passed for {n} declarations (including generated constants)."
