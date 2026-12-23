/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import SmoothDynamicsErgodic
import Lean

open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut byModule : NameMap Nat := {}
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`SmoothDynamicsErgodic).isPrefixOf mod do continue
    byModule := byModule.insert mod (byModule.getD mod 0 + 1)
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    n := n + 1
  for mod in [`SmoothDynamicsErgodic.Ambiguity, `SmoothDynamicsErgodic.Approximate,
      `SmoothDynamicsErgodic.Basic, `SmoothDynamicsErgodic.BundleSpectrum,
      `SmoothDynamicsErgodic.ConstantRanks, `SmoothDynamicsErgodic.ExactDimension,
      `SmoothDynamicsErgodic.Exceptional, `SmoothDynamicsErgodic.Recovery,
      `SmoothDynamicsErgodic.ExactFlags, `SmoothDynamicsErgodic.FiltrationInfo,
      `SmoothDynamicsErgodic.Generator, `SmoothDynamicsErgodic.LedrappierYoung,
      `SmoothDynamicsErgodic.LowerDimension, `SmoothDynamicsErgodic.MatrixFlags,
      `SmoothDynamicsErgodic.MovingMaker, `SmoothDynamicsErgodic.Orbit,
      `SmoothDynamicsErgodic.Project, `SmoothDynamicsErgodic.RectangleRate,
      `SmoothDynamicsErgodic.ReturnWindow, `SmoothDynamicsErgodic.Tangent] do
    unless byModule.contains mod do throwError "No declarations audited for {mod}"
    logInfo m!"{mod}: {byModule.getD mod 0} declarations"
  logInfo m!"SmoothDynamicsErgodic passed the audit for {n} declarations."


#print axioms SmoothDynamicsErgodic.moving_maker
#print axioms SmoothDynamicsErgodic.filtration_info
#print axioms SmoothDynamicsErgodic.rectangle_rate
#print axioms SmoothDynamicsErgodic.two_rate
#print axioms SmoothDynamicsErgodic.exact_on_plaques
#print axioms SmoothDynamicsErgodic.ae_ball_bound_of_lowerHD
#print axioms SmoothDynamicsErgodic.ReturnWindow.ae_hit
#print axioms SmoothDynamicsErgodic.ReturnWindow.Visits.lower
#print axioms SmoothDynamicsErgodic.ReturnWindow.Visits.upper
#print axioms SmoothDynamics.Frame.oseledets_splitting
#print axioms SmoothDynamics.Frame.spectrum
#print axioms SmoothDynamics.ExactFlags.ae_result
