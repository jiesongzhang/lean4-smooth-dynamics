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
  for (decl, _) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    unless (`SmoothDynamicsErgodic).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    n := n + 1
  if n == 0 then throwError "The optional module was not checked"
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
