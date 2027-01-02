/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import Billiards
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
    unless (`Billiards).isPrefixOf mod do continue
    byModule := byModule.insert mod (byModule.getD mod 0 + 1)
    for ax in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl} ({mod})"
    n := n + 1
  let mut files : Nat := 0
  for mod in env.header.moduleNames do
    unless (`Billiards).isPrefixOf mod && mod != `Billiards do continue
    if byModule.contains mod then files := files + 1
  unless byModule.contains `Billiards.Main &&
         byModule.contains `Billiards.Joined &&
         byModule.contains `Billiards.EntropyDynamical &&
         byModule.contains `Billiards.Geometric &&
         byModule.contains `Billiards.Consequences &&
         byModule.contains `Billiards.Gluing &&
         byModule.contains `Billiards.RestartEffective do
    throwError "The audit did not find the principal billiard modules"
  logInfo m!"Billiards audit passed for {n} declarations across {files} modules with declarations."
