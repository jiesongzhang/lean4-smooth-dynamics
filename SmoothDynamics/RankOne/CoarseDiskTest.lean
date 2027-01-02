/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module


public import SmoothDynamics.RankOne.CoarsePeriodicSmooth
public import SmoothDynamics.RankOne.CoarseExtension

/-!
# One ambient test for local stable disks

Uniform derivative estimates after a single smooth embedding imply the
same bounds for every smooth observation. No bounds on the geometry of
the image outside the local disks are needed.
-/

@[expose] public section

open Bundle Function Set Manifold
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

universe u

variable {X E H : Type*} {J W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [CompactSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {p : X → J → X} {e : X → W}
    {c : X → J → J} {r : ℝ} {F : X ≃ₘ⟮I, I⟯ X}

/-- Uniform smooth bounds in one embedding suffice. -/
theorem SmoothLocalStable.of_observation (S : LocalStable F.toHomeomorph p c r)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (hc : ∀ R : ℝ, SmoothDisk c R) (hl : ∀ x z, Injective (fderiv ℝ (c x) z))
    (hp : ∀ x z, ‖z‖ < r → ContMDiffAt 𝓘(ℝ, J) I ∞ (p x) z)
    (hd : ∀ x z, ‖z‖ < r → Injective (fderiv ℝ (e ∘ p x) z))
    (h : SmoothDisk (fun x ↦ e ∘ p x) r) :
    SmoothLocalStable I e F.toHomeomorph p c r := by
  let := FiniteDimensional.proper ℝ W
  refine ⟨S, F.contMDiff, F.symm.contMDiff, hc, hl, hp, hd, ?_⟩
  intro φ hφ
  obtain ⟨b, hb, hx⟩ := extend_observation he hj hi hφ
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuous.continuousOn
  have hs : SmoothDisk (fun _ : X ↦ b) (C + 1) :=
    SmoothDisk.of_continuous (fun _ ↦ hb) (fun k ↦
      (hb.continuous_iteratedFDeriv (m := k) (by simp)).comp continuous_snd)
  have hm (x : X) (z : J) (_ : ‖z‖ < r) : ‖(e ∘ p x) z‖ < C + 1 :=
    (hC (p x z) (mem_univ _)).trans_lt (lt_add_one _)
  apply (hs.comp h hm).congr
  intro x z _
  exact Filter.Eventually.of_forall fun w ↦ (hx (p x w)).symm

end SmoothDynamics.RankOne.Coarse
