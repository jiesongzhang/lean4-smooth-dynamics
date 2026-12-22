/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
import SmoothDynamicsErgodic

/-! Regression tests for the manifold theorems through the optional public import. -/

open SmoothDynamics MeasureTheory Manifold Bundle Module

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {n : ℕ} {N : Type} [TopologicalSpace N] [MeasurableSpace N]
    [T2Space N] [CompactSpace N] [BorelSpace N] [ChartedSpace E(n) N]
    [IsManifold I(n) 1 N] [RiemannianBundle T(n,N)]
    [IsContinuousRiemannianBundle E(n) T(n,N)]
    {μ : Measure N} [IsProbabilityMeasure μ] {F : N ≃ N}

/-- The same multiplicity function works simultaneously at almost all points. -/
example (he : Ergodic F μ) (hF : ContMDiff I(n) I(n) 1 F)
    (hi : ContMDiff I(n) I(n) 1 F.symm) :
    ∃ m : ℝ → ℕ, ∀ᵐ z ∂μ, ∃ W, Frame.TangentSplitting n F z W ∧
      ∀ r, finrank ℝ (W r) = m r := by
  obtain ⟨m, W, _, hs⟩ := Frame.oseledets_splitting he hF hi
  refine ⟨m, ?_⟩
  filter_upwards [hs] with z hz
  exact ⟨W z, hz.1, hz.2.1⟩

/-- For an ergodic extension observed by the identity, every rate above the
largest vertical exponent has the same multiplicity on both manifolds. -/
example {d : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [T2Space M] [CompactSpace M] [BorelSpace M] [ChartedSpace E(d) M]
    [IsManifold I(d) 1 M] [RiemannianBundle T(d,M)]
    [IsContinuousRiemannianBundle E(d) T(d,M)]
    {f : M ≃ M} {p : N → M} (he : Ergodic F μ)
    (hF : ContMDiff I(n) I(n) 1 F) (hi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 f) (hfi : ContMDiff I(d) I(d) 1 f.symm)
    (hp : IsSubmersion I(n) I(d) 1 p) (hd : d < n) (hc : Function.Semiconj p F f) :
    ∃ (u v : ℝ → ℕ) (b : ℝ), (∀ᵐ z ∂μ, Frame.SpectrumAt n d F f p u v z) ∧
      ∀ r > b, u r = v r := by
  let S : N ≃ᵐ N := ⟨F, he.measurable, hi.continuous.measurable⟩
  obtain ⟨u, v, b, hb, hs⟩ := Frame.spectrum (show Ergodic S μ from he) hF hi hf hfi
    hp hd hc measurable_id (fun _ => rfl)
  refine ⟨u, v, b, hs.mono (fun _ h => h.1), ?_⟩
  intro r hr
  obtain ⟨_, ⟨_, _, _, _, _, _, h, _⟩, _⟩ := hs.exists
  apply le_antisymm (le_of_not_gt fun hlt => hr.not_ge (hb.2 (show v r < u r from hlt)))
  exact (h r).symm ▸ Nat.le_add_right _ _
