/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CompactPlaqueFamily
public import SmoothDynamics.RankOne.UniformComparison
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The comparison on a compact family of neutral plaques

Continuity of plaque derivatives makes the orbit differentials a
continuous family. Pointwise freeness now gives the uniform lower bound
used to construct both charts. No estimates on inverse charts are inputs.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι Y V : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [TopologicalSpace ι] [CompactSpace ι]
  {T : ι → Y × V → V} {S : ι → V × (Y × V) → V} {B : V →L[ℝ] V}

/-- Compactness supplies all quantitative hypotheses on the return and the action. -/
theorem UniformReturn.of_compact [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
    (h : ∀ i, VerticalReturn (T i) (S i) B)
    (hT : ContinuousPlaqueDerivatives T) (hS : ContinuousPlaqueDerivatives S) :
    UniformReturn T S B := by
  refine ⟨h, hT.smooth, hS.smooth, compact_uniform_lower ?_ (fun i ↦ (h i).free)⟩
  have he (i : ι) (v : V) :
      fderiv ℝ (fiberOrbit (S i)) 0 v = fderiv ℝ (S i) 0 (v, 0) := by
    have hd := ((h i).move.differentiableAt (by simp)).hasFDerivAt.comp (0 : V)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V) (0 : Y × V))
    have hh : HasFDerivAt (fiberOrbit (S i)) _ 0 := hd
    rw [hh.fderiv]
    rfl
  simp only [he]
  exact (hS.differential.comp continuous_fst).clm_apply
    (continuous_snd.prodMk continuous_const)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T' : ι → Z × V → V} {S' : ι → V × (Z × V) → V} {B' : V →L[ℝ] V}
  {H : ι → Y × V → Z × V} {b : ι → Y → Z}

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z] [NormedSpace ℝ V] in
/-- Joint neighborhoods suffice for the comparison identities. -/
theorem UniformPlaqueComparison.of_compact
    (hc : ∀ i, ContinuousAt (uncurry H) (i, 0)) (hz : ∀ i, H i 0 = 0)
    (hb : ∀ i, ∀ᶠ p : ι × (Y × V) in 𝓝 (i, 0), (H p.1 p.2).1 = b p.1 p.2.1)
    (ht : ∀ i, ∀ᶠ p : ι × (Y × V) in 𝓝 (i, 0),
      H p.1 (p.2.1, T p.1 p.2) = ((H p.1 p.2).1, T' p.1 (H p.1 p.2)))
    (hs : ∀ i, ∀ᶠ p : ι × (V × (Y × V)) in 𝓝 (i, 0),
      H p.1 (p.2.2.1, S p.1 p.2) = ((H p.1 p.2.2).1, S' p.1 (p.2.1, H p.1 p.2.2))) :
    UniformPlaqueComparison T S T' S' H b :=
  ⟨UniformSmall.of_compact hc hz, UniformNear.of_compact hb,
    UniformNear.of_compact ht, UniformNear.of_compact hs⟩

/-- Local comparison with pointwise freeness on a compact space of centers. -/
theorem UniformPlaqueComparison.smooth_of_compact [FiniteDimensional ℝ Y]
    [FiniteDimensional ℝ Z] [FiniteDimensional ℝ V]
    (P : UniformPlaqueComparison T S T' S' H b)
    (h : ∀ i, VerticalReturn (T i) (S i) B)
    (hT : ContinuousPlaqueDerivatives T) (hS : ContinuousPlaqueDerivatives S)
    (h' : ∀ i, VerticalReturn (T' i) (S' i) B')
    (hT' : ContinuousPlaqueDerivatives T') (hS' : ContinuousPlaqueDerivatives S')
    (hb : ContinuousPlaqueDerivatives b) : UniformlySmooth H :=
  P.smooth (UniformReturn.of_compact h hT hS)
    (UniformReturn.of_compact h' hT' hS') hb.smooth

end SmoothDynamics.RankOne
