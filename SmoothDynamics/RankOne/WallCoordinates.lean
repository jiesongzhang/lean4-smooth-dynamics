/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.ComparisonCoordinates
public import SmoothDynamics.RankOne.RecenterComparison
public import SmoothDynamics.RankOne.SpanningPlaques

/-!
# From a quotient comparison to smoothness on a wall

A wall with trivial quotient can use identical coordinates in the
two realizations. For a wall carrying a quotient, the raw plaque data
are given before the submersion is straightened. They do not include
a section, its smoothness, or a bound on an inverse differential.
-/

@[expose] public section

open Metric Set Filter Function Topology
open scoped ContDiff Manifold

namespace SmoothDynamics.RankOne

variable {ι P Y V : Type*} [TopologicalSpace ι]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Local return, vertical translation and quotient in the coordinates
of a compact family of neutral plaques. Nondegeneracy of the model
is deliberately left out of the data. -/
structure WallCoordinates (ι P Y : Type*) [TopologicalSpace ι]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : V →L[ℝ] V) where
  Q : ι → P → Y
  T : ι → P → P
  S : ι → V × P → P
  dimensions : Module.finrank ℝ P = Module.finrank ℝ Y + Module.finrank ℝ V
  quotient : ContinuousPlaqueDerivatives Q
  centered : ∀ i, Q i 0 = 0
  submersion : ∀ i, Surjective (fderiv ℝ (Q i) 0)
  returns : ContinuousPlaqueDerivatives T
  translates : ContinuousPlaqueDerivatives S
  zero : ∀ i, S i 0 = 0
  return_base : UniformNear (fun i x ↦ Q i (T i x) = Q i x)
  move_base : UniformNear (fun i u ↦ Q i (S i u) = Q i u.2)
  free : ∀ i, Injective (fun v ↦ fderiv ℝ (S i) 0 (v, 0))
  covariance : ∀ i, ∀ᶠ v in 𝓝 (0 : V), T i (S i (v, 0)) = S i (B v, 0)

namespace WallCoordinates

variable [CompactSpace ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ V]
    {B : V →L[ℝ] V} (A A' : WallCoordinates ι P Y B)

theorem plaqueReturn (hn : ∀ v, B v = v → v = 0) : PlaqueReturn A.Q A.T A.S B :=
  PlaqueReturn.of_compact A.returns A.translates A.zero A.return_base A.move_base A.free
    A.covariance hn

/-- A comparison in equal-dimensional plaque coordinates. Smoothness
of the local base maps is the only regularity needed of the comparison. -/
theorem transfer [FiniteDimensional ℝ Y] {H : ι → P → P} {b : ι → Y → Y}
    (hn : ∀ v, B v = v → v = 0)
    (h : PlaqueIntertwining A.Q A.T A.S A'.Q A'.T A'.S H b) (hb : UniformlySmooth b) :
    UniformlySmooth H :=
  (h.smooth_iff (A.plaqueReturn hn) (A'.plaqueReturn hn) A.dimensions A'.dimensions
    A.quotient A.centered A.submersion A'.quotient A'.centered A'.submersion).mpr hb

end WallCoordinates

/-- The coordinates used for finite-dimensional quotient and vertical spaces. -/
abbrev WallSpace (n : ℕ) := Fin n → ℝ

variable {κ : Type*} {n m : κ → ℕ} {X X' : κ → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace (X' k)]
    [∀ k, ChartedSpace (WallSpace (n k)) (X k)]
    [∀ k, ChartedSpace (WallSpace (n k)) (X' k)]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A direct identification of the two plaque parameters or a comparison
over one of the quotient maps. All identities are local in the parameter
and hold on a common neighborhood of the origins. -/
def WallRelation (g : ∀ k, X k → X' k) (B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k))
    (f : E → F) (p : E → P → E) (U : Set E) : Prop :=
  ∃ (q : U → P → F) (H : U → P → P), UniformlySmooth q ∧
    UniformNear (fun x : U ↦ fun u ↦ q x (H x u) = f (p x u)) ∧
    ((∀ x, H x = id) ∨
      ∃ (k : κ) (A A' : WallCoordinates U P (WallSpace (n k)) (B k))
        (a : X k) (b : X' k) (c : U → WallSpace (n k)),
      Continuous c ∧ (∀ x, c x ∈ comparisonDomain 𝓘(ℝ, WallSpace (n k))
        𝓘(ℝ, WallSpace (n k)) (g k) a b) ∧
      PlaqueIntertwining A.Q A.T A.S A'.Q A'.T A'.S H
        (fun x v ↦
          let G := inComparisonCharts 𝓘(ℝ, WallSpace (n k))
            𝓘(ℝ, WallSpace (n k)) (g k) a b
          G (c x + v) - G (c x)))

variable [∀ k, IsManifold 𝓘(ℝ, WallSpace (n k)) ∞ (X k)]
    [∀ k, IsManifold 𝓘(ℝ, WallSpace (n k)) ∞ (X' k)]
    {g : ∀ k, X k → X' k} {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
    {U : Set E} {f : E → F} {p : E → P → E}

omit [NormedSpace ℝ E] in
/-- Transfer smoothness from the global quotient comparisons to the
restriction of the ambient comparison to this family of plaques. -/
theorem WallRelation.smooth [FiniteDimensional ℝ P] [CompactSpace U]
    (h : WallRelation (n := n) g B f p U)
    (hn : ∀ k v, B k v = v → v = 0)
    (hg : ∀ k, ContMDiff 𝓘(ℝ, WallSpace (n k)) 𝓘(ℝ, WallSpace (n k)) ∞ (g k)) :
    UniformlySmooth (fun x : U ↦ f ∘ p x) := by
  obtain ⟨q, H, hq, he, h⟩ := h
  rcases h with hi | ⟨k, A, A', a, b, c, hc, hmem, hH⟩
  · exact hq.congr (he.mono fun x u h ↦ by simpa only [hi x, id_eq, comp_apply] using h)
  · have hb := uniform_base_comparison (hg k) a b hc hmem
    have hu := A.transfer A' (hn k) hH hb
    exact (hq.comp hu hH.small.zero).congr he

/-- Directions supplied by all identified and relative neutral plaques.
We use the union of tangent images so no direct-sum condition is needed. -/
def wallDirections (g : ∀ k, X k → X' k) (B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k))
    (f : E → F) (U : Set E) (a : E) (η : ℝ) : Set E :=
  {v | ∃ (d : ℕ) (p : E → WallSpace d → E), PlaquePatch p U η ∧
    WallRelation (n := n) g B f p U ∧ v ∈ plaqueTangent p a}

/-- The local forward implication of the rigidity criterion. -/
theorem smooth_from_walls [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {a : E} {η : ℝ} (ha : U ∈ 𝓝 a) (hU : IsCompact U) (hc : ContinuousOn f U)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hs : Submodule.span ℝ (wallDirections (n := n) g B f U a η) = ⊤)
    (hn : ∀ k v, B k v = v → v = 0)
    (hg : ∀ k, ContMDiff 𝓘(ℝ, WallSpace (n k)) 𝓘(ℝ, WallSpace (n k)) ∞ (g k)) :
    ContDiffAt ℝ ∞ f a := by
  let := isCompact_iff_compactSpace.mp hU
  apply contDiffAt_of_spanning ha hc hη hη'
  apply top_unique
  rw [← hs]
  apply Submodule.span_mono
  rintro v ⟨d, p, hp, hr, hv⟩
  exact hp.velocities (mem_of_mem_nhds ha) (hr.smooth hn hg) hv

end SmoothDynamics.RankOne
