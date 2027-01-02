/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.WallCoordinates
public import SmoothDynamics.RankOne.Sections
public import SmoothDynamics.RankOne.Fitting

/-!
# Relative rigidity from geometric wall data

This proves the comparison implication and its converse on smooth
manifolds once neutral plaque parametrizations and their geometric
identities are available. The algebraic hypothesis is the intersection
condition on the full displacement ideal in Theorem B(i).
-/

@[expose] public section

open Metric Set Filter Function Topology Manifold
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {κ Γ L : Type*} [CommGroup Γ] [LieRing L] [LieAlgebra ℝ L]
    {ρ : Γ →* Module.End ℝ L} {K : κ → Subgroup Γ} {n m : κ → ℕ}
    {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}

/-- A generic element of each subgroup and the vertical directions used
by its neutral wall. The vertical parameter space embeds in the full
displacement ideal. The joint fixed-space condition is not assumed here. -/
structure WallModel (ρ : Γ →* Module.End ℝ L) (K : κ → Subgroup Γ)
    (B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)) where
  b : κ → Γ
  mem : ∀ k, b k ∈ K k
  generic : ∀ k, UnipotentOn ρ (K k) (fittingKernel (ρ (b k)))
  vertical : ∀ k, WallSpace (m k) →ₗ[ℝ] L
  injective : ∀ k, Injective (vertical k)
  image : ∀ k v, vertical k v ∈ (displacementIdeal ρ (K k)).toSubmodule
  intertwines : ∀ k v, vertical k (B k v) = ρ (b k) (vertical k v)

/-- Derive nondegeneracy of the vertical fixed point equation
from the common fixed-space condition via Fitting decomposition. -/
theorem WallModel.nondegenerate [FiniteDimensional ℝ L] (A : WallModel ρ K B)
    (h : ∀ k, Disjoint (displacementIdeal ρ (K k)).toSubmodule (subactionFixedSpace ρ (K k))) :
    ∀ k v, B k v = v → v = 0 := by
  intro k v hv
  have hfix : ρ (A.b k) (A.vertical k v) = A.vertical k v := by
    rw [← A.intertwines, hv]
  have he : A.vertical k v ∈ subactionFixedSpace ρ (K k) := by
    rw [← (fitting_eq_of_vertical_disjoint (A.mem k) (A.generic k) (h k)).2]
    exact mem_fittingKernel_of_fixed hfix
  apply A.injective k
  rw [map_zero]
  exact (Submodule.disjoint_def.mp (h k)) _ (A.image k v) he

variable {X X' : κ → Type*}
    [∀ k, TopologicalSpace (X k)] [∀ k, TopologicalSpace (X' k)]
    [∀ k, ChartedSpace (WallSpace (n k)) (X k)]
    [∀ k, ChartedSpace (WallSpace (n k)) (X' k)]
    {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {f : M → N} {g : ∀ k, X k → X' k}

/-- The geometric input for one direction of comparison. In source and
target charts, the neutral plaques of the two kinds span at the center.
Uniformity is required only on a compact neighborhood of that center. -/
def SpanningWalls (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (g : ∀ k, X k → X' k) (B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k))
    (f : M → N) : Prop :=
  ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), IsCompact U ∧ U ⊆ comparisonDomain I J f x (f x) ∧
    ∃ η ∈ Ioc (0 : ℝ) 1, Submodule.span ℝ (wallDirections (n := n) g B
      (inComparisonCharts I J f x (f x)) U (extChartAt I x x) η) = ⊤

variable [∀ k, IsManifold 𝓘(ℝ, WallSpace (n k)) ∞ (X k)]
    [∀ k, IsManifold 𝓘(ℝ, WallSpace (n k)) ∞ (X' k)]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem SpanningWalls.smooth (h : SpanningWalls (n := n) I J g B f) (hc : Continuous f)
    (hn : ∀ k v, B k v = v → v = 0)
    (hg : ∀ k, ContMDiff 𝓘(ℝ, WallSpace (n k)) 𝓘(ℝ, WallSpace (n k)) ∞ (g k)) :
    ContMDiff I J ∞ f := by
  intro x
  obtain ⟨U, ha, hU, hs, η, hη, hw⟩ := h x
  apply contMDiffAt_iff.mpr
  exact ⟨hc.continuousAt, (smooth_from_walls ha hU
    ((comparison_continuous hc x (f x)).mono hs) hη.1 hη.2 hw hn hg).contDiffWithinAt⟩

/-- The prescribed homeomorphism, with both smoothness proofs added. -/
def SmoothComparison (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (e : M ≃ₜ N) : Prop :=
  ∃ d : M ≃ₘ⟮I, J⟯ N, ∀ x, d x = e x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem smoothComparison_iff (e : M ≃ₜ N) :
    SmoothComparison I J e ↔ ContMDiff I J ∞ e ∧ ContMDiff J I ∞ e.symm := by
  constructor
  · rintro ⟨d, hd⟩
    have h₁ : (⇑d : M → N) = e := funext hd
    have h₂ : (⇑d.symm : N → M) = e.symm := by
      ext y
      apply e.injective
      rw [← hd, d.apply_symm_apply, e.apply_symm_apply]
    rw [← h₁, ← h₂]
    exact ⟨d.contMDiff, d.symm.contMDiff⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨{ toEquiv := e.toEquiv, contMDiff_toFun := h₁, contMDiff_invFun := h₂ },
      fun _ ↦ rfl⟩

variable [I.Boundaryless] [J.Boundaryless] [FiniteDimensional ℝ L]

/-- Theorem B(i) implies the comparison criterion under the geometric
hypotheses. Both directions of plaque transport use the same vertical
model. Smooth descent needs only surjective submersions. -/
theorem relative_rigidity (A : WallModel ρ K B)
    (hd : ∀ k, Disjoint (displacementIdeal ρ (K k)).toSubmodule (subactionFixedSpace ρ (K k)))
    (e : M ≃ₜ N) (b : ∀ k, X k ≃ₜ X' k) (q : ∀ k, M → X k) (q' : ∀ k, N → X' k)
    (hq : ∀ k, IsSubmersion I 𝓘(ℝ, WallSpace (n k)) ∞ (q k))
    (hq' : ∀ k, IsSubmersion J 𝓘(ℝ, WallSpace (n k)) ∞ (q' k))
    (hs : ∀ k, Surjective (q k)) (hs' : ∀ k, Surjective (q' k))
    (hcomm : ∀ k x, q' k (e x) = b k (q k x))
    (h : SpanningWalls (n := n) I J (fun k ↦ ⇑(b k)) B e)
    (h' : SpanningWalls (n := n) J I (fun k ↦ ⇑(b k).symm) B e.symm) :
    SmoothComparison I J e ↔
      ∀ k, SmoothComparison 𝓘(ℝ, WallSpace (n k)) 𝓘(ℝ, WallSpace (n k)) (b k) := by
  simp only [smoothComparison_iff]
  constructor
  · rintro ⟨he, he'⟩ k
    have h₁ : b k ∘ q k = q' k ∘ e := funext fun x ↦ (hcomm k x).symm
    have h₂ : (b k).symm ∘ q' k = q k ∘ e.symm := by
      ext y
      apply (b k).injective
      simp only [comp_apply, Homeomorph.apply_symm_apply, ← hcomm]
    constructor
    · rw [smooth_iff_precomp (hq k) (hs k), h₁]
      exact (hq' k).contMDiff.comp he
    · rw [smooth_iff_precomp (hq' k) (hs' k), h₂]
      exact (hq k).contMDiff.comp he'
  · intro hb
    exact ⟨h.smooth e.continuous (A.nondegenerate hd) (fun k ↦ (hb k).1),
      h'.smooth e.symm.continuous (A.nondegenerate hd) (fun k ↦ (hb k).2)⟩

end SmoothDynamics.RankOne
