/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.TransverseSection
public import SmoothDynamics.RankOne.NeutralQuotient
import all SmoothDynamics.RankOne.SliceQuotient

/-!
# Gluing quotient charts from affine slices

A slice lies in a subspace of the reference plaque. Its dimension is the
plaque dimension minus the orbit dimension, by the product chart of the
neutral action. A covering by these charts thus gives a common model for
the base, even if the individual subspaces vary.
-/

@[expose] public section

open Filter Function Manifold Module Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace Y]

/-- Topological quotient coordinates with an affine section on the reference
plaque. `projection` is the quotient map in the smooth coordinates of this
plaque. -/
structure TransverseChart (P Y : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace Y] (n : ℕ) where
  center : P
  slice : Submodule ℝ P
  dim : finrank ℝ slice = n
  chart : OpenPartialHomeomorph Y slice
  projection : P → Y
  inverse : ∀ z ∈ chart.target, chart.symm z = projection (center + (z : P))

section Neutral

variable {D W : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ D] [FiniteDimensional ℝ W]
    {G : Type*} [TopologicalSpace G] {e : G ≃ₜ W} {S : G → D → D}
    {p : D} {V : Submodule ℝ D}

/-- The dimension does not depend on the choice of transverse subspace. -/
theorem NeutralSlice.finrank_slice (s : NeutralSlice e S p V) :
    finrank ℝ V = finrank ℝ D - finrank ℝ W := by
  obtain ⟨A⟩ := chart_linear_equiv s.chart s.source s.forward s.backward
  have h := A.toLinearEquiv.finrank_eq
  rw [finrank_prod] at h
  omega

/-- Package the slice and inverse formula obtained in `neutral_quotient_chart`. -/
def NeutralSlice.transverseChart (s : NeutralSlice e S p V)
    (ψ : OpenPartialHomeomorph Y V) (Q : D → Y)
    (he : ∀ v : V, ψ.symm v = Q (p + (v : D))) :
    TransverseChart D Y (finrank ℝ D - finrank ℝ W) :=
  ⟨p, V, s.finrank_slice, ψ, Q, fun v _ ↦ he v⟩

end Neutral

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {q : M → Y}

namespace TransverseChart

variable (a : TransverseChart P Y n)

/-- Restrict the base chart while preserving the affine inverse. -/
def restrict (U : Set Y) (ho : IsOpen U) : TransverseChart P Y n where
  center := a.center
  slice := a.slice
  dim := a.dim
  chart := a.chart.restrOpen U ho
  projection := a.projection
  inverse := fun z hz ↦ a.inverse z hz.1

/-- A comparison from the reference plaque is available at every point
above the base patch. -/
def Lifts (I : ModelWithCorners ℝ E H) (q : M → Y) : Prop :=
  ∀ x, q x ∈ a.chart.source →
    PlaqueLiftAt I q a.projection (a.center + (a.chart (q x) : P)) x

/-- Smoothness in the total space is meaningful before putting a smooth
structure on the base. -/
def SmoothPullback (I : ModelWithCorners ℝ E H) (q : M → Y) : Prop :=
  ∀ x, q x ∈ a.chart.source → ContMDiffAt I 𝓘(ℝ, a.slice) ∞ (a.chart ∘ q) x

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

/-- Use fixed Euclidean models for the base and for the complement. -/
theorem product_patch (hq : Continuous q) (hl : a.Lifts I q) (hf : a.SmoothPullback I q) :
    ∃ c : OpenPartialHomeomorph Y (Fin n → ℝ), c.source = a.chart.source ∧
      ProductPatch I (Fin (finrank ℝ E - n) → ℝ) q c := by
  apply product_patch_of_affine_slice _ _ hq hf a.inverse hl
  · simp [finrank_fintype_fun_eq_card]
  · simp [finrank_fintype_fun_eq_card, a.dim]

end TransverseChart

variable [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    {Γ : Type*} [CommGroup Γ] {α : Γ →* Equiv.Perm M} {K : Subgroup Γ}

/-- A topological maximal quotient with transverse coordinates, smooth
comparisons and smooth ambient pullbacks has a smooth submersion atlas
and a unique smooth quotient action. -/
theorem IsMaximalFactor.smooth_base_of_slices (Hq : IsMaximalFactor α K q)
    (ha : ∀ t, ContMDiff I I ∞ (α t)) (a : Y → TransverseChart P Y n)
    (hc : ∀ y, y ∈ (a y).chart.source) (hl : ∀ y, (a y).Lifts I q)
    (hf : ∀ y, (a y).SmoothPullback I q) :
    ∃ _ : ChartedSpace (Fin n → ℝ) Y, IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ Y ∧
      IsSubmersion I 𝓘(ℝ, Fin n → ℝ) ∞ q ∧
      ∃! b : (Γ ⧸ K) →* (Y ≃ₜ Y), (∀ t : Γ, ∀ x, b t (q x) = q (α t x)) ∧
        ∀ t : Γ ⧸ K, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (b t) := by
  choose c hsrc hpatch using
    fun y ↦ (a y).product_patch Hq.quotient.continuous (hl y) (hf y)
  exact Hq.smooth_base ha c (fun y ↦ (hsrc y).symm ▸ hc y) hpatch

end SmoothDynamics.RankOne
