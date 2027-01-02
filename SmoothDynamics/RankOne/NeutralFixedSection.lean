/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.NeutralSubgroup
public import SmoothDynamics.RankOne.PlaqueFixedSection

/-!
# Common fixed directions in the section of fixed points

The section obtained by the uniform inverse theorem is precisely the
marked image of the exponential of the common fixed space in the
neutral subgroup.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

open RightTranslations

variable {κ Γ L G D : Type*} [CommGroup Γ] [LieRing L] [LieAlgebra ℝ L]
  [TopologicalSpace L] [Group G] [TopologicalSpace G] [Group D]
  {ρ : Γ →* Module.End ℝ L} {K : κ → Subgroup Γ} {m : κ → ℕ}
  {B : ∀ k, WallSpace (m k) →L[ℝ] WallSpace (m k)}
  {A : WallModel ρ K B} {k : κ} {C : Subgroup G} {q : G →* D}

variable {ι : Type*} {W : Type} [TopologicalSpace ι] [CompactSpace ι]
  [NormedAddCommGroup W]

/-- A fixed-point test in the model group. -/
theorem NeutralMarking.fixed_iff_map {H : Type*} [Group H] [TopologicalSpace H]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : NeutralMarking ι H W) (M : NeutralModel H D V) :
    UniformNear (fun i x ↦ P.returns M i x = x ↔ M.map (P.read i x) = P.read i x) := by
  have hr := UniformNear.of_compact (P := fun i x ↦ P.mark i (P.read i x) = x) P.mark_read
  refine ((P.read_return M).and hr).mono ?_
  rintro i x ⟨h, h'⟩
  constructor
  · intro hx
    rw [hx] at h
    exact h.symm
  · intro hx
    rw [NeutralMarking.returns, hx, h']

variable [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [FiniteDimensional ℝ L] (N : NeutralSubgroup A k C q) (P : NeutralMarking ι C W)

/-- The neutral fixed locus in the original topological marking. -/
theorem NeutralSubgroup.fixed_locus
    (h : Disjoint (displacementIdeal ρ (K k)).toSubmodule (subactionFixedSpace ρ (K k))) :
    UniformNear (fun i x ↦ P.returns N.model i x = x ↔
      N.exp.symm (P.read i x) ∈ subactionFixedSpace ρ (K k)) :=
  (P.fixed_iff_map N.model).mono fun _ _ hx ↦ hx.trans (N.fixed_iff h _)

variable [IsTopologicalGroup G] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : ι → D → Y} {σ : ι → ι}

/-- The algebraic hypothesis of Theorem B identifies the graph of a
uniformly smooth local section over the quotient with the marked common
fixed directions. -/
theorem NeutralSubgroup.fixed_section
    (R : MarkedPlaqueRegularity P N.model y σ)
    (h : ∀ j, Disjoint (displacementIdeal ρ (K j)).toSubmodule (subactionFixedSpace ρ (K j))) :
    ∃ s : ι → Y → W, UniformlySmooth s ∧ (∀ i, s i 0 = 0) ∧
      UniformNear (fun i z ↦ P.projection N.model y i (s i z) = z) ∧
      UniformNear (fun i x ↦ N.exp.symm (P.read i x) ∈ subactionFixedSpace ρ (K k) ↔
        x = s i (P.projection N.model y i x)) := by
  have ht := R.plaque_return (A.nondegenerate h k)
  obtain ⟨s, hs, hz, hq, hf⟩ := ht.fixed_section R.dimension R.quotient R.projection_zero R.onto
  exact ⟨s, hs, hz, hq, ((N.fixed_locus P (h k)).and hf).mono
    (fun _ _ hx ↦ hx.1.symm.trans hx.2)⟩

end SmoothDynamics.RankOne
