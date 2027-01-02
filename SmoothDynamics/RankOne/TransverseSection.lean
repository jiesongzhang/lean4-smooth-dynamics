/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FullRank
public import SmoothDynamics.RankOne.QuotientAtlas

/-!
# From a neutral comparison to full rank

Lifting the affine slice through a point of the total space gives a local
right inverse to the transverse coordinate there. This uses smoothness of
the comparison on one neutral plaque at a time. No variation in the choice
of comparison is required. The ambient smoothness input is separate.
-/

@[expose] public section

open Filter Function Manifold Module Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E B F H M P Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Y]
    {I : ModelWithCorners ℝ E H} {q : M → Y} {c : OpenPartialHomeomorph Y B}
    {x : M} {Q : P → Y} {p : P}

/-- A germ on the reference plaque with values in the total space.
It preserves projection to the base and takes the slice point to the
specified point of the fiber. -/
def PlaqueLiftAt (I : ModelWithCorners ℝ E H) (q : M → Y) (Q : P → Y) (p : P) (x : M) :
    Prop :=
  ∃ i : P → M, i p = x ∧ ContMDiffAt 𝓘(ℝ, P) I ∞ i p ∧ Q =ᶠ[𝓝 p] q ∘ i

omit [TopologicalSpace Y] in
/-- A quotient-preserving comparison into another plaque followed by its
smooth parametrization in the ambient manifold gives such a lift. -/
theorem PlaqueLiftAt.of_comparison {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g : P → D} {j : D → M} (hg : ContDiffAt ℝ ∞ g p)
    (hj : ContMDiffAt 𝓘(ℝ, D) I ∞ j (g p)) (hx : j (g p) = x)
    (he : Q =ᶠ[𝓝 p] q ∘ j ∘ g) : PlaqueLiftAt I q Q p x :=
  ⟨j ∘ g, hx, hj.comp p (contMDiffAt_iff_contDiffAt.mpr hg), he⟩

/-- Transport an inverse to the reference coordinate to any point above it. -/
theorem PlaqueLiftAt.section {s : B → P} (hs : ContDiffAt ℝ ∞ s (c (q x)))
    (hx : q x ∈ c.source) (he : ∀ z ∈ c.target, c.symm z = Q (s z))
    (h : PlaqueLiftAt I q Q (s (c (q x))) x) :
    ∃ σ : B → M, σ (c (q x)) = x ∧ ContMDiffAt 𝓘(ℝ, B) I ∞ σ (c (q x)) ∧
      (c ∘ q) ∘ σ =ᶠ[𝓝 (c (q x))] id := by
  obtain ⟨i, hi, hd, hq⟩ := h
  refine ⟨i ∘ s, hi, hd.comp _ (contMDiffAt_iff_contDiffAt.mpr hs), ?_⟩
  filter_upwards [c.open_target.mem_nhds (c.map_source hx), hs.continuousAt.eventually hq]
    with z hz hz'
  exact (congrArg c ((he z hz).trans hz').symm).trans (c.right_inv hz)

/-- Full rank follows by differentiating the section identity. -/
theorem PlaqueLiftAt.full_rank {s : B → P} (hs : ContDiffAt ℝ ∞ s (c (q x)))
    (hx : q x ∈ c.source) (he : ∀ z ∈ c.target, c.symm z = Q (s z))
    (h : PlaqueLiftAt I q Q (s (c (q x))) x) (hf : ContMDiffAt I 𝓘(ℝ, B) ∞ (c ∘ q) x) :
    Surjective (mfderiv I 𝓘(ℝ, B) (c ∘ q) x) := by
  obtain ⟨σ, hσ, hd, hi⟩ := h.section hs hx he
  apply full_rank_of_restriction hd hσ hf
  rw [hi.fderiv_eq, fderiv_id]
  exact surjective_id

variable [I.Boundaryless] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]

/-- Turn full rank above a topological chart into product coordinates. -/
theorem ProductPatch.of_full_rank (hF : finrank ℝ F = finrank ℝ E - finrank ℝ B)
    (hq : Continuous q) (hf : ∀ x, q x ∈ c.source → ContMDiffAt I 𝓘(ℝ, B) ∞ (c ∘ q) x)
    (hd : ∀ x, q x ∈ c.source → Surjective (mfderiv I 𝓘(ℝ, B) (c ∘ q) x)) :
    ProductPatch I F q c := by
  intro x hx
  apply submersion_of_full_rank hF _ (hd x hx)
  filter_upwards [hq.continuousAt.eventually (c.open_source.mem_nhds hx)] with y hy
  exact hf y hy

/-- A smooth slice and comparisons, together with smoothness of the ambient
pullback, suffice for the submersion condition on a quotient chart. -/
theorem ProductPatch.of_plaque_lifts (hF : finrank ℝ F = finrank ℝ E - finrank ℝ B)
    (hq : Continuous q) (hf : ∀ x, q x ∈ c.source → ContMDiffAt I 𝓘(ℝ, B) ∞ (c ∘ q) x)
    {s : B → P} (hs : ContDiff ℝ ∞ s) (he : ∀ z ∈ c.target, c.symm z = Q (s z))
    (h : ∀ x, q x ∈ c.source → PlaqueLiftAt I q Q (s (c (q x))) x) :
    ProductPatch I F q c :=
  .of_full_rank hF hq hf fun x hx ↦ (h x hx).full_rank hs.contDiffAt hx he (hf x hx)

/-- Affine transverse slices can lie in different subspaces on different
patches. A fixed linear model for their common dimension suffices. -/
theorem product_patch_of_affine_slice {V : Submodule ℝ P} [FiniteDimensional ℝ V]
    {ψ : OpenPartialHomeomorph Y V} (hF : finrank ℝ F = finrank ℝ E - finrank ℝ B)
    (hV : finrank ℝ V = finrank ℝ B) (hq : Continuous q)
    (hf : ∀ x, q x ∈ ψ.source → ContMDiffAt I 𝓘(ℝ, V) ∞ (ψ ∘ q) x)
    (he : ∀ z ∈ ψ.target, ψ.symm z = Q (p + (z : P)))
    (h : ∀ x, q x ∈ ψ.source → PlaqueLiftAt I q Q (p + (ψ (q x) : P)) x) :
    ∃ c : OpenPartialHomeomorph Y B, c.source = ψ.source ∧ ProductPatch I F q c := by
  let A := (LinearEquiv.ofFinrankEq V B hV).toContinuousLinearEquiv
  let d := ψ.trans A.toHomeomorph.toOpenPartialHomeomorph
  let s : B → P := fun b ↦ p + (A.symm b : P)
  have hs : ContDiff ℝ ∞ s := contDiff_const.add (V.subtypeL.contDiff.comp A.symm.contDiff)
  have hd : d.source = ψ.source := Set.ext fun _ ↦ ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, trivial⟩⟩
  refine ⟨d, hd, ProductPatch.of_plaque_lifts (Q := Q) hF hq ?_ hs ?_ ?_⟩
  · intro x hx
    exact (contMDiffAt_iff_contDiffAt.mpr A.contDiff.contDiffAt).comp x (hf x hx.1)
  · exact fun _ hz ↦ he _ hz.2
  · intro x hx
    change PlaqueLiftAt I q Q (p + (A.symm (A (ψ (q x))) : P)) x
    rw [A.symm_apply_apply]
    exact h x hx.1

end SmoothDynamics.RankOne
