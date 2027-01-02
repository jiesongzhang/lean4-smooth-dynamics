/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# First derivatives with a topological parameter

The parameter need not lie on a smooth manifold. We use continuity of
the first derivative only at the reference parameter and the origins
of the coordinate neighborhoods.
-/

@[expose] public section

open Filter Function Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {ι κ D E F : Type*} [TopologicalSpace ι] [TopologicalSpace κ]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local joint continuity and one continuous derivative in the
second argument, tested at the central parameter. -/
structure FamilyC1 (f : ι → D → E) (a : ι) : Prop where
  values : ∀ᶠ z in 𝓝 (a, (0 : D)), ContinuousAt (uncurry f) z
  diff : ∀ᶠ z in 𝓝 (a, (0 : D)), DifferentiableAt ℝ (f z.1) z.2
  derivative : ContinuousAt (fun z : ι × D ↦ fderiv ℝ (f z.1) z.2) (a, 0)

namespace FamilyC1

variable {a : ι} {b : κ} {f : ι → D → E} {g : ι → D → F}

/-- A continuous reindexing preserves these properties. -/
theorem reindex (h : FamilyC1 f a) {k : κ → ι} (hk : Continuous k) (he : k b = a) :
    FamilyC1 (fun t ↦ f (k t)) b := by
  subst a
  let j := fun z : κ × D ↦ (k z.1, z.2)
  have hj : Continuous j := (hk.comp continuous_fst).prodMk continuous_snd
  have ht : Tendsto j (𝓝 (b, 0)) (𝓝 (k b, 0)) := hj.continuousAt
  exact ⟨(ht.eventually h.values).mono fun _ hz ↦ hz.comp (f := j) hj.continuousAt,
    ht.eventually h.diff, h.derivative.comp (f := j) (x := (b, 0)) hj.continuousAt⟩

/-- Set the displacement variable to zero, keeping the parameter. -/
theorem at_zero (h : FamilyC1 f a) : FamilyC1 (fun t (_ : D) ↦ f t 0) a := by
  let j := fun z : ι × D ↦ (z.1, (0 : D))
  have hj : Continuous j := continuous_fst.prodMk continuous_const
  have ht : Tendsto j (𝓝 (a, 0)) (𝓝 (a, 0)) := hj.continuousAt
  refine ⟨(ht.eventually h.values).mono fun _ hz ↦ hz.comp (f := j) hj.continuousAt,
    Eventually.of_forall fun _ ↦ differentiableAt_const _, ?_⟩
  simp only [fderiv_const_apply]
  exact continuousAt_const

theorem linear (L : D →L[ℝ] E) : FamilyC1 (fun _ : ι ↦ ⇑L) a := by
  refine ⟨Eventually.of_forall fun _ ↦ (L.continuous.comp continuous_snd).continuousAt,
    Eventually.of_forall fun _ ↦ L.differentiableAt, ?_⟩
  simp only [L.fderiv]
  exact continuousAt_const

theorem prod (hf : FamilyC1 f a) (hg : FamilyC1 g a) :
    FamilyC1 (fun t v ↦ (f t v, g t v)) a := by
  refine ⟨(hf.values.and hg.values).mono fun _ hz ↦ hz.1.prodMk hz.2,
    (hf.diff.and hg.diff).mono fun _ hz ↦ hz.1.prodMk hz.2, ?_⟩
  let L : ((D →L[ℝ] E) × (D →L[ℝ] F)) ≃L[ℝ] (D →L[ℝ] E × F) :=
    ContinuousLinearMap.prodL ℝ
  apply (L.continuous.continuousAt.comp (hf.derivative.prodMk hg.derivative)).congr_of_eventuallyEq
  exact (hf.diff.and hg.diff).mono fun _ hz ↦ hz.1.fderiv_prodMk hz.2

theorem map (hf : FamilyC1 f a) {u : E → F} (hu : ContDiff ℝ 1 u) :
    FamilyC1 (fun t ↦ u ∘ f t) a := by
  have hd (x) := hu.differentiable (by simp) x
  refine ⟨hf.values.mono fun _ hx ↦ hu.continuous.continuousAt.comp hx,
    hf.diff.mono fun z hz ↦ (hd _).comp z.2 hz, ?_⟩
  have h := (hu.continuous_fderiv (by simp)).continuousAt.comp hf.values.self_of_nhds
  apply (h.clm_comp hf.derivative).congr_of_eventuallyEq
  exact hf.diff.mono fun z hz ↦ fderiv_comp z.2 (hd _) hz

end FamilyC1

end SmoothDynamics.RankOne
