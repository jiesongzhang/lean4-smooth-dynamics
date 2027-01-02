/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.VelocityBasis
public import SmoothDynamics.RankOne.UniformComposition
import Mathlib.Tactic.Choose

/-!
# The spanning plaques lemma

Test a direction by a family of curves through every point in
a neighborhood. The curves may come from different parametrizations
and from plaques of different dimensions. Only their velocities
at the chosen point have to span the tangent space.
-/

@[expose] public section

open Metric Set Filter Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set E} {a : E} {η : ℝ} {f : E → F}

/-- Velocities that admit a uniform family of testing curves.
The Hölder assumption concerns only the moving initial velocity. -/
def regularVelocities (f : E → F) (U : Set E) (a : E) (η : ℝ) : Set E :=
  {u | ∃ (γ : E → ℝ → E) (v : E → E) (K : ℝ),
    v a = u ∧ (∀ x ∈ U, γ x 0 = x) ∧ (∀ x ∈ U, fderiv ℝ (γ x) 0 1 = v x) ∧
    (∀ x ∈ U, ∀ y ∈ U, ‖v y - v x‖ ≤ K * dist y x ^ η) ∧
    UniformlySmooth (fun x : U ↦ γ x) ∧ UniformlySmooth (fun x : U ↦ f ∘ γ x)}

/-- The qualitative spanning plaques lemma, in local coordinates. -/
theorem contDiffAt_of_spanning [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (ha : U ∈ 𝓝 a) (hc : ContinuousOn f U) (hη : 0 < η) (hη' : η ≤ 1)
    (h : Submodule.span ℝ (regularVelocities f U a η) = ⊤) :
    ContDiffAt ℝ ∞ f a := by
  obtain ⟨d, b, hb⟩ := basis_in_spanning h
  simp only [regularVelocities, mem_ofPred_eq] at hb
  choose γ v K hv hc₀ hv₀ hh hγ hfg using hb
  obtain ⟨r, M, A, hr, hM, hs, hK, hA⟩ := frame_from_columns b v ha hv hη hh
  let j (z : ball a r × Fin d) : U × Fin d := (⟨z.1, hs z.1.property⟩, z.2)
  let G : SpanningCurves (ball a r) d :=
    { frame := A
      arc := fun x i ↦ γ i x
      η := η
      pos := hη
      le_one := hη'
      K := M
      one_le := hM
      bound := fun x hx ↦ (hA x hx).1
      inv_bound := fun x hx ↦ (hA x hx).2.1
      holder := by
        intro x hx y hy i
        rw [(hA y hy).2.2 i, (hA x hx).2.2 i]
        exact (hh i x (hs hx) y (hs hy)).trans (mul_le_mul_of_nonneg_right (hK i)
          (Real.rpow_nonneg dist_nonneg _))
      center := fun x hx i ↦ hc₀ i x (hs hx)
      velocity := fun x hx i ↦ (hv₀ i x (hs hx)).trans ((hA x hx).2.2 i).symm
      regular := (UniformlySmooth.assemble hγ).reindex j }
  have hgf : G.Along f := (UniformlySmooth.assemble hfg).reindex j
  exact (G.contDiffOn isOpen_ball (hc.mono hs) hgf).contDiffAt (ball_mem_nhds _ hr)

/-- Tangent image of a parametrized plaque at its center. -/
noncomputable def plaqueTangent (p : E → V → E) (x : E) : Submodule ℝ E :=
  (fderiv ℝ (p x) 0).toLinearMap.range

/-- Smooth parametrizations with uniformly bounded lifts and Hölder
tangent projections. The lifts themselves need not depend continuously
on the center. -/
structure PlaquePatch (p : E → V → E) (U : Set E) (η : ℝ) : Prop where
  center : ∀ x ∈ U, p x 0 = x
  regular : UniformlySmooth (fun x : U ↦ p x)
  projection : ∃ (L : E → E →L[ℝ] V) (K : ℝ), 0 < K ∧
    (∀ x ∈ U, ‖L x‖ ≤ K) ∧
    (∀ x ∈ U, ∀ u ∈ plaqueTangent p x, fderiv ℝ (p x) 0 (L x u) = u) ∧
    ∀ x ∈ U, ∀ y ∈ U, ‖(fderiv ℝ (p y) 0).comp (L y) -
      (fderiv ℝ (p x) 0).comp (L x)‖ ≤ K * dist y x ^ η

/-- A tangent vector at the chosen point determines a family of
lines in the plaque parameters. Their images are the testing curves. -/
theorem PlaquePatch.velocities {p : E → V → E} (h : PlaquePatch p U η)
    (ha : a ∈ U) (hf : UniformlySmooth (fun x : U ↦ f ∘ p x)) :
    (plaqueTangent p a : Set E) ⊆ regularVelocities f U a η := by
  intro u hu
  obtain ⟨L, K, hK, hL, hr, hproj⟩ := h.projection
  let b (x : E) := ContinuousLinearMap.toSpanSingleton ℝ (L x u)
  have hb : UniformlySmooth (fun x : U ↦ ⇑(b x)) := by
    apply UniformlySmooth.linear_family _ (show 0 < K * ‖u‖ + 1 by positivity)
    intro x
    rw [show b x = ContinuousLinearMap.toSpanSingleton ℝ (L x u) by rfl,
      ContinuousLinearMap.norm_toSpanSingleton]
    exact ((L x).le_opNorm u).trans ((mul_le_mul_of_nonneg_right
      (hL x x.property) (norm_nonneg _)).trans (by simp))
  refine ⟨fun x ↦ p x ∘ b x, fun x ↦ fderiv ℝ (p x) 0 (L x u), K * ‖u‖, hr a ha u hu,
    fun x hx ↦ by simp [h.center x hx], ?_, ?_,
    h.regular.comp hb (fun x ↦ map_zero _), hf.comp hb (fun x ↦ map_zero _)⟩
  · intro x hx
    have hp : DifferentiableAt ℝ (p x) (b x 0) := by
      rw [map_zero]
      exact (h.regular.at_zero ⟨x, hx⟩).differentiableAt (by simp)
    rw [fderiv_comp _ hp (b x).differentiableAt, (b x).fderiv, map_zero,
      ContinuousLinearMap.comp_apply]
    simp only [b, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  · intro x hx y hy
    let A := (fderiv ℝ (p y) 0).comp (L y) - (fderiv ℝ (p x) 0).comp (L x)
    rw [mul_right_comm]
    exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hproj x hx y hy) (norm_nonneg _))

/-- Spanning plaques in a chart, with arbitrary index set and
parameter spaces of possibly different dimensions. -/
theorem contDiffAt_of_plaques [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {ι : Type*} {J : ι → Type*} [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    (p : ∀ i, E → J i → E) (ha : U ∈ 𝓝 a) (hc : ContinuousOn f U)
    (hη : 0 < η) (hη' : η ≤ 1) (hp : ∀ i, PlaquePatch (p i) U η)
    (hspan : (⨆ i, plaqueTangent (p i) a) = ⊤)
    (hf : ∀ i, UniformlySmooth (fun x : U ↦ f ∘ p i x)) :
    ContDiffAt ℝ ∞ f a := by
  apply contDiffAt_of_spanning ha hc hη hη'
  refine top_unique (hspan ▸ ?_)
  exact iSup_le fun i _ hu ↦ Submodule.subset_span
    ((hp i).velocities (mem_of_mem_nhds ha) (hf i) hu)

end SmoothDynamics.RankOne
