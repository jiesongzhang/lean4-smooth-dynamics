/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SubmersionCoordinates
public import SmoothDynamics.Submersion

/-!
# Submersions from full rank in transverse coordinates

The source can be any finite-dimensional smooth manifold without boundary.
The target is a vector space, before the quotient atlas has been installed.
The complement is fixed across all points, as required for a quotient atlas.
-/

@[expose] public section

open Filter Function Manifold Module Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E B F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {f : M → B} {x : M}

/-- Surjectivity of the differential on a plaque implies full rank upstairs. -/
theorem full_rank_of_restriction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {i : P → M} {a : P} (hi : ContMDiffAt 𝓘(ℝ, P) I ∞ i a) (hx : i a = x)
    (hf : ContMDiffAt I 𝓘(ℝ, B) ∞ f x) (hs : Surjective (fderiv ℝ (f ∘ i) a)) :
    Surjective (mfderiv I 𝓘(ℝ, B) f x) := by
  subst x
  have ht : Surjective (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, B) (f ∘ i) a) := by
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact (ContinuousLinearEquiv.surjective _).comp
      (hs.comp (ContinuousLinearEquiv.surjective _))
  rw [mfderiv_comp a (hf.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))] at ht
  intro b
  obtain ⟨v, hv⟩ := ht b
  exact ⟨mfderiv 𝓘(ℝ, P) I i a v, hv⟩

variable [I.Boundaryless]

private theorem full_rank_in_chart (hf : ContMDiffAt I 𝓘(ℝ, B) ∞ f x)
    (hs : Surjective (mfderiv I 𝓘(ℝ, B) f x)) :
    Surjective (fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)) := by
  rw [mfderiv, ite_eq_left (hf.mdifferentiableAt (by simp)), I.range_eq_univ,
    fderivWithin_univ] at hs
  intro b
  obtain ⟨v, hv⟩ := hs ((tangentSpaceCastModel 𝓘(ℝ, B) (f x)).symm b)
  exact ⟨tangentSpaceCastModel I x v,
    (tangentSpaceCastModel 𝓘(ℝ, B) (f x)).symm.injective hv⟩

variable [IsManifold I ∞ M]

private theorem smooth_in_chart (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, B) ∞ f y) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), ContDiffAt ℝ ∞ (f ∘ (extChartAt I x).symm) z := by
  let e := extChartAt I x
  have ho : IsOpen e.target := (chartAt H x).isOpen_extend_target
  have hg : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target := contMDiffOn_extChartAt_symm x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa [e] using (hg.contMDiffAt (extChartAt_target_mem_nhds x)).continuousAt.tendsto
  filter_upwards [ht.eventually hf, extChartAt_target_mem_nhds x] with z hz hz'
  exact contMDiffAt_iff_contDiffAt.mp (hz.comp z (hg.contMDiffAt (ho.mem_nhds hz')))

/-- The submersion theorem with a prescribed complement of the correct dimension. -/
theorem submersion_of_full_rank [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = finrank ℝ E - finrank ℝ B)
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, B) ∞ f y)
    (hs : Surjective (mfderiv I 𝓘(ℝ, B) f x)) :
    IsSubmersionAtOfComplement F I 𝓘(ℝ, B) ∞ f x := by
  obtain ⟨A, e, hx, he, hi, hA⟩ := submersion_coordinates hF (smooth_in_chart hf)
    (full_rank_in_chart hf.self_of_nhds hs)
  let k := (chartAt H x).trans I.toHomeomorph.toOpenPartialHomeomorph
  let d := (k.trans e).trans I.toHomeomorph.symm.toOpenPartialHomeomorph
  have him : ContMDiff 𝓘(ℝ, E) I ∞ I.symm := by
    rw [← contMDiffOn_univ, ← I.range_eq_univ]
    exact I.contMDiffOn_symm
  have hki : ContMDiffOn 𝓘(ℝ, E) I ∞ k.symm k.target :=
    contMDiffOn_chart_symm.comp him.contMDiffOn fun _ hz ↦ hz.2
  have hke : ContMDiffOn I 𝓘(ℝ, E) ∞ (k.trans e) (k.trans e).source :=
    (contMDiffOn_iff_contDiffOn.mpr he).comp
      (contMDiffOn_extChartAt.mono fun _ hz ↦ hz.1.1) fun _ hz ↦ hz.2
  have hki' : ContMDiffOn 𝓘(ℝ, E) I ∞ (k.trans e).symm (k.trans e).target :=
    hki.comp ((contMDiffOn_iff_contDiffOn.mpr hi).mono fun _ hz ↦ hz.1) fun _ hz ↦ hz.2
  have hd : d ∈ IsManifold.maximalAtlas I ∞ M := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    exact ⟨him.comp_contMDiffOn (hke.mono fun _ hz ↦ hz.1),
      hki'.comp I.contMDiff.contMDiffOn fun _ hz ↦ hz.2⟩
  refine IsSubmersionAtOfComplement.mk_of_charts A d (OpenPartialHomeomorph.refl B)
    ⟨⟨⟨mem_chart_source H x, trivial⟩, hx⟩, trivial⟩ (mem_univ _) hd ?_
    (fun _ _ ↦ mem_univ _) ?_
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    exact ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩
  intro z hz
  let y := (d.extend I).symm z
  have hy : y ∈ d.source := by simpa [y] using (d.extend I).map_target hz
  have hy' : y ∈ (extChartAt I x).source := by
    rw [extChartAt_source]
    exact hy.1.1.1
  have heq : e (extChartAt I x y) = z := by
    have h := (d.extend I).right_inv hz
    change I.toHomeomorph (I.toHomeomorph.symm (e (extChartAt I x y))) = z at h
    rwa [Homeomorph.apply_symm_apply] at h
  have ha := hA (extChartAt I x y)
  rw [heq, comp_apply, (extChartAt I x).left_inv hy'] at ha
  exact ha.symm

end SmoothDynamics.RankOne
