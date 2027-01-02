/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Local product coordinates for a map of full rank

Complete the differential to a linear isomorphism by adding coordinates
along its kernel. Keeping those coordinates linear, the inverse function
theorem gives a chart whose first component is the original map. The
second factor can be prescribed by its dimension.
-/

@[expose] public section

open Filter Function Module Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {E B F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem product_linear_equiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = finrank ℝ E - finrank ℝ B)
    (L : E →L[ℝ] B) (hs : Surjective L) :
    ∃ A : E ≃L[ℝ] (B × F), ∀ v, (A v).1 = L v := by
  let T := L.toLinearMap
  have hr : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hs
  obtain ⟨V, hV⟩ := T.ker.exists_isCompl
  let p := T.ker.projectionOnto V hV
  have hp : IsCompl T.ker p.ker := by
    rw [Submodule.ker_projectionOnto hV]
    exact hV
  let A := T.equivProdOfSurjectiveOfIsCompl p hr (Submodule.range_projectionOnto hV) hp
  have hdim : finrank ℝ T.ker = finrank ℝ F := by
    have h := T.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at h
    omega
  let C := LinearEquiv.ofFinrankEq T.ker F hdim
  exact ⟨(A.trans ((LinearEquiv.refl ℝ B).prodCongr C)).toContinuousLinearEquiv, fun _ ↦ rfl⟩

private theorem smooth_ift [CompleteSpace E] {f : E → B} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    {A : E ≃L[ℝ] B} (hA : HasFDerivAt f A.toContinuousLinearMap x) :
    ∃ c : OpenPartialHomeomorph E B, ⇑c = f ∧ x ∈ c.source ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target := by
  have hx := hf.self_of_nhds
  have hi : (fderiv ℝ f x).IsInvertible := ⟨A, hA.fderiv.symm⟩
  have hw := (hx.continuousAt_fderiv (by simp)).tendsto.eventually hi.eventually_nhds
  obtain ⟨U, hU, hu, h₀⟩ := mem_nhds_iff.mp (hf.and hw)
  let c := (hx.toOpenPartialHomeomorph f hA (by simp)).restrOpen U hu
  have hs {y} (hy : y ∈ c.source) : ContDiffAt ℝ ∞ c y ∧ (fderiv ℝ c y).IsInvertible :=
    hU hy.2
  refine ⟨c, rfl, ⟨hx.mem_toOpenPartialHomeomorph_source hA (by simp), h₀⟩,
    fun _ hy ↦ (hs hy).1.contDiffWithinAt, ?_⟩
  intro z hz
  obtain ⟨hc, L, hL⟩ := hs (c.map_target hz)
  have hd : HasFDerivAt c L.toContinuousLinearMap (c.symm z) := by
    rw [hL]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  exact (c.contDiffAt_symm hz hd hc).contDiffWithinAt

/-- A chart straightening a Euclidean map with surjective derivative. -/
theorem submersion_coordinates [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    [FiniteDimensional ℝ F] (hF : finrank ℝ F = finrank ℝ E - finrank ℝ B)
    {g : E → B} {x : E} (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)
    (hs : Surjective (fderiv ℝ g x)) :
    ∃ A : E ≃L[ℝ] (B × F), ∃ c : OpenPartialHomeomorph E E, x ∈ c.source ∧
      ContDiffOn ℝ ∞ c c.source ∧ ContDiffOn ℝ ∞ c.symm c.target ∧
      ∀ y, (A (c y)).1 = g y := by
  let := FiniteDimensional.completeSpace ℝ E
  obtain ⟨A, hA⟩ := product_linear_equiv hF _ hs
  let p := (ContinuousLinearMap.snd ℝ B F).comp A.toContinuousLinearMap
  let f (y : E) := (g y, p y)
  have hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
    hg.mono fun _ hy ↦ hy.prodMk p.contDiff.contDiffAt
  have hd : HasFDerivAt f A.toContinuousLinearMap x := by
    have h : (fderiv ℝ g x).prod p = A.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v ↦ Prod.ext (hA v).symm rfl
    rw [← h]
    exact (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.prodMk p.hasFDerivAt
  obtain ⟨b, hb, hx, hu, hv⟩ := smooth_ift hf hd
  let c := b.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨A, c, ⟨hx, trivial⟩, A.symm.contDiff.comp_contDiffOn (hu.mono fun _ hy ↦ hy.1),
    hv.comp A.contDiff.contDiffOn fun _ hz ↦ hz.2, ?_⟩
  intro y
  change (A (A.symm (b y))).1 = g y
  rw [A.apply_symm_apply, hb]

end SmoothDynamics.RankOne
