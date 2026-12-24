import RenormalisationCLT.Pesin.Unstable.ManifoldHolderCalculus

/-!
# Projected leaf parameters in smooth coordinates

The last coordinate map need only be smooth at the image of the base point.
Its behaviour outside that chart does not affect the local Hölder exponent.
-/

open Filter Topology Manifold
open scoped ContDiff
open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace SmoothDynamics.Pesin

variable {U V E F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M] [ChartedSpace H' M]
  {β : ℝ}

/-- In smooth output coordinates a C¹⁺β map has a locally β-Hölder ordinary
derivative. The output coordinates need not be globally defined as smooth maps. -/
theorem holder_in_smooth_coordinates {f : U → M} {e : M → V} {x : U}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hf : IsC1PlusHolder 𝓘(ℝ, U) J β f)
    (he : ContMDiffAt J 𝓘(ℝ, V) ∞ e (f x)) :
    ContDiffAt ℝ 1 (e ∘ f) x ∧ LocHolderAt (fderiv ℝ (e ∘ f)) β x := by
  let c := extChartAt J (f x)
  let p := c ∘ f
  let q := e ∘ c.symm
  have hp : ContDiffAt ℝ 1 p x :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_iff_target.mp (hf.1 x)).2
  have hq : ContDiffAt ℝ ∞ q (p x) := by
    simpa only [p, q, c, Function.comp_apply, J.range_eq_univ, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] using
      contMDiffAt_iff_source.mp he
  have hp' : LocHolderAt (fderiv ℝ p) β x := by
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq, Function.comp_id] using
      (isC1PlusHolder_iff_locHolderAt.mp hf).2 x
  have hq' := LocHolderAt.of_contDiffAt (hq.fderiv_right (m := 1) (by simp)) hβ₁
  have hlocal : q ∘ p =ᶠ[𝓝 x] e ∘ f := by
    filter_upwards [(hf.1 x).continuousAt (extChartAt_source_mem_nhds (I := J) (f x))] with u hu
    exact congrArg e (c.left_inv hu)
  exact ⟨contMDiffAt_iff_contDiffAt.mp ((he.of_le (by simp)).comp x (hf.1 x)),
    (LocHolderAt.fderiv_comp hβ (hq.of_le (by simp)) hp hq' hp').congr hlocal.fderiv⟩

/-- Apply to a leaf with `P.holder` and a C¹⁺β factor map. -/
theorem projected_param_holder [I.Boundaryless] {P : U → N} {proj : N → M} {e : M → V}
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hP : IsC1PlusHolder 𝓘(ℝ, U) I β P)
    (hproj : IsC1PlusHolder I J β proj)
    (he : ContMDiffAt J 𝓘(ℝ, V) ∞ e (proj (P 0))) :
    let g := fun u => e (proj (P u))
    ContDiffAt ℝ 1 g 0 ∧ LocHolderAt (fderiv ℝ g) β 0 :=
  holder_in_smooth_coordinates (x := 0) hβ hβ₁ (hproj.comp hβ hP) he

end SmoothDynamics.Pesin
