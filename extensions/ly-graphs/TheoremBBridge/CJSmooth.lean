import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Recovering a second derivative of the covering projection

A C¹ map out of a finite-dimensional vector space is C² if its
differential on every constant vector gives a C¹ map to the tangent
bundle. In the flat quotient this is exactly the regularity of the
prescribed frame sections. No second derivative of the inverse chart
of the projection is assumed.
-/

open Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

variable {E M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "I" => 𝓘(ℝ,E)
local notation "A" => 𝓘(ℝ,V)

set_option maxHeartbeats 1000000 in
theorem twice_of_columns {p : V → M}
    (hp : ContMDiff A I 1 p)
    (hs : ∀ w : V, ContMDiff A (I).tangent 1 (fun x =>
      (⟨p x,mfderiv A I p x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)⟩ :
        TangentBundle I M))) :
    ContMDiff A I 2 p := by
  intro x
  refine contMDiffAt_iff_target.mpr
    ⟨hp.continuous.continuousAt,contMDiffAt_iff_contDiffAt.mpr ?_⟩
  let k : M → E := extChartAt I (p x)
  have hk : ∀ᶠ y in 𝓝 x, ContMDiffAt I I 2 k (p y) := by
    have hu := (chartAt E (p x)).open_source.mem_nhds (mem_chart_source E (p x))
    filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds hu] with y hy
    exact contMDiffAt_extChartAt' hy
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨fderiv ℝ (k ∘ p),⟨_,hk,?_⟩,?_⟩
  · intro y hy
    have ha : ContMDiffAt I I 2 k (p y) := hy
    exact (mdifferentiableAt_iff_differentiableAt.mp
      ((ha.mdifferentiableAt (by decide)).comp y (hp.mdifferentiable one_ne_zero y))).hasFDerivAt
  apply contDiffWithinAt_clm_apply.mpr
  intro w
  let s (y : V) : TangentBundle I M :=
    ⟨p y,mfderiv A I p y ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)⟩
  have ht := hk.self_of_nhds.contMDiffAt_tangentMap (X := s x) (m := 1) (by decide)
  have ha : ContDiffAt ℝ 1 (fun y => mvfderiv I k (p y) (s y).2) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiff_snd_tangentBundle_modelSpace E I (n := 1)) _).comp x
        (ht.comp x (hs w x)))
  apply ContDiffAt.contDiffWithinAt
  refine ha.congr_of_eventuallyEq ?_
  filter_upwards [hk] with y hy
  have hf := mvfderiv_comp y (hy.mdifferentiableAt (by decide)) (hp.mdifferentiable one_ne_zero y)
  rw [mvfderiv_eq_fderiv] at hf
  exact DFunLike.congr_fun hf ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w)

end
end LedrappierYoung.Vertical
