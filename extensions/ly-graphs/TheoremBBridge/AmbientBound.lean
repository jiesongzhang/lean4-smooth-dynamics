import SmoothDynamics.GraphDimension
import LedrappierYoung.MetricPatches

/-!
# Ambient dimension bound on compact Riemannian manifolds

A finite collection of charts with Lipschitz inverses suffices. There
is no dynamical assumption and the measure need not be invariant.
-/

open MeasureTheory Set Bundle Manifold SmoothDynamics.GraphDimension
open scoped NNReal ENNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {d : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]

theorem riemannian_dimH_le : dimH (univ : Set X) ≤ d := by
  obtain ⟨a, O, B, P⟩ := choose_metric_patches (d := d) (X := X)
  have hcov : (univ : Set X) ⊆ ⋃ i ∈ (a.s : Set X), O i :=
    fun x _ => mem_iUnion₂.mpr ⟨a.pick x, a.sel x, P.core _ (a.hit x)⟩
  refine (dimH_mono hcov).trans ?_
  rw [dimH_bUnion a.s.countable_toSet]
  refine iSup₂_le fun i hi => ?_
  let g (x : O i) := chartAt V(d) i x
  have hg : AntilipschitzWith ⟨B, P.size.le⟩ g :=
    AntilipschitzWith.of_le_mul_dist fun x y => (P.bounds i hi _ x.property _ y.property).2
  have he := (isometry_subtype_coe (s := O i)).dimH_image Set.univ
  rw [image_univ, Subtype.range_coe] at he
  refine he.le.trans ((hg.le_dimH_image univ).trans ((dimH_mono (subset_univ _)).trans ?_))
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

theorem riemannian_lowerHD_le (μ : Measure X) [IsProbabilityMeasure μ] : lowerHD μ ≤ d :=
  (lowerHD_le_dimH (show 0 < μ univ by simp)).trans riemannian_dimH_le

theorem riemannian_lowerHD_ne_top (d : ℕ) {X : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    (μ : Measure X) [IsProbabilityMeasure μ] : lowerHD μ ≠ ∞ :=
  ne_of_lt ((riemannian_lowerHD_le (d := d) μ).trans_lt (ENNReal.natCast_lt_top _))

end LedrappierYoung
