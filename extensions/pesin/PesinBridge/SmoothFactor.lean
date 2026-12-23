import RenormalisationCLT.Manifold.RiemannianDistance
import RenormalisationCLT.Pesin.Unstable.ManifoldHolderCalculus

/-!
# Regularity of smooth factors

A smooth factor supplies both the global metric bound used for the backward
orbits and the local derivative estimate used for the projected parameters.
Only the source needs to be compact.
-/

open Bundle Manifold
open scoped ContDiff NNReal
open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts

namespace SmoothDynamics.Pesin

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ F H'}
  {N M : Type*} {β : ℝ}

/-- The Hölder estimate is local, so no compactness or Riemannian structure
is needed for this part. -/
theorem holder_of_smooth [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace M] [ChartedSpace H' M] {proj : N → M}
    (hβ : β ≤ 1) (hp : ContMDiff I J ∞ proj) : IsC1PlusHolder I J β proj := by
  refine isC1PlusHolder_iff_locHolderAt.mpr ⟨hp.of_le (by simp), fun x => ?_⟩
  have hc : ContDiffAt ℝ ∞ (writtenInExtChartAt I J x proj) (extChartAt I x x) := by
    simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp (hp x)).2
  exact LocHolderAt.of_contDiffAt (hc.fderiv_right (by simp)) hβ

variable [FiniteDimensional ℝ E] [MetricSpace N] [ChartedSpace H N]
  [IsManifold I 1 N] [CompactSpace N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N]
  [IsContinuousRiemannianBundle E (fun x : N ↦ TangentSpace I x)]
  [MetricSpace M] [ChartedSpace H' M] [IsManifold J 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [IsRiemannianManifold J M]
  [IsContinuousRiemannianBundle F (fun x : M ↦ TangentSpace J x)]

/-- A smooth factor from a compact Riemannian manifold has the bounds
required for the projection of a fast leaf. -/
theorem smooth_factor {proj : N → M} (hβ : β ≤ 1) (hp : ContMDiff I J ∞ proj) :
    (∃ K : ℝ≥0, LipschitzWith K proj) ∧ IsC1PlusHolder I J β proj :=
  ⟨RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff proj (hp.of_le (by simp)),
    holder_of_smooth hβ hp⟩

end SmoothDynamics.Pesin
