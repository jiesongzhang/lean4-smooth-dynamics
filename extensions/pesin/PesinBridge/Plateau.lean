import PesinBridge.Nonlinear

/-!
# Threshold independence in a spectral gap

For fixed local data, the lower endpoint controls recovery of fast points
in the charts and the upper endpoint controls decay of the assembled graph.
Consequently all the intermediate fast sets coincide.
-/

open Bundle Manifold
open scoped ContDiff Manifold
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [hR : IsRiemannianManifold I M]
  {β a b τ υ ε : ℝ} {F : RenormalisationCLT.Pesin.C1PlusHolderDiffeo I M β}
  {L : ℤ → (U × S) ≃L[ℝ] (U × S)} {Φ : ℤ → OpenPartialHomeomorph (U × S) M}

include hR in
/-- Moving a cutoff within the gap leaves the fast set unchanged.
The endpoint assumptions suffice for the whole interval. -/
theorem LocalSteps.fast_leaf_eq
    (C : LocalSteps (U := U) (S := S) F.toHomeomorph.toEquiv L Φ β ε)
    (hu : ∀ (i : ℤ) (u : U), (L i (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(L i (u, 0)).1‖)
    (hs : ∀ (i : ℤ) (s : S), (L i (0, s)).1 = 0 ∧ ‖(L i (0, s)).2‖ ≤ Real.exp b * ‖s‖)
    (he : 0 ≤ ε) (ht : 2 * (ε / (β / 2)) ≤ τ)
    (horder : τ ≤ υ) (hlo : b < τ - ε / (β / 2)) (hhi : υ + ε / (β / 2) < a)
    (haff : ∀ i, ∃ (c x : M) (J : (U × S) ≃L[ℝ] E), Φ i = Charts.affineChart I c x J) :
    FastLeaves.leaf F.toHomeomorph.toEquiv τ (Φ 0 0) =
      FastLeaves.leaf F.toHomeomorph.toEquiv υ (Φ 0 0) := by
  obtain ⟨_, _, hI, _⟩ :=
    C.fast_manifold_interval (F := F) hu hs he ht horder hlo hhi haff
  exact (hI τ ⟨le_rfl, horder⟩).1.symm.trans (hI υ ⟨horder, le_rfl⟩).1

end SmoothDynamics.Pesin
