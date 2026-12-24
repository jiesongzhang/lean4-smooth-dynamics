import PesinBridge.Global

/-!
# The dimension of a fast disk in any adapted frame

The fast disk and the fast frame give injective maps into the same
tangent space. Their ranges agree by the intrinsic backward decay test.
-/

open Set MeasureTheory Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin RenormalisationCLT.Pesin.Maldonado

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {d du ds : ℕ} {σ a ε τ α : ℝ}
    {e : BorelTangentCoordinates I (M := M)} {J : E ≃L[ℝ] Eu d}
    {L : ImmersedLeaf I M α}

/-- No extra choice of a parametrized leaf is required for the
identification of dimensions. -/
theorem FastDisk.dim_eq_frame
    (D : GapLinearData T.toHomeomorph.toMeasurableEquiv μ
      (e.matrixDerivative J T) σ a ε du ds)
    (hlo : σ + 2 * ε ≤ τ) (hhi : τ < a - ε)
    (z : D.data.reg) (hL : FastDisk I T.toHomeomorph.toEquiv τ z L) :
    L.dim = du := by
  let P : Eu L.dim →ₗ[ℝ] TangentSpace I (z : M) :=
    (mfderiv 𝓘(ℝ, Eu L.dim) I L.param 0).toLinearMap
  let Q := e.euclideanCoordinates J (z : M)
  let G : Eu du →ₗ[ℝ] TangentSpace I (z : M) :=
    Q.symm.toLinearEquiv.toLinearMap.comp ((D.data.frame z).toLinearEquiv.toLinearMap.comp
      (LinearMap.inl ℝ (Eu du) (Eu ds)))
  have hP : Function.Injective P := L.immersion 0
  have hG : Function.Injective G := Q.symm.injective.comp
    ((D.data.frame z).injective.comp LinearMap.inl_injective)
  have heq : LinearMap.range P = LinearMap.range G := by
    ext v
    change v ∈ Set.range (mfderiv 𝓘(ℝ, Eu L.dim) I L.param 0) ↔
      ∃ u, Q.symm (D.data.frame z (u, 0)) = v
    refine (hL.tangent v).trans ((D.frame_fast_iff_tangent hlo hhi z v).symm.trans ?_)
    exact exists_congr fun u => Q.symm_apply_eq.symm
  have hdim := (LinearMap.finrank_range_of_inj hP).symm.trans
    ((congrArg (fun S : Submodule ℝ (TangentSpace I (z : M)) => Module.finrank ℝ S)
      heq).trans (LinearMap.finrank_range_of_inj hG))
  simpa only [finrank_euclideanSpace_fin] using hdim

end InvariantGraphs
