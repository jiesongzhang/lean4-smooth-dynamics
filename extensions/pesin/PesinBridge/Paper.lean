import InvariantGraphs.Projection
import PesinBridge.Whole
import PesinBridge.Nonlinear
import PesinBridge.Spectrum
import PesinBridge.Manifold

/-!
# Entry points for Nonuniform Non-fractal Invariance Principle

The three imported InvariantGraphs modules are unmodified. No entropy or
dimension formula enters the construction of the geometric fast sets.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

theorem fastLeaf_eq {X : Type*} [MetricSpace X] (T : X ≃ X) (τ : ℝ) (x : X) :
    FastLeaf T τ x = SmoothDynamics.FastLeaves.leaf T τ x :=
  Set.ext fun _ => SmoothDynamics.FastLeaves.mem_iff_exp_bound.symm

section Gap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

local notation "V(" u "," s ")" => EuclideanSpace ℝ (Fin u) × EuclideanSpace ℝ (Fin s)

/-- Intermediate gap. The linear input can come from the base or the
total space of paired_gap_linearData. LocalSteps contains no hypothesis
about long orbits, the fast set, or its parametrization. -/
theorem fastLeaf_of_steps {β τ σ a ε : ℝ} (F : C1PlusHolderDiffeo I M β)
    {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X}
    {d du ds : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ}
    (D : GapLinearData T μ A σ a ε du ds) (x : ℤ → D.data.reg)
    (Φ : ℤ → OpenPartialHomeomorph V(du,ds) M)
    (C : LocalSteps F.toHomeomorph.toEquiv (fun i => D.step (x i)) Φ β ε)
    (he : 0 ≤ ε) (ht : 2 * (ε / (β / 2)) ≤ τ)
    (hlo : σ + ε < τ - ε / (β / 2)) (hhi : τ + ε / (β / 2) < a - ε)
    (haff : ∀ i, ∃ (c z : M) (J : V(du,ds) ≃L[ℝ] E),
      Φ i = RenormalisationCLT.PesinUnstable.Charts.affineChart I c z J) :
    ∃ L : ImmersedLeaf I M β, L.center = Φ 0 0 ∧ L.dim = du ∧
      FastLeaf F.toHomeomorph.toEquiv τ (Φ 0 0) = range L.param := by
  obtain ⟨P, hp, hr, hinj, hC, hi⟩ := C.fast_manifold (F := F)
    (fun i => D.step_expand (x i)) (fun i => D.step_slow (x i)) he ht hlo hhi haff
  exact ⟨⟨du, P, hC, hinj, hi⟩, hp, rfl, (fastLeaf_eq _ _ _).trans hr.symm⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Whole unstable leaf. The same parametrization works simultaneously
for every threshold in the first gap, from zero up to the first positive exponent. -/
theorem fastLeaf_first_gap {β a : ℝ} (F : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic F μ) (ha : IsSmallestPositiveExponent I F μ a) :
    ∃ L : M → ImmersedLeaf I M β, ∀ᵐ x ∂μ, (L x).center = x ∧
      ∀ τ : ℝ, 0 ≤ τ → τ < a → FastLeaf F.toHomeomorph.toEquiv τ x = range (L x).param := by
  simp only [fastLeaf_eq]
  exact first_gap F μ he ha

end Gap
end InvariantGraphs
