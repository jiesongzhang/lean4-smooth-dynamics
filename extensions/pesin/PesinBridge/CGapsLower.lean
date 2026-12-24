import PesinBridge.CLengthDisk
import PesinBridge.CGapsWitness

/-!
# Power bounds in the intrinsic base metric

Choose the base rate u strictly below its reference exponent a and
separation rates γ < s < c so that c/u still lies below the requested
power. The endpoints can be arbitrarily close, including γ = 0.
-/
open Filter Topology MeasureTheory Set Bundle Manifold Metric
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {P : Type*} [TopologicalSpace P] {J : ModelWithCorners ℝ D P} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace P N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ D (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]
  {α β γ t a σ θ : ℝ} {φ : M → N}

/-- All sufficiently small intrinsic radii admit witnesses at every fixed
power strictly larger than γ/a. -/
theorem ae_leafBall_separation (f : C1PlusHolderDiffeo I M α)
    (F : C1PlusHolderDiffeo J N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (ht : 0 < t) (hs : σ < t) (ha : t < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ioi σ) a)
    (htop : ∀ᵐ x ∂μ, a ∈ exponentsAt J F (φ x))
    (hγ : 0 ≤ γ) (hγa : γ < a)
    (hfail : ∀ s : ℝ, γ < s → s < a → ¬ ∀ᵐ x ∂μ, ∃ r > (0 : ℝ), ∃ R > (0 : ℝ),
      MapsTo φ (Tube f.toHomeomorph.toEquiv t r x) (Tube F.toHomeomorph.toEquiv s R (φ x)))
    (hθ : γ / a < θ) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y ∈ leafBall f.toHomeomorph.toEquiv t r x,
      r ^ θ < dist (φ x) (φ y) := by
  have ha' := ht.trans ha
  have hp : 0 < θ := (div_nonneg hγ ha'.le).trans_lt hθ
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min hγa ((div_lt_iff₀ ha').mp hθ))
  obtain ⟨hca, hb⟩ := lt_min_iff.mp hc'
  obtain ⟨s, hs', hsc⟩ := exists_between hc
  obtain ⟨u, hu, hua⟩ := exists_between ((div_lt_iff₀' hp).mpr hb)
  have hc₀ := hγ.trans_lt hc
  have hu₀ := (div_pos hc₀ hp).trans hu
  have hcu := (div_lt_iff₀ hu₀).mpr ((div_lt_iff₀' hp).mp hu)
  exact ae_leafBall_of_backward_paths (f := f.toHomeomorph.toEquiv) he
    f.toHomeomorph.symm.continuous hm hc₀ hu₀ hcu
    (backward_paths_of_no_tube f F μ he hm hφ ht hs ha hgap htop
      (hγ.trans_lt hs') (hsc.trans hca) hsc (hfail s hs' (hsc.trans hca)) (ae_tube_paths f μ he ht hs ha hgap hua))

end InvariantGraphs
