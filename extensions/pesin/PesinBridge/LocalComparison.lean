import PesinBridge.BoxComparison
import PesinBridge.AveragedTube
import PesinBridge.LowerBalls

/-!
# Local comparison tests on compact Riemannian manifolds
-/

open Filter MeasureTheory Metric Set Topology Bundle Manifold
open scoped NNReal ENNReal MeasureTheory ContDiff Manifold

namespace InvariantGraphs.FastBox

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

/-- A bound for the mean transverse incidence along one sequence of scales. -/
def AverageBound {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ} (b : FastBox μ f t k du) : Prop :=
  ∃ (r : ℕ → ℝ) (C : ℝ), (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ n, ∫⁻ z, μ {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r n}
      ∂b.sweep ≤ ENNReal.ofReal (C * r n ^ ((k : ℝ) - (du : ℝ)))

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
    {μ : Measure M} [IsFiniteMeasure μ] {f : M ≃ M} {t : ℝ}

/-- The auxiliary finite volume and the lower ball estimate are automatic. -/
theorem fastFubini_of_local (b : FastBox μ f t k du)
    (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f)
    (hvol : PositiveChartVolume μ k)
    (htest : b.Comparison ∨ b.AverageBound ∨ b.PositiveScales) :
    FastFubini μ f t du := by
  rcases htest with h | h
  · exact b.fastFubini_of_comparison he hi hl hvol h
  obtain ⟨hfin, c, r₀, hc, hr₀, hlow⟩ := hausdorff_finite_and_lower_balls k M
  rcases h with ⟨r, C, hr, hlim, hb⟩ | hp
  · exact b.fastFubini_of_averaged_tube he hi hl hvol.measureClass.2 hc hr₀ hlow hr hlim hb
  · exact b.fastFubini_of_positive_scales he hi hl hvol.measureClass.2 hc hr₀ hlow hp

end InvariantGraphs.FastBox
