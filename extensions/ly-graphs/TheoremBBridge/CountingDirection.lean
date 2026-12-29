import TheoremBBridge.CountingDimension
import LedrappierYoung.TubeObservation

/-!
# One-sided geometric data for the counting argument

A tube with a midpoint estimate need only exist on a single positive
compact set. The test on labels identifies any sufficiently clear past
whose atoms contract with the terminal flag locally. Forward and backward
data can use different embeddings, tube parameters and compact sets.
-/

open MeasureTheory Set LedrappierYoung LedrappierYoung.Recurrent
open SmoothDynamics.Subordinate
open scoped NNReal

namespace InvariantGraphs.TwoSided.Counting

/-- The data to be supplied separately for the map and its inverse.
The geometric test concerns backward orbit segments for the given T. -/
def Direction {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ X) (A : Label X) : Prop :=
  ∃ (m : ℕ) (π : X → Fin m → ℝ) (P J : ℝ≥0) (K : Set X) (r t a : ℝ) (N : ℕ) (β : ℝ),
    LipschitzWith P π ∧ AntilipschitzWith J π ∧ IsCompact K ∧ 0 < μ K ∧
    0 < r ∧ 0 < t ∧ 0 < a ∧ t < β ∧ TubeWindows T K r t a N ∧
    ∀ (p : Block X) (s : ℝ), 0 < s → ClearPast μ T p.read univ β →
      PastDecay μ T p.read s → ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧ SameGerm μ G A (past T p.read)

end InvariantGraphs.TwoSided.Counting
