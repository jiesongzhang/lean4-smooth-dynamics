import TheoremBBridge.SlopeWindowBounds
import TheoremBBridge.SlopeWindowRates

/-!
# From a perturbed tangent action to a two-sided rate window

All comparisons take place in the given isometric trivialization.
The same estimates apply to a skew or nonorthogonal model basis.
-/

open MeasureTheory Manifold Bundle Filter Set
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace SmoothFrame

variable (Q : SmoothFrame 3 M W) {α : ℝ}
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

/-- Compare intrinsic length expansion with any fixed reference vector. -/
theorem line_error (f : C1PlusHolderDiffeo I(3) M α) (A : W →L[ℝ] W)
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (h : InvariantTangentLine 3 f C) (u : W) (x : M) :
    |lineExpansion 3 f C x - ‖A u‖| ≤
      ‖(Q.action f x).toContinuousLinearMap - A‖ +
        ‖A‖ * dist (Q.observation h x) (antipodes u) := by
  obtain ⟨w,hw,hm⟩ := Q.exists_unit h x
  have he : ‖Q.action f x w‖ = lineExpansion 3 f C x := by
    rw [← (Q.q (f x)).norm_map, Q.action_apply, h.norm_eq x hm,
      LinearIsometryEquiv.norm_map, hw, mul_one]
  rw [← he,(Q.observation_eq_iff h x w).mpr ⟨hw,hm⟩]
  exact action_norm_error (Q.action f x).toContinuousLinearMap A hw u

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]

/-- The derivative and line tolerances may differ. Only their weighted
sum is used, with weight the operator norm of the reference action. -/
theorem window_of_errors (A : W →L[ℝ] W) (e : Fin 3 → W)
    (hs : ‖A (e 0)‖ < 1) (hc : ‖A (e 1)‖ = 1) (hu : 1 < ‖A (e 2)‖)
    (f : C1PlusHolderDiffeo I(3) M α) (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (he : ∀ i x, ‖(Q.action f x).toContinuousLinearMap - A‖ +
        ‖A‖ * dist (Q.observation (hL i) x) (antipodes (e i)) ≤
      (1 + ‖A‖) * windowRadius A e)
    (μ : Measure M) [IsProbabilityMeasure μ] : RateWindow μ f L := by
  have h (x : M) := expansion_window hs hc hu (d := fun i => lineExpansion 3 f (L i) x)
    (fun i => (Q.line_error f A (hL i) (e i) x).trans (he i x))
  exact RateWindow.of_squared f hL (fun x => (h x).1) (fun x => (h x).2.1)
    (fun x => (h x).2.2.1) (fun x => (h x).2.2.2.1)
    (fun x => (h x).2.2.2.2.1) (fun x => (h x).2.2.2.2.2)

theorem window (A : W →L[ℝ] W) (e : Fin 3 → W)
    (hs : ‖A (e 0)‖ < 1) (hc : ‖A (e 1)‖ = 1) (hu : 1 < ‖A (e 2)‖)
    (f : C1PlusHolderDiffeo I(3) M α) (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (hD : ∀ x, ‖(Q.action f x).toContinuousLinearMap - A‖ ≤ windowRadius A e)
    (hE : ∀ i x, dist (Q.observation (hL i) x) (antipodes (e i)) ≤ windowRadius A e)
    (μ : Measure M) [IsProbabilityMeasure μ] : RateWindow μ f L := by
  refine Q.window_of_errors A e hs hc hu f hL ?_ μ
  intro i x
  rw [add_mul,one_mul]
  exact add_le_add (hD x) (mul_le_mul_of_nonneg_left (hE i x) (norm_nonneg _))

end SmoothFrame
end LedrappierYoung.StrongArc
