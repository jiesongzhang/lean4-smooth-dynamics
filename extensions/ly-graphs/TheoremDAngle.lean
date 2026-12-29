import TheoremBBridge.ArcOscCompare

/-!
# Angular oscillation over intrinsic fast-leaf balls

In a real inner product frame, the observed angle is arccos of the
absolute inner product by observed_eq_arccos. Both signs use exactly
the same intrinsic balls and the same cutoff as in the chord version.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory ENNReal NNReal
open RenormalisationCLT.Pesin InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking
open ProjectiveBundle


noncomputable def arcAngleOsc {X Z : Type} [MetricSpace X] [MetricSpace Z]
    (f : X ≃ X) (t : ℝ) (φ : X → Z) :=
  angleOsc (fun x r => leafBall f t r x) (fun x y => chordAngle (dist (φ x) (φ y)))

theorem arcAngleOsc_limit {X Z : Type} [MetricSpace X] [MetricSpace Z]
    {f : X ≃ X} {φ : X → Z} {a t : ℝ} {x : X}
    (hb : ∀ z y, dist (φ z) (φ y) ≤ 2)
    (h : Tendsto (fun r => Real.log (arcOsc f t φ x r) / Real.log r)
      (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Tendsto (fun r => Real.log (arcAngleOsc f t φ x r) / Real.log r)
      (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have hK : 1 ≤ Real.pi / 2 := by
    obtain ⟨h₁,h₂⟩ := chordAngle_bounds 1 zero_le_one (by norm_num)
    linarith
  refine log_comparable hK (Eventually.of_forall fun r => ?_) h
  exact compare_osc (B := fun z r => leafBall f t r z)
    (u := fun z y => dist (φ z) (φ y))
    (v := fun z y => chordAngle (dist (φ z) (φ y))) (zero_le_one.trans hK)
    (fun z y => ⟨dist_nonneg,hb z y,chordAngle_bounds _ dist_nonneg (hb z y)⟩) x r

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ]

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

theorem PositiveConclusion.angle
    {P : ProjectiveModel 5 3 2 proj J} {f : M ≃ₘ^2⟮I(3), I(3)⟯ M}
    {hL : ∀ i, InvariantTangentLine 3 f (L i)}
    (H : P.PositiveConclusion Q μ f hL) :
    let a := lineExponent 3 μ f (L 2)
    let c := lineExponent 3 μ f (L 1)
    ∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcAngleOsc f.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a)) := by
  intro a c t ht ht'
  filter_upwards [H.2.2.1 t ht ht'] with x hx
  exact arcAngleOsc_limit (observed_le_two (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    Q (hL 1)) hx

theorem NegativeConclusion.angle
    {P : ProjectiveModel 5 3 2 proj J} {f : M ≃ₘ^2⟮I(3), I(3)⟯ M}
    {hL : ∀ i, InvariantTangentLine 3 f (L i)}
    (H : P.NegativeConclusion Q μ f hL) :
    let a := |lineExponent 3 μ f (L 0)|
    let c := |lineExponent 3 μ f (L 1)|
    ∀ t : ℝ, c < t → t < a → ∀ᵐ x ∂μ, Tendsto
        (fun r => Real.log (arcAngleOsc f.symm.toEquiv t (Q.observation (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 1)) x r) / Real.log r)
        (𝓝[>] 0) (𝓝 (1 - c/a)) := by
  intro a c t ht ht'
  filter_upwards [H.2.2.1 t ht ht'] with x hx
  exact arcAngleOsc_limit (observed_le_two (f := C1PlusHolderDiffeo.ofContMDiffTwo f)
    Q (hL 1)) hx

end ProjectiveModel
end
end LedrappierYoung.Vertical
