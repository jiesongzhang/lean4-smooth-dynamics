import TheoremBBridge.SlopeComparisons
import PesinBridge.DOscillationAE

/-!
# Oscillation of a center direction on the intrinsic fast leaf

This step takes place entirely on the base. The projective lift
and its vertical derivatives are not involved in the oscillation
limit. The chart of the typical patch may use its own vector space.
-/

open Set Filter MeasureTheory Manifold Bundle InvariantGraphs
open InvariantGraphs.CenterProjective InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective
open InvariantGraphs.DOscillation SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc.LineFrame

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {M W : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [ChartedSpace V(3) M] [IsManifold I(3) ∞ M] [RiemannianBundle TX(3,M)]
    [IsContMDiffRiemannianBundle I(3) ∞ V(3) TX(3,M)]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure M} [IsProbabilityMeasure μ] {α : ℝ}
    {Q : SmoothFrame 3 M W} {f : C1PlusHolderDiffeo I(3) M α}
    {E : M → H ≃L[ℝ] W} {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    (P : LineFrame Q f E L)

variable [FiniteDimensional ℝ W] [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {arc : M → ℝ → M} {Z : Type} [MetricSpace Z] {line : M → Z} {t : ℝ} {G : Set M}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open SmoothDynamicsErgodic.ReturnWindow

set_option maxHeartbeats 1200000 in
theorem ae_oscillation (he : Ergodic f μ) (hf : ContMDiff I(3) I(3) 2 f)
    (hu : ∀ x, 1 < lineExpansion 3 f (L 2) x)
    (hsep : ∀ x, lineExpansion 3 f (L 1) x < lineExpansion 3 f (L 2) x)
    (ht : 0 < t) (hct : lineExponent 3 μ f (L 1) < t) (hta : t < lineExponent 3 μ f (L 2))
    (C : ArcParameter f.toHomeomorph.toEquiv arc) (h : UnitSpeed 3 C (L 2))
    (D : AngleComparison E line) (hl : Continuous line)
    (B : BackwardBlock f.toHomeomorph.toEquiv (fun y => |P.factor y 1|) G)
    (hc : 0 < lineExponent 3 μ f (L 1))
    (harc : Continuous (fun q : M × ℝ => arc q.1 q.2)) (hG : MeasurableSet G)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc line G Y) :
    ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t line x r) /
      Real.log r) (𝓝[>] 0) (𝓝 (1 - lineExponent 3 μ f (L 1) / lineExponent 3 μ f (L 2))) := by
  obtain ⟨params,R,hR,hcomp⟩ := P.ae_comparisons he hf hu hsep ht hct hta C h D hl B
  obtain ⟨A,hA,hAm,hAp,s,δ,hs,hδ,hw⟩ := patch.block he.measurable hG
    ((hl.comp continuous_fst).dist (hl.comp harc)) params.error_nonneg hR
  filter_upwards [hcomp, ae_hit he hAm hAp, (P.lines 2).ae_frame_rate W f he,
    (P.lines 1).ae_frame_rate W f he] with x hx hit hfast hcenter
  have F := (P.motion hf).frame x
  have hpos (i : Fin 3) (n : ℕ) :
      0 < growth (fun j => Q.action f (f^[j] x)) (fun j => E (f^[j] x)) i n := by
    exact (abs_pos.mpr (F.coeff_ne n i)).trans_eq (F.coeff_norm n i).symm
  have hr₂ := hfast F (Q.derivativeOrbit f x) 2 (P.aligned x 2)
  have hr₁ := hcenter F (Q.derivativeOrbit f x) 1 (P.aligned x 1)
  obtain ⟨_,_,_,_,h₀,hd,hK,hη,lo,hi⟩ :=
    (hx.estimates (hpos 2) (hpos 1)).estimates hl (hpos 2) (hpos 1) hA hs hδ hw
  exact log_limit_of_rates hc.le (hct.trans hta) (Rate.of_hasRate (hpos 2) hr₂)
    (Rate.of_hasRate (hpos 1) hr₁) hit hit h₀ hd hK hη lo hi

end LedrappierYoung.StrongArc.LineFrame
