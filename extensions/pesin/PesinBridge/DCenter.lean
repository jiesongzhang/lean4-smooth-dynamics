import PesinBridge.DFromAngle
import PesinBridge.DSlopeComparisons

/-!
# The three conclusions at the endpoint, conditional on center geometry

This theorem takes a typical patch, projective coordinates on individual
orbits and the explicit two strong-arc comparisons. It does not construct
the invariant bundles or verify these inputs for a neighborhood of a
product on the three-torus.
-/


open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin SmoothDynamics.GraphDimension
open SmoothDynamics.GraphPacking

namespace InvariantGraphs

open DOscillation CenterProjective ExampleVertical ExampleProjective

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]
    [CompactSpace M] [ConnectedSpace M] {α t a c : ℝ}
    [MetricSpace N] [ChartedSpace E(d) N] [IsManifold I(d) ∞ N] [RiemannianBundle R(d,N)]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
    {proj : N → M} {φ : M → N} {angle : M → M → ℝ}


variable {Z W : Type} [MetricSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {arc : M → ℝ → M} {line : M → Z} {G : Set M} {R : ℝ} {params : SlopeConstants}

/-- All the moving frames and local charts can be selected separately
on each orbit. The products in the strong-arc comparison are the norms
of the same iterates used to compute the projective derivative. -/
structure CenterOrbit (d k : ℕ) {M N Z : Type}
    [MetricSpace M] [ChartedSpace E(k) M] [MetricSpace N] [ChartedSpace E(d) N]
    [RiemannianBundle R(d,N)] [MetricSpace Z]
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : M ≃ M) (F : N ≃ N) (proj : N → M) (φ : M → N)
    (arc : M → ℝ → M) (line : M → Z) (G : Set M) (t a c : ℝ) (params : SlopeConstants) (R : ℝ) (x : M) where
  A : ℕ → W ≃L[ℝ] W
  e : ℕ → H ≃L[ℝ] W
  fac : ℕ → Fin 3 → ℝ
  frame : InvariantFrame A e fac
  ψ : ℕ → V → N
  charts : FiberCharts d k F proj A e ψ
  start : ψ 0 0 = φ x
  slow : ∃ s < c, LineRate A e 0 s
  center : LineRate A e 1 c
  fast : LineRate A e 2 a
  slopes : SlopeComparisons f t line arc G params R x
    (fun n => ‖forward A n (e 0 (axis 2))‖) (fun n => ‖forward A n (e 0 (axis 1))‖)

open SmoothDynamicsErgodic.ReturnWindow

set_option maxHeartbeats 2200000 in
/-- A C¹ lifted map suffices. The lower Hausdorff bound follows by
conditional prediction on the base, without a weighted covering argument. -/
theorem theoremD_of_slope_comparisons (f : C1PlusHolderDiffeo I(k) M α) (F : N ≃ N)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hta : t < a)
    (hg : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M))
    (hF : ContMDiff I(d) I(d) 1 F) (hFi : ContMDiff I(d) I(d) 1 F.symm)
    (hp : ContMDiff I(d) I(k) 1 proj) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hc : 0 < c) (ha : c < a) (hcut : a - c < t)
    (hang : ∀ x y, dist (line x) (line y) ≤ dist (φ x) (φ y))
    (hline : Continuous line) (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hG : MeasurableSet G) (hR : 0 < R)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc line G W)
    (horb : ∀ᵐ x ∂μ, Nonempty (CenterOrbit d k W f.toHomeomorph.toEquiv F proj φ
      arc line G t a c params R x)) :
    ENNReal.ofReal (k : ℝ) < lowerHD (μ.map φ) ∧
    ENNReal.ofReal ((k : ℝ) + c/a) ≤ lowerBoxDim (range φ) ∧
    ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t line x r) /
      Real.log r) (𝓝[>] 0) (𝓝 (1 - c/a)) := by
  obtain ⟨Q,hQ,hQm,hQp,s,δ,hs,hδ,hw⟩ := patch.block he.measurable hG
    ((hline.comp continuous_fst).dist (hline.comp harc)) params.error_nonneg hR
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t line x r) /
      Real.log r) (𝓝[>] 0) (𝓝 (1 - c/a)) := by
    filter_upwards [horb,ae_hit he hQm hQp] with x ho hit
    obtain ⟨o⟩ := ho
    have hpos (i : Fin 3) (n : ℕ) : 0 < ‖forward o.A n (o.e 0 (axis i))‖ := by
      rw [o.frame.coeff_norm]
      exact abs_pos.mpr (o.frame.coeff_ne n i)
    obtain ⟨_,_,_,_,hC,hd,hK,hη,lo,hi⟩ :=
      (o.slopes.estimates (hpos 2) (hpos 1)).estimates hline
        (hpos 2) (hpos 1) hQ hs hδ hw
    exact log_limit_of_rates hc.le ha (Rate.of_hasRate (hpos 2) o.fast)
      (Rate.of_hasRate (hpos 1) o.center) hit hit hC hd hK hη lo hi
  have hvert : ∀ᵐ x ∂μ, VerticalGrowth d k F proj (φ x) (a-c) := by
    filter_upwards [horb] with x ho
    obtain ⟨o⟩ := ho
    obtain ⟨_,hsc,hs'⟩ := o.slow
    exact o.frame.vertical_growth o.charts hF hs' o.center o.fast (hsc.trans ha) o.start
  obtain ⟨h₁,h₂⟩ := dimension_of_leaf_angle_limit f F μ he ht hta hg hvol hF hFi hp hm
    hφ hid hc ha hcut hvert hang (fun _ => dist_nonneg) hlim
  exact ⟨h₁,h₂,hlim⟩

end InvariantGraphs
