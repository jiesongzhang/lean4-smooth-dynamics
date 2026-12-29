import CenterVolume

/-!
# Theorem D for compatible center orbits

The geometric inputs are the local center patch, the angle comparison
and the orbit data used by the C¹ theorem, linked to the base tangent
cocycle. The proof derives the fast cut, all five tangent exponents and
the entropy identities. The full graph occurs only in the box bound.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Frame RenormalisationCLT.Pesin ErgodicTheory.Entropy InvariantGraphs
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking

open InvariantGraphs.DOscillation InvariantGraphs.CenterProjective
open InvariantGraphs.ExampleProjective InvariantGraphs.ExampleVertical

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {N M : Type} [MetricSpace M] [ChartedSpace E(3) M]
    [IsManifold I(3) ∞ M] [RiemannianBundle R(3,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(3) M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) R(3,M)]
    [CompactSpace M] [ConnectedSpace M] {α β t a c : ℝ}
    [MetricSpace N] [ChartedSpace E(5) N] [IsManifold I(5) ∞ N] [RiemannianBundle R(5,N)]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [IsContMDiffRiemannianBundle I(5) ∞ E(5) R(5,N)] [IsRiemannianManifold I(5) N]
    {proj : N → M} {φ : M → N} {μ : Measure M} [IsProbabilityMeasure μ]

variable {Z W : Type} [MetricSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {arc : M → ℝ → M} {line : M → Z} {G : Set M} {R : ℝ} {params : SlopeConstants}

section Measure

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y ≃ᵐ Y}

/-- The first partial entropy is uniquely determined and has a
strict deficit. The upper endpoint is characterized as well. -/
def StrictCenterResult (ν : Measure Y) [IsProbabilityMeasure ν] (F : Y ≃ᵐ Y) (a c : ℝ) : Prop :=
  CenterResult ν F a c ∧ ∃ h, FastEntropy ν F a h ∧
    let D := 3 + ((a - c)⁻¹ - a⁻¹) * (a - h)
    c ≤ h ∧ h < a ∧ Exact ν D ∧ 3 < D ∧ D ≤ 3 + c / a ∧ (D = 3 + c / a ↔ h = c)

theorem CenterResult.strict (H : CenterResult ν F a c)
    (hg : ENNReal.ofReal 3 < lowerHD ν) : StrictCenterResult ν F a c := by
  refine ⟨H, ?_⟩
  obtain ⟨h, hf, _, ⟨hl, _, hd, _, hu, he, _, hi⟩, _⟩ := H
  refine ⟨h, hf, hl, hi.mp hg, hd, ?_, hu, he⟩
  rw [lowerHD_eq_measureLowerDimH, hd.2.2] at hg
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mp hg

end Measure

set_option maxHeartbeats 1600000 in
/-- Simultaneous Hausdorff, box, pointwise oscillation and exact
lifted measure conclusions, with no flag or entropy hypotheses. -/
theorem theoremD_of_compatible_orbits
    (f : C1PlusHolderDiffeo I(3) M α) (F : C1PlusHolderDiffeo I(5) N β)
    (he : Ergodic f μ) (hp : IsSubmersion I(5) I(3) 1 proj)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hc : 0 < c) (ha : 2*c < a)
    (hvol : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hcut : a - c < t) (hta : t < a)
    (hang : ∀ x y, dist (line x) (line y) ≤ dist (φ x) (φ y))
    (hline : Continuous line) (harc : Continuous (fun q : M × ℝ => arc q.1 q.2))
    (hG : MeasurableSet G) (hR : 0 < R)
    (patch : CenterArc.Patch μ f.toHomeomorph.toEquiv arc line G W)
    (horb : ∀ᵐ x ∂μ, ∃ o : CenterOrbit 5 3 W f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
      proj φ arc line G t a c params R x, Nonempty (DerivativeOrbit 3 f x o.A)) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    ENNReal.ofReal 3 < lowerHD (μ.map φ) ∧
    ENNReal.ofReal (3 + c/a) ≤ lowerBoxDim (range φ) ∧
    (∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f.toHomeomorph.toEquiv t line x r) /
      Real.log r) (𝓝[>] 0) (𝓝 (1 - c/a))) ∧
    StrictCenterResult (μ.map φ) F.toHomeomorph.toMeasurableEquiv a c := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hac : c < a := by linarith
  obtain ⟨hbase, hk, hv⟩ := center_data_of_orbits f he hvol hc hac F.holder.1 horb
  have hg := hbase.center_cut f he hc ha (by linarith : c < t) hta
  obtain ⟨gain, box, lim⟩ := theoremD_of_slope_comparisons f F.toHomeomorph.toEquiv μ he
    (by linarith) hta hg hvol F.holder.1 F.holder_symm.1 hp.contMDiff hm hφ hid hc hac
    hcut hang hline harc hG hR patch (horb.mono fun _ hx => ⟨hx.choose⟩)
  norm_num only [Nat.cast_ofNat] at gain box
  have hd := center_of_vertical_rates f F he hp hfac hm.measurable hφ hid hc ha hbase hk
    (hv.mono fun x hx => ⟨-(a+c), by linarith, hx⟩)
  exact ⟨gain, box, lim, hd.strict gain⟩

end LedrappierYoung
