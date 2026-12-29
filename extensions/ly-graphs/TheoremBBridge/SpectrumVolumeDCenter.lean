import TheoremBBridge.SpectrumVolumeOrbit
import PesinBridge.DCenter

/-!
# Connecting the center-orbit geometry to the two spectra

The orbit cocycle is required to express the actual derivative in
tempered coordinates. This compatibility fixes the slow rate and hence
both vertical exponents. Starting with invariant tangent lines instead
also supplies all three growth fields of the geometric center orbit.
-/

open MeasureTheory Filter Manifold Bundle Set ErgodicTheory ErgodicTheory.Entropy
open RenormalisationCLT.Pesin SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open InvariantGraphs InvariantGraphs.CenterProjective InvariantGraphs.DOscillation
open InvariantGraphs.ExampleVertical InvariantGraphs.ExampleProjective
open scoped Topology ContDiff MeasureTheory

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M N Z : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [MetricSpace N] [ChartedSpace E(d) N] [RiemannianBundle TX(d,N)] [MetricSpace Z]
    {F : N ≃ N} {proj : N → M} {φ : M → N} {arc : M → ℝ → M} {line : M → Z}
    {G : Set M} {params : SlopeConstants} {α a c t R : ℝ}
    {μ : Measure M} [IsProbabilityMeasure μ]
    {U C S : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

/-- The one-step data on the three lines and alignment of the initial
frame supply the growth limits required by the slope comparisons. -/
theorem center_orbits_of_lines (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hU : InvariantTangentLine 3 f U) (hC : InvariantTangentLine 3 f C)
    (hS : InvariantTangentLine 3 f S)
    (hs : lineExponent 3 μ f S < lineExponent 3 μ f C)
    (horb : ∀ᵐ x ∂μ, ∃ (A : ℕ → W ≃L[ℝ] W) (e : ℕ → H ≃L[ℝ] W)
      (fac : ℕ → Fin 3 → ℝ) (ψ : ℕ → V → N) (D : DerivativeOrbit 3 f x A),
      InvariantFrame A e fac ∧ FiberCharts d 3 F proj A e ψ ∧ ψ 0 0 = φ x ∧
      D.coord 0 (e 0 (axis 0)) ∈ S x ∧ D.coord 0 (e 0 (axis 1)) ∈ C x ∧
      D.coord 0 (e 0 (axis 2)) ∈ U x ∧
      SlopeComparisons f.toHomeomorph.toEquiv t line arc G params R x
        (fun n => ‖forward A n (e 0 (axis 2))‖) (fun n => ‖forward A n (e 0 (axis 1))‖)) :
    ∀ᵐ x ∂μ, ∃ o : CenterOrbit d 3 W f.toHomeomorph.toEquiv F proj φ arc line G t
      (lineExponent 3 μ f U) (lineExponent 3 μ f C) params R x, Nonempty (DerivativeOrbit 3 f x o.A) := by
  filter_upwards [horb, hS.ae_frame_rate W f he, hC.ae_frame_rate W f he,
    hU.ae_frame_rate W f he] with x hx hs' hc' hu'
  obtain ⟨A, e, fac, ψ, D, hframe, hchart, h0, h₀, h₁, h₂, hcomp⟩ := hx
  exact ⟨⟨A, e, fac, hframe, ψ, hchart, h0, ⟨_, hs, hs' hframe D 0 h₀⟩,
    hc' hframe D 1 h₁, hu' hframe D 2 h₂, hcomp⟩, ⟨D⟩⟩

variable [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Realization and entropy on the base, directly from compatible center
orbits. No third exponent is supplied as a global constant. -/
theorem center_base_of_orbits (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M)) (hc : 0 < c) (ha : c < a)
    (horb : ∀ᵐ x ∂μ, ∃ o : CenterOrbit d 3 W f.toHomeomorph.toEquiv F proj φ arc line G t a c
      params R x, Nonempty (DerivativeOrbit 3 f x o.A)) :
    RatesRealized 3 μ f (centerBaseRates a c) ∧ ksEntropy μ f = ((a+c : ℝ) : EReal) := by
  have h : ∀ᵐ x ∂μ, a ∈ exponentsAt I(3) f x ∧ c ∈ exponentsAt I(3) f x := by
    filter_upwards [horb] with x hx
    obtain ⟨o, ⟨D⟩⟩ := hx
    exact ⟨D.exponent f.holder.1 o.frame o.fast, D.exponent f.holder.1 o.frame o.center⟩
  exact center_base_of_volume f he hv hc ha (h.mono fun _ hx => hx.1) (h.mono fun _ hx => hx.2)

/-- The slow vertical exponent equals the negative of a + 2c. -/
theorem center_data_of_orbits (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hv : μ ≪ (μH[(3 : ℝ)] : Measure M)) (hc : 0 < c) (ha : c < a)
    (hF : ContMDiff I(d) I(d) 1 F)
    (horb : ∀ᵐ x ∂μ, ∃ o : CenterOrbit d 3 W f.toHomeomorph.toEquiv F proj φ arc line G t a c
      params R x, Nonempty (DerivativeOrbit 3 f x o.A)) :
    RatesRealized 3 μ f (centerBaseRates a c) ∧ ksEntropy μ f = ((a+c : ℝ) : EReal) ∧
      ∀ᵐ x ∂μ, verticalRates d 3 F proj (φ x) = {-(a+c)-c, a-c} := by
  obtain ⟨h, hh⟩ := center_base_of_orbits f he hv hc ha horb
  refine ⟨h, hh, ?_⟩
  filter_upwards [horb, h.ae_center_slow f he hc ha] with x hx hx'
  obtain ⟨o, ⟨D⟩⟩ := hx
  obtain ⟨s, hs, hr⟩ := o.slow
  have heq := hx' s hs (D.exponent f.holder.1 o.frame hr)
  rw [← heq]
  exact o.frame.vertical_rates o.charts hF hr o.center o.fast (hs.trans ha) o.start

end LedrappierYoung
