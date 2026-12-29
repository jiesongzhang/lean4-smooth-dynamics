import TheoremDWindow
import TheoremBBridge.SlopeWindowOrder
import TheoremBBridge.SlopeWindowHeight

/-!
# A derivative neighbourhood without any imposed line tolerances

The cone argument uses full support to label any three given distinct
continuous invariant lines. If the exponents have already been ordered,
the labels agree with that order.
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

variable {M N : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M]
    [MetricSpace N] [ChartedSpace E(5) N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsManifold I(5) ∞ N]
    [RiemannianBundle TX(5,N)] [IsContMDiffRiemannianBundle I(5) ∞ E(5) TX(5,N)]
    [IsRiemannianManifold I(5) N]
    {J : ∀ x : M, TangentSpace I(3) x → N} {proj : N → M}
    {μ : Measure M} [IsProbabilityMeasure μ] {β t : ℝ}

open InvariantGraphs.CenterProjective InvariantGraphs.ExampleProjective
open LedrappierYoung.StrongArc

namespace ProjectiveModel

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : SmoothFrame 3 M W)
    {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}

variable [FiniteDimensional ℝ W] {arc : M → ℝ → M}
    {z : W →L[ℝ] ℝ}

open LedrappierYoung.StrongArc.Cone

/-- Both signs of the centre exponent, with ordered invariant lines. -/
theorem theoremD_cone
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|)
    (z : W →L[ℝ] ℝ) (hz : z (column b 1) ≠ 0) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure], Ergodic f μ →
        μ ≪ (μH[(3 : ℝ)] : Measure M) →
        StrictMono (fun i => lineExponent 3 μ f (L i)) → P.WindowConclusion Q μ f hL z := by
  obtain ⟨hs',hc',hf'⟩ := model_lengths b A hA hu hs hc hf
  obtain ⟨η,hη,h⟩ := P.theoremD_window Q A (column b) hs' hc' hf' z hz
  obtain ⟨ε,hε,h'⟩ := Q.ordered_lines (α := 1) b A hA hu hs hc hf hη
  refine ⟨min η ε,lt_min hη hε,?_⟩
  intro f L hL hD μ hμ hpos he hv ho
  have hE := h' (C1PlusHolderDiffeo.ofContMDiffTwo f) hL
    (fun x => (lt_min_iff.mp (hD x)).2) μ he ho
  exact h f hL (fun x => (lt_min_iff.mp (hD x)).1) hE μ he hv

/-- For arbitrary distinct invariant lines, the derivative determines
a consistent labelling and the same result holds after that relabelling. -/
theorem theoremD_relabel
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W →L[ℝ] W) (r : Fin 3 → ℝ)
    (hA : ∀ i, A (column b i) = r i • column b i) (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|)
    (z : W →L[ℝ] ℝ) (hz : z (column b 1) ≠ 0) :
    ∃ ε > 0, ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M)
      {L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
      (hL : ∀ i, InvariantTangentLine 3 f (L i)),
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap - A‖ < ε) →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure], Ergodic f μ →
        μ ≪ (μH[(3 : ℝ)] : Measure M) →
        Function.Injective L → ∃ σ : Equiv.Perm (Fin 3),
          P.WindowConclusion Q μ f (L := fun i => L (σ i)) (fun i => hL (σ i)) z := by
  obtain ⟨hs',hc',hf'⟩ := model_lengths b A hA hu hs hc hf
  obtain ⟨η,hη,h⟩ := P.theoremD_window Q A (column b) hs' hc' hf' z hz
  obtain ⟨ε,hε,h'⟩ := tolerance (X := M) b A hA hs hc hf hη
  refine ⟨min η ε,lt_min hη hε,?_⟩
  intro f L hL hD μ hμ hpos he hv hi
  let g := C1PlusHolderDiffeo.ofContMDiffTwo f
  obtain ⟨δ,γ,H,hsmall⟩ := h' (fun x => (Q.action g x).toContinuousLinearMap)
    (fun x => (lt_min_iff.mp (hD x)).2)
  obtain ⟨σ,hσ⟩ := Q.assign (f := g) b H he hL hi hu
  refine ⟨σ.symm,h f (L := fun i => L (σ.symm i)) (fun i => hL (σ.symm i))
    (fun x => (lt_min_iff.mp (hD x)).1) ?_ μ he hv⟩
  intro i x
  have hd := (hσ (σ.symm i) x).trans_lt hsmall
  rwa [σ.apply_symm_apply] at hd

end ProjectiveModel
end
end LedrappierYoung.Vertical
