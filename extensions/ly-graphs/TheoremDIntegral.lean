import TheoremBBridge.VerticalQuotient
import TheoremBBridge.ArcStrong

/-!
# Theorem D for integral arcs on a flat quotient

The geometric data are local to the line distributions. Inverse
containment along the strong line and contraction along the
two-dimensional sheet are consequences.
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

variable [AddCommGroup M] (B : FlatQuotient Q)

/-- The two geometric implications on a fixed quotient. -/
def IntegralSheets
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i)) : Prop :=
    (0 < lineExponent 3 μ f (L 1) →
      ∀ (arc : M → ℝ → M), IntegralArcs arc (L 2) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
        HasSheets μ Q (L 1) (L 2) B.proj arc →
      P.PositiveConclusion Q μ f hL) ∧
    (lineExponent 3 μ f (L 1) < 0 →
      ∀ (arc : M → ℝ → M), IntegralArcs arc (L 0) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
        HasSheets μ Q (L 1) (L 0) B.proj arc →
      P.NegativeConclusion Q μ f hL)

set_option maxHeartbeats 1800000 in
theorem theoremD_integral
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W ≃L[ℝ] W) (hΓ : ∀ p, B.proj p = 0 ↔ B.proj (A p) = 0)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    ∃ ε > (0:ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ p, dist (f (B.proj p)) (B.proj (A p)) < ε) →
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            P.IntegralSheets Q B μ f hL) := by
  obtain ⟨ε,hε,h⟩ := P.theoremD_lattice_sheets Q B b A hΓ r hA hu hs hc hf
  refine ⟨ε,hε,?_⟩
  intro f h₀ h₁
  obtain ⟨L,hL,hm⟩ := h f h₀ h₁
  refine ⟨L,hL,fun μ _ => ⟨(hm μ).1,?_⟩⟩
  intro he hv
  obtain ⟨hp,hn⟩ := (hm μ).2 he hv
  have G := (hm μ).1
  constructor
  · intro hpos arc D ha H
    exact hp hpos arc (IntegralArcs.strong Q D (f := C1PlusHolderDiffeo.ofContMDiffTwo f) (hL 2) G.hu) ha H
  intro hneg arc D ha H
  obtain ⟨_,hi,_,_,_,hu',_⟩ := reverse_lines f he hL G.hs hneg G.ha_neg G.hu_neg G.hsep
  exact hn hneg arc (IntegralArcs.strong Q D (f := C1PlusHolderDiffeo.ofContMDiffTwo f.symm) (hi 2) hu') ha H

end ProjectiveModel
end
end LedrappierYoung.Vertical
