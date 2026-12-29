import TheoremBBridge.ArcPair
import TheoremBBridge.ArcReverse
import TheoremBBridge.SlopeUnstableTorus

/-!
# Theorem D with both strong arc families constructed

A single perturbation window controls the two graph transforms. Only
the immersed surface and its center curves are requested from the
dynamical geometry of the perturbation, for the sign that occurs.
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

set_option maxHeartbeats 1800000 in
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(3) ∞ E(3) TX(3,M)]
    [ConnectedSpace M] [IsRiemannianManifold I(3) M] in
theorem twin_arcs (b : Coeff ≃L[ℝ] W) (A : W ≃L[ℝ] W)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    ∃ δ > 0, TwinArcs Q B b A δ := by
  obtain ⟨ε,hε,h⟩ := B.strong_graphs b A.toContinuousLinearMap r hA hu hs
    (by rw [hc,abs_one]) hf
  obtain ⟨hA',hu',hs',hc',hf'⟩ := reverse_data b A r hA hu hs hc hf
  obtain ⟨η,hη,hi⟩ := B.strong_graphs (reverseBasis b) A.symm.toContinuousLinearMap
    (revRates r) hA' hu' hs' hc' hf'
  obtain ⟨ρ,hρ,hd⟩ := reverse_close Q A η hη
  refine ⟨min ε (min η ρ),lt_min hε (lt_min hη hρ),?_⟩
  intro f L hL hD hE U S hU hS hl hr
  constructor
  · exact h f (hL 2) (fun x => (lt_min_iff.mp (hD x)).1)
      (fun x => (lt_min_iff.mp (hE 2 x)).1) U S hU hS hl hr
  have hrev := (hL 0).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide))
  refine hi f.symm hrev (hd f (fun x => (lt_min_iff.mp (lt_min_iff.mp (hD x)).2).2))
    ?_ S U hS hU hr hl
  intro x
  rw [reverse_observation Q b f (hL 0) hrev x]
  exact (lt_min_iff.mp (lt_min_iff.mp (hE 0 x)).2).1

/-- Both continuous strong-arc families are chosen before the measure.
The local surface is required only in the relevant time direction. -/
theorem theoremD_perturbation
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
        ∃ u s : M → ℝ → M,
        Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) u (L 2)) ∧
        Nonempty (StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) s (L 0)) ∧
        Continuous (fun q : M × ℝ => u q.1 q.2) ∧
        Continuous (fun q : M × ℝ => s q.1 q.2) ∧
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            (0 < lineExponent 3 μ f (L 1) → HasBaseSurfaces μ Q (L 1) u →
              P.PositiveConclusion Q μ f hL) ∧
            (lineExponent 3 μ f (L 1) < 0 → HasBaseSurfaces μ Q (L 1) s →
              P.NegativeConclusion Q μ f hL)) :=
  P.theoremD_of_twin Q B b A hΓ r hA hu hs hc hf (twin_arcs Q B b A r hA hu hs hc hf)

end ProjectiveModel
end
end LedrappierYoung.Vertical
