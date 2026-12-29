import TheoremBBridge.VerticalBaseSurface

/-!
# Theorem D with local input in the base manifold

The smooth ambient maps, immersed surfaces and both curve families
in the conclusion are maps into M. The covering and basis coordinates
are used only inside the proof.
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

def BaseSurfaces
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i)) : Prop :=
    (0 < lineExponent 3 μ f (L 1) →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) arc (L 2) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
        HasBaseSurfaces μ Q (L 1) arc →
      P.PositiveConclusion Q μ f hL) ∧
    (lineExponent 3 μ f (L 1) < 0 →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) arc (L 0) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
        HasBaseSurfaces μ Q (L 1) arc →
      P.NegativeConclusion Q μ f hL)

set_option maxHeartbeats 1800000 in
theorem theoremD_lattice_surfaces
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
            P.BaseSurfaces Q μ f hL) := by
  obtain ⟨ε,hε,h⟩ := P.theoremD_lattice_sheets Q B b A hΓ r hA hu hs hc hf
  refine ⟨ε,hε,?_⟩
  intro f h₀ h₁
  obtain ⟨L,hL,hμ⟩ := h f h₀ h₁
  refine ⟨L,hL,fun μ _ => ⟨(hμ μ).1,?_⟩⟩
  intro he hv
  obtain ⟨hp,hn⟩ := (hμ μ).2 he hv
  constructor
  · intro hsign a D ha H
    exact hp hsign a D ha (H.sheets B (hL 1) (hL 2) D)
  intro hsign a D ha H
  have hi (i) := (hL i).inverse (T := f.toEquiv) (f.contMDiff.of_le (by decide))
    (f.symm.contMDiff.of_le (by decide))
  exact hn hsign a D ha (H.sheets B (hi 1) (hi 0) D)

end ProjectiveModel
end
end LedrappierYoung.Vertical
