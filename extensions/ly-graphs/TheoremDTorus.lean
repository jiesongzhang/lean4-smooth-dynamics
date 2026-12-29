import TheoremBBridge.FlatDescent
import TheoremDAutomatic
import TheoremBBridge.FlatLifts

/-!
# The two signs of Theorem D on a flat quotient near a product

Only the fixed linear model is supplied with a lift. One neighbourhood
controls the displacement and the derivative, simultaneously for all
ergodic absolutely continuous probabilities. The remaining dynamical
inputs concern the strong arcs and a local disk in the relevant sign.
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
def QuotientConclusion
    (P : ProjectiveModel 5 3 2 proj J) (μ : Measure M) [IsProbabilityMeasure μ]
    (f : M ≃ₘ^2⟮I(3), I(3)⟯ M) (hL : ∀ i, InvariantTangentLine 3 f (L i))
    (b : Coeff ≃L[ℝ] W) : Prop :=
    (0 < lineExponent 3 μ f (L 1) →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f) arc (L 2) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
        HasGraphDisks μ Q (L 1) B.proj (row b 1) (row b 2) arc →
      P.PositiveConclusion Q μ f hL) ∧
    (lineExponent 3 μ f (L 1) < 0 →
      ∀ (arc : M → ℝ → M), StrongArcs 3 (C1PlusHolderDiffeo.ofContMDiffTwo f.symm) arc (L 0) →
      Continuous (fun q : M × ℝ => arc q.1 q.2) →
        HasGraphDisks μ Q (L 1) B.proj (row b 1) (row b 0) arc →
      P.NegativeConclusion Q μ f hL)

set_option maxHeartbeats 1800000 in
theorem theoremD_near_product
    (P : ProjectiveModel 5 3 2 proj J) (b : Coeff ≃L[ℝ] W)
    (A : W ≃L[ℝ] W) (g : M ≃ M) (hg : ContMDiff I(3) I(3) 1 g)
    (hπ : Function.Semiconj B.proj A g)
    (r : Fin 3 → ℝ) (hA : ∀ i, A (column b i) = r i • column b i)
    (hu : ∀ i, ‖column b i‖ = 1)
    (hs : |r 0| < 1) (hc : r 1 = 1) (hf : 1 < |r 2|) :
    ∃ ε > (0:ℝ), ∀ (f : M ≃ₘ^2⟮I(3), I(3)⟯ M),
      (∀ x, dist (f x) (g x) < ε) →
      (∀ x, ‖(Q.action (C1PlusHolderDiffeo.ofContMDiffTwo f) x).toContinuousLinearMap -
        A.toContinuousLinearMap‖ < ε) →
      ∃ (L : Fin 3 → ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
        (hL : ∀ i, InvariantTangentLine 3 f (L i)),
        ∀ (μ : Measure M) [IsProbabilityMeasure μ], RateWindow μ f L ∧
          (Ergodic f μ → μ ≪ (μH[(3 : ℝ)] : Measure M) →
            P.QuotientConclusion Q B μ f hL b) := by
  have hz (p : W) : row b 1 (A p) = row b 1 p := by
    have he := diagonal b A.toContinuousLinearMap (r := r) hA (b.symm p) 1
    rw [b.apply_symm_apply,hc,one_mul] at he
    exact he
  obtain ⟨δ,hδ,hd⟩ := B.lifts A g hg hπ (row b 1) hz
  obtain ⟨η,hη,ht⟩ := P.theoremD_automatic Q b A.toContinuousLinearMap r hA hu hs
    (by rw [hc,abs_one]) hf
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro f h₀ h₁
  obtain ⟨U,S,hU,hS,_,_⟩ := hd f (fun x => (lt_min_iff.mp (h₀ x)).1)
  obtain ⟨L,hL,hm⟩ := ht f (fun x => (lt_min_iff.mp (h₁ x)).2)
  refine ⟨L,hL,fun μ _ => ⟨(hm μ).1,?_⟩⟩
  intro he hv
  obtain ⟨hp,hn⟩ := (hm μ).2 he hv
  constructor
  · intro hpos arc D ha H
    apply hp hpos arc D ha U
    rwa [hU]
  intro hneg arc D ha H
  apply hn hneg arc D ha S
  rwa [hS]

/-- The linear map only needs to preserve the kernel of the covering
in both directions. The test for closeness can be stated on the cover. -/
theorem theoremD_lattice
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
            P.QuotientConclusion Q B μ f hL b) := by
  obtain ⟨g,hg⟩ := B.descends A hΓ
  obtain ⟨ε,hε,h⟩ := P.theoremD_near_product Q B b A g (B.regular_descended hg) hg
    r hA hu hs hc hf
  refine ⟨ε,hε,fun f h₀ h₁ => h f ?_ h₁⟩
  intro x
  obtain ⟨p,rfl⟩ := B.surjective x
  rw [← hg p]
  exact h₀ p

end ProjectiveModel
end
end LedrappierYoung.Vertical
