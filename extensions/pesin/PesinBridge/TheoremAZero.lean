import PesinBridge.RecurrentProjection
import PesinBridge.TheoremAFormula

/-!
# The zero-loss alternative in Theorem A

We identify the two partial entropies by their values on all increasing
subordinate partitions. When they agree, the section and the projection
are mutually inverse C¹ maps with locally Hölder derivatives on entire
typical fast leaves. Positive loss precludes saturation almost everywhere.
-/

open ProbabilityTheory SmoothDynamics.ConditionalPlaques
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
open scoped MeasureTheory
open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin SmoothDynamics.Frame RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β : ℝ} {proj : N → M} {φ : M → N}

variable [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a : ℝ}

set_option maxHeartbeats 2600000 in
/-- Nonnegativity, the zero-loss alternative with whole-leaf regularity,
and the nonsaturation criterion at a common spectral cut. -/
theorem theoremA_zero (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    ∃ (τ : ℝ) (du : ℕ) (hbase hgraph : ℝ),
      0 < τ ∧ τ < a ∧ 0 < du ∧
      (∀ᵐ x ∂μ, (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < τ) ∧
        IsLeast (exponentsAt I(k) f x ∩ Ici τ) a ∧
        IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a ∧
        RegularFastPair d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
          proj φ τ du x) ∧
      HasFastEntropy μ f.toHomeomorph.toEquiv τ hbase ∧
      HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ hgraph ∧
      0 ≤ hbase - hgraph ∧
      (hbase - hgraph = 0 ↔ ∀ᵐ x ∂μ,
        φ '' FastLeaf f.toHomeomorph.toEquiv τ x = FastLeaf F.toHomeomorph.toEquiv τ (φ x)) ∧
      (hbase - hgraph = 0 → ∀ᵐ x ∂μ,
        ∃ (L : ImmersedLeaf I(k) M α) (P : ImmersedLeaf I(d) N β),
          L.dim = du ∧ P.dim = du ∧
          FastDisk I(k) f.toHomeomorph.toEquiv τ x L ∧
          FastDisk I(d) F.toHomeomorph.toEquiv τ (φ x) P ∧
          TubeTopology f.toHomeomorph.toEquiv τ L.param ∧
          TubeTopology F.toHomeomorph.toEquiv τ P.param ∧
          ∃ g : E(L.dim) ≃ E(P.dim), HolderEquiv (min α β) g ∧
            (∀ v, φ (L.param v) = P.param (g v)) ∧
            (∀ u, proj (P.param u) = L.param (g.symm u))) ∧
      (0 < hbase - hgraph ↔ ∀ᵐ x ∂μ,
        φ '' FastLeaf f.toHomeomorph.toEquiv τ x ≠ FastLeaf F.toHomeomorph.toEquiv τ (φ x)) := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨τ, du, ht, hta, hd', hgap, P, B, mB, hB, ζ, _, _, _, _, _,
    K, _, _, _, _, _, _, _, _, _, _, hr, hb, hu, loss⟩ :=
    theoremA_formula f F μ he hp hs hd hfac hm hφ hid hap ha hvert hvol
  have hreg := ae_regular_fast_pair f F μ he hp hfac hm.measurable hφ hid ht hta
    (hgap.mono fun _ h => h.2.1) (hgap.mono fun _ h => h.2.2.1) (hgap.mono fun _ h => h.2.2.2)
  rw [← hr] at hb
  refine ⟨τ, du, _, _, ht, hta, hd', ?_, hb, hu, loss.comparison.nonneg,
    loss.zero, ?_, loss.positive⟩
  · filter_upwards [hgap, hreg] with x hx hx'
    exact ⟨hx.1, hx.2.1, hx.2.2.1, hx'⟩
  · intro hz
    filter_upwards [hreg, loss.zero.mp hz] with x hx hsx
    obtain ⟨L, Q, dl, dq, hl, hq, tl, tq, e, he, hpr, hsect⟩ := hx
    exact ⟨L, Q, dl, dq, hl, hq, tl, tq, e.symm, ⟨he.2, he.1⟩, hsect hsx, fun u => (hpr u).symm⟩

end InvariantGraphs
