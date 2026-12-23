import PesinBridge.PartialEntropy

/-!
# Entropy part of Theorem A for a given base partition

Choose the spectral cut before choosing any labels. Every base partition
satisfying the explicit base conditions yields a graph partition, the
projected-law equality criterion, and the two saturation alternatives.
Both rates are independent of the increasing subordinate labels at
this cut. Existence of the base input and the dimension bounds are
separate problems.
-/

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

set_option maxHeartbeats 1500000 in
/-- At a positive base exponent above all vertical rates, the loss for
the constructed pair of increasing subordinate generators is nonnegative.
It vanishes exactly for saturation of almost every entire leaf. The
geometric witness also gives the local inverse at a typical center. -/
theorem theoremA_entropy (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    ∃ (τ : ℝ) (du : ℕ), 0 < τ ∧ τ < a ∧ 0 < du ∧ (∀ᵐ x ∂μ,
      (∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < τ) ∧
      IsLeast (exponentsAt I(k) f x ∩ Ici τ) a ∧
      IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a ∧
      FastPairAt d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv proj φ τ du x) ∧
      ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] (ξ : M → Y),
        BasePartition μ f.toHomeomorph.toEquiv τ ξ →
        ∃ (B : Type) (_ : MeasurableSpace B) (_ : StandardBorelSpace B) (ζ : N → B),
          LossDichotomy μ (μ.map φ) f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv
            proj φ τ ξ ζ ∧
          HasFastEntropy μ f.toHomeomorph.toEquiv τ (stepRate μ f.toHomeomorph.toEquiv ξ) ∧
          HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ
            (stepRate (μ.map φ) F.toHomeomorph.toEquiv ζ) := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨τ, du, hτ, hτa, hdu, hg⟩ :=
    graph_germ_criterion f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨K, hK⟩ := (smooth_factor (β := 1) le_rfl hp).1
  refine ⟨τ, du, hτ, hτa, hdu, hg, ?_⟩
  intro Y _ _ ξ p
  have hpair : ∀ᵐ x ∂μ,
      FastPairAt d k α β f.toHomeomorph.toEquiv F.toHomeomorph.toEquiv proj φ τ du x :=
    hg.mono fun _ hx => hx.2.2.2
  obtain ⟨B, mB, hB, ζ, hz⟩ :=
    p.loss_dichotomy he f.toHomeomorph.symm.continuous.measurable
      F.toHomeomorph.continuous.measurable F.toHomeomorph.symm.continuous
      hK hm hid hfac hφ hτ hpair
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic F.toHomeomorph.toEquiv (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  exact ⟨B, mB, hB, ζ, hz, hz.intrinsic p he.toMeasurePreserving he'.toMeasurePreserving
    f.toHomeomorph.symm.continuous F.toHomeomorph.symm.continuous hτ⟩

end InvariantGraphs
