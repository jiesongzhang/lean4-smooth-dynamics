import CenterSmooth
import TheoremBBridge.SpectrumVolumeDCenter

/-!
# The center formula from smooth volume

Only the two positive rates on the base and a pair of vertical rates
are specified. The first two rates and absolute continuity determine
the negative base rate, the two entropies and the missing growth
information. No partial entropy or conditional dimension is an input.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Frame RenormalisationCLT.Pesin ErgodicTheory.Entropy InvariantGraphs
open InvariantGraphs.LedrappierYoung SmoothDynamics.GraphPacking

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

omit [ConnectedSpace M] [IsRiemannianManifold I(3) M] in
/-- The threshold used for the C¹ argument lies between the two
positive base rates. This test is automatic from the full spectrum. -/
theorem RatesRealized.center_cut
    (f : C1PlusHolderDiffeo I(3) M α) (he : Ergodic f μ)
    (hb : RatesRealized 3 μ f (centerBaseRates a c))
    (hc : 0 < c) (ha : 2*c < a) (ht : c < t) (ht' : t < a) :
    ∀ᵐ x ∂μ, IsLeast (exponentsAt I(3) f x ∩ Ici t) a := by
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) R(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) R(3,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨_, _, S⟩ := hb.simple_spectrum (T := f.toHomeomorph.toMeasurableEquiv)
    (centerBaseRates_strict hc ha) he f.holder.1 f.holder_symm.1
  filter_upwards [S.full] with x hx
  have heq : exponentsAt I(3) f x = range (centerBaseRates a c) := S.exponentsAt_eq hx
  rw [heq]
  refine ⟨⟨⟨0, rfl⟩, mem_Ici.mpr ht'.le⟩, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  have h' := mem_Ici.mp hi
  fin_cases i
  · exact le_rfl
  · change t ≤ c at h'
    linarith
  · change t ≤ -(a+c) at h'
    linarith

omit [ConnectedSpace M] in
/-- The full formula also applies before establishing strictness. -/
theorem center_of_vertical_rates
    (f : C1PlusHolderDiffeo I(3) M α) (F : C1PlusHolderDiffeo I(5) N β)
    (he : Ergodic f μ) (hp : IsSubmersion I(5) I(3) 1 proj)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hc : 0 < c) (ha : 2*c < a)
    (hb : RatesRealized 3 μ f (centerBaseRates a c))
    (hk : ksEntropy μ f = ((a+c : ℝ) : EReal))
    (hv : ∀ᵐ x ∂μ, ∃ s : ℝ, s < -a ∧
      verticalRates 5 3 F.toHomeomorph.toEquiv proj (φ x) = {s-c, a-c}) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    CenterResult (μ.map φ) F.toHomeomorph.toMeasurableEquiv a c := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(3) ∞ E(3) R(3,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(3) R(3,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) R(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) R(5,N) := ⟨G, hG.continuous, hG'⟩
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  have hπ : MeasurePreserving proj (μ.map φ) μ := by
    refine ⟨hp.contMDiff.continuous.measurable, ?_⟩
    rw [Measure.map_map hp.contMDiff.continuous.measurable hm, show proj ∘ φ = id from funext hid,
      Measure.map_id]
  have hErg := hmp.ergodic_of_ergodic_semiconj he F.holder.1.continuous.measurable hφ
  obtain ⟨b, hb', hl⟩ := hb.centerLift (F := F.toHomeomorph.toMeasurableEquiv)
    (f := f.toHomeomorph.toMeasurableEquiv) hErg hπ F.holder.1 F.holder_symm.1
    f.holder.1 f.holder_symm.1 hp hfac hmp hv
  exact center_of_rates (F := F.toHomeomorph.toMeasurableEquiv)
    (T := f.toHomeomorph.toMeasurableEquiv) he F.holder.1 F.holder_symm.1
    f.holder.1 f.holder_symm.1 hp.contMDiff hfac hmp hφ hid
    (chartHolder_of_pesin F.holder F.β_pos F.β_le_one)
    (chartHolder_of_pesin f.holder f.β_pos f.β_le_one) hc ha hb' hk hb hl

/-- Smooth volume supplies the base entropy and the third base rate. -/
theorem center_of_volume
    (f : C1PlusHolderDiffeo I(3) M α) (F : C1PlusHolderDiffeo I(5) N β)
    (he : Ergodic f μ) (hp : IsSubmersion I(5) I(3) 1 proj)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hc : 0 < c) (ha : 2*c < a)
    (hvol : μ ≪ (μH[(3 : ℝ)] : Measure M))
    (hfast : ∀ᵐ x ∂μ, a ∈ exponentsAt I(3) f x)
    (hcenter : ∀ᵐ x ∂μ, c ∈ exponentsAt I(3) f x)
    (hv : ∀ᵐ x ∂μ, ∃ s : ℝ, s < -a ∧
      verticalRates 5 3 F.toHomeomorph.toEquiv proj (φ x) = {s-c, a-c}) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    CenterResult (μ.map φ) F.toHomeomorph.toMeasurableEquiv a c := by
  obtain ⟨hb, hk⟩ := center_base_of_volume f he hvol hc (by linarith : c < a) hfast hcenter
  exact center_of_vertical_rates f F he hp hfac hm hφ hid hc ha hb hk hv

end LedrappierYoung
