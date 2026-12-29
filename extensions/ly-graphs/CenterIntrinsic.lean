import TheoremBBridge.GeneralLiftIntrinsic
import CenterOrbits

/-!
# The entropy in the center formula is the intrinsic partial entropy

Each open interval between two successive positive graph rates gives
one intrinsic entropy, for every increasing subordinate label and every
threshold in that interval. In particular the first rate in the exact
dimension formula is the entropy of the fastest Pesin foliation.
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


variable [ConnectedSpace N] {ν : Measure N} [IsProbabilityMeasure ν] {b : ℝ}

set_option maxHeartbeats 1500000 in
/-- Both cuts are interpreted using the original definition by a supremum
over finite partitions. The cut is chosen after the entropy value. -/
theorem CenterResult.intrinsic (F : C1PlusHolderDiffeo I(5) N β) (he : Ergodic F ν)
    (hc : 0 < c) (ha : 2*c < a) (hb : a+c < b)
    (hr : RatesRealized 5 ν F (centerGraphRates a c b))
    (H : CenterResult ν F.toHomeomorph.toMeasurableEquiv a c) :
    let S := F.toHomeomorph.toEquiv
    ∃ h, CenterLaw ν a c h ∧
      (∀ t ∈ Ioo (a-c) a, HasFastEntropy ν S t h) ∧
      (∀ t ∈ Ioo c (a-c), HasFastEntropy ν S t a) := by
  let T := F.toHomeomorph.toMeasurableEquiv
  have he' : Ergodic T ν := he
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(5) ∞ E(5) R(5,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(5) R(5,N) := ⟨G, hG.continuous, hG'⟩
  obtain ⟨_, _, R⟩ := hr.simple_spectrum (T := T)
    (centerGraphRates_strict hc ha hb) he' F.holder.1 F.holder_symm.1
  have hleaf := R.leafSpectrum he' F.holder.1 F.holder_symm.1
    (chartHolder_of_pesin F.holder F.β_pos F.β_le_one)
  have hcut {u v t : ℝ} (H₀ : FastEntropy ν T u v) (ht : 0 < t) (htu : t < u)
      (hg : IsLeast (range (centerGraphRates a c b) ∩ Ici t) u) :
      HasFastEntropy ν T.toEquiv t v := by
    have h₁ := H₀.cut hleaf he'.toMeasurePreserving F.toHomeomorph.symm.continuous ht hg htu
    have h₂ : ∀ᵐ x ∂ν, IsLeast (exponentsAt I(5) T x ∩ Ici t) u := by
      filter_upwards [R.full] with x hx
      rwa [R.exponentsAt_eq hx]
    obtain ⟨_, _, _, hsub, _⟩ := intrinsic_cut_of_gap F he ht htu h₂
    exact h₁.intrinsic he'.toMeasurePreserving F.toHomeomorph.symm.continuous ht hsub
  obtain ⟨h, hh, _, hlaw, h₂, _⟩ := H
  refine ⟨h, hlaw, ?_, ?_⟩
  · rintro t ⟨ht, ht'⟩
    refine hcut hh (by linarith) ht' ⟨⟨⟨0, rfl⟩, ht'.le⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    have h' := mem_Ici.mp hi
    fin_cases i
    · exact le_rfl
    · change t ≤ a-c at h'
      linarith
    · change t ≤ c at h'
      linarith
    · change t ≤ -(a+c) at h'
      linarith
    · change t ≤ -b at h'
      linarith
  · rintro t ⟨ht, ht'⟩
    refine hcut h₂ (hc.trans ht) ht' ⟨⟨⟨1, rfl⟩, ht'.le⟩, ?_⟩
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    have h' := mem_Ici.mp hi
    fin_cases i
    · exact sub_le_self a hc.le
    · exact le_rfl
    · change t ≤ c at h'
      linarith
    · change t ≤ -(a+c) at h'
      linarith
    · change t ≤ -b at h'
      linarith

end LedrappierYoung
