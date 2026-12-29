import TheoremBBridge.GraphLabels
import TheoremBBridge.AmbientBound
import TheoremBBridge.SpectrumVolumeChart
import PesinBridge.TheoremAPartitions

/-!
# The measurable invariant graph corollary in Section 4

Equality of the lower Hausdorff dimensions forces the measurable
section to agree with the measurable leaf lift for almost every
conditional partner. One single lift works for all increasing
subordinate labels. The conclusions do not concern all points of an
individual leaf.
-/

open MeasureTheory Filter Set Manifold Bundle
open InvariantGraphs SmoothDynamics.ConditionalPlaques
open SmoothDynamics.Frame SmoothDynamics.Pesin RenormalisationCLT.Pesin
open scoped ContDiff

namespace LedrappierYoung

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

set_option maxHeartbeats 2000000 in
/-- The lift is defined on entire fast leaves at typical centers.
The equality with the graph is an assertion about conditional laws. -/
theorem measurable_graph_equality (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hs : ∀ z, Function.Surjective (mfderiv I(d) I(k) proj z)) (hd : k < d)
    (hfac : Function.Semiconj proj F f) (hm : Measurable φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hap : 0 < a) (ha : ∀ᵐ x ∂μ, a ∈ exponentsAt I(k) f x)
    (hvert : ∀ᵐ x ∂μ, ∀ b ∈ verticalRates d k F.toHomeomorph.toEquiv proj (φ x), b < a)
    (heq : lowerHD (μ.map φ) = lowerHD μ) :
    letI : IsProbabilityMeasure (μ.map φ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    let T := f.toHomeomorph.toMeasurableEquiv
    let S := F.toHomeomorph.toMeasurableEquiv
    ∃ (t h : ℝ) (P : MeasurablePartition M) (L : M → M → N), 0 < t ∧ t < a ∧
      (∀ᵐ x ∂μ, (∀ b ∈ verticalRates d k S.toEquiv proj (φ x), b < t) ∧
        IsLeast (exponentsAt I(k) f x ∩ Ici t) a ∧
        IsLeast (exponentsAt I(d) F (φ x) ∩ Ici t) a) ∧
      CutEntropy μ T t a h ∧ CutEntropy (μ.map φ) S t a h ∧
      IncreasingSubordinate μ T.toEquiv t P.index ∧
      Measurable (Function.uncurry L) ∧
      (∀ᵐ x ∂μ, BijOn proj (FastLeaf S.toEquiv t (φ x)) (FastLeaf T.toEquiv t x)) ∧
      (∀ᵐ x ∂μ, ∀ y ∈ FastLeaf T.toEquiv t x, L x y ∈ FastLeaf S.toEquiv t (φ x) ∧
        proj (L x y) = y ∧ S (L x y) = L (T x) (T y)) ∧
      ∀ {B : Type} [MeasurableSpace B] [StandardBorelSpace B] {b : M → B},
        IncreasingSubordinate μ T.toEquiv t b →
        ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ b x, φ y = L x y := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let T := f.toHomeomorph.toMeasurableEquiv
  let S := F.toHomeomorph.toMeasurableEquiv
  obtain ⟨σ, t, du, hσ, hst, hta, _, hg⟩ :=
    bijective_fast_projection f F μ he hp hs hd hfac hm hφ hid hap ha hvert
  have ht := hσ.trans hst
  have hcut {s : Set ℝ} (h : IsLeast (s ∩ Ioi σ) a) : IsLeast (s ∩ Ici t) a :=
    ⟨⟨h.1.1, mem_Ici.mpr hta.le⟩, fun _ hx =>
      h.2 ⟨hx.1, mem_Ioi.mpr (hst.trans_le (mem_Ici.mp hx.2))⟩⟩
  have hb : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici t) a :=
    hg.mono fun _ h => hcut h.2.1
  have hu : ∀ᵐ z ∂μ.map φ, IsLeast (exponentsAt I(d) F z ∩ Ici t) a :=
    (hm.measurableEmbedding hid.injective).ae_map_iff.mpr
      (hg.mono fun _ h => hcut h.2.2.1)
  have hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf S.toEquiv t (φ x)) (FastLeaf T.toEquiv t x) := by
    filter_upwards [hg] with x hx
    obtain ⟨L, P, _, _, hL, hP, _, hj, _⟩ := hx.2.2.2
    change BijOn proj (FastLeaf F.toHomeomorph.toEquiv t (φ x)) (FastLeaf f.toHomeomorph.toEquiv t x)
    rwa [hL.leaf, hP.leaf]
  have hbase : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, FastDisk I(k) T.toEquiv t x L := by
    filter_upwards [hg] with x hx
    obtain ⟨L, _, _, _, hL, _⟩ := hx.2.2.2
    exact ⟨L, hL⟩
  obtain ⟨P, hinc, hin, hout, hblock⟩ := exists_fast_partition (f := T.toEquiv)
    he f.toHomeomorph.continuous f.toHomeomorph.symm.continuous ht hbase
  have hA : FastAtoms μ T.toEquiv t P := ⟨hinc, hin, hout, hblock⟩
  have hsub := hA.subordinate (ae_tube_subset_fastLeaf f μ he ht hta hb)
  obtain ⟨g, hmet, hmet'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hmet.continuous, hmet'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm, rfl⟩
  have he' : Ergodic S (μ.map φ) := hmp.ergodic_of_ergodic_semiconj he S.measurable hφ
  have hπ : MeasurePreserving proj (μ.map φ) μ := by
    refine ⟨hp.continuous.measurable, ?_⟩
    rw [Measure.map_map hp.continuous.measurable hm, show proj ∘ φ = id from funext hid,
      Measure.map_id]
  have hp' : ContMDiff I(d) I(k) 1 proj := hp.of_le (by simp)
  obtain ⟨_, hl⟩ := smooth_lipschitz hp'
  obtain ⟨h, hb', hu'⟩ := equal_cut_entropies (T := T) he' hπ F.holder.1 F.holder_symm.1
    f.holder.1 f.holder_symm.1 hp' (.of_forall hs) hfac
    (chartHolder_of_pesin F.holder F.β_pos F.β_le_one)
    (chartHolder_of_pesin f.holder f.β_pos f.β_le_one) ht hta hb hu heq
  obtain ⟨L, hL, hcomm, hall⟩ :=
    common_measurable_lift (f := T) (F := S) he.toMeasurePreserving
      F.toHomeomorph.symm.continuous hl hm hid hfac hφ ht hb' hu' hbij
  refine ⟨t, h, P, L, ht, hta, ?_, hb', hu', hsub, hL, hbij, hcomm, hall⟩
  exact hg.mono fun _ hx =>
    ⟨fun b h => (hx.1 b h).trans hst, hcut hx.2.1, hcut hx.2.2.1⟩

end LedrappierYoung
