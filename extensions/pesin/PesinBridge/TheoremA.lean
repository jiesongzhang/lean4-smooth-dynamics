import PesinBridge.TheoremAZero
import PesinBridge.WindowGain
import PesinBridge.WindowSmooth

/-!
# The nonuniform non-fractal alternative

The positive-loss branch uses observations of graph balls over a single
base flag. The entropy of no other flag is needed. In particular, we do
not assume an entropy-dimension formula or exact dimensionality.
-/

open SmoothDynamics SmoothDynamics.GraphDimension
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

set_option maxHeartbeats 4000000 in
/-- Rigidity, Hausdorff dimension gain and lower box dimension for a continuous invariant section.
The number b is identified as the actual maximum vertical exponent. -/
theorem theoremA (f : C1PlusHolderDiffeo I(k) M α)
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
    ∃ (τ : ℝ) (du : ℕ) (hbase hgraph b : ℝ),
      (∀ᵐ x ∂μ, IsGreatest (verticalRates d k F.toHomeomorph.toEquiv proj (φ x)) b) ∧
      b < τ ∧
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
        φ '' FastLeaf f.toHomeomorph.toEquiv τ x ≠ FastLeaf F.toHomeomorph.toEquiv τ (φ x)) ∧
      (0 < hbase - hgraph →
        0 < b ∧ ENNReal.ofReal ((k : ℝ) + (1 / b - 1 / a) * (hbase - hgraph)) ≤
          lowerHD (μ.map φ) ∧
        (k : ℝ) < (k : ℝ) + (1 / b - 1 / a) * (hbase - hgraph) ∧
        lowerHD (μ.map φ) ≤ dimH (range φ) ∧
        ENNReal.ofReal ((k : ℝ) + 1 - b / a) ≤
          SmoothDynamics.GraphPacking.lowerBoxDim (range φ)) := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  obtain ⟨τ, du, hbase, hgraph, ht, hta, hdu, hgap, hbase', hgraph', hnonneg,
    hzero, hsmooth, hpos⟩ :=
    theoremA_zero f F μ he hp hs hd hfac hm hφ hid hap ha hvert hvol
  obtain ⟨g, hg, hg'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg.continuous, hg'⟩
  obtain ⟨G, hG, hG'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨G, hG.continuous, hG'⟩
  let u := Frame.choose d N
  let l := Frame.choose k M
  let T := f.toHomeomorph.toMeasurableEquiv
  have hT : Ergodic T μ := he
  let S := F.toHomeomorph.toEquiv
  let s := f.toHomeomorph.toEquiv
  have hF : ContMDiff I(d) I(d) 1 S := F.holder.1
  have hFi : ContMDiff I(d) I(d) 1 S.symm := F.holder_symm.1
  have hf : ContMDiff I(k) I(k) 1 s := f.holder.1
  have hfi : ContMDiff I(k) I(k) 1 s.symm := f.holder_symm.1
  have hobs : Function.Semiconj φ T S := hφ
  obtain ⟨_, _, b, _, hspec⟩ :=
    spectrum_with_frames u l hT hF hFi hf hfi (hp.of_le (by simp)) hs hd hfac hm.measurable hobs
  have hb := hspec.mono fun _ hx => hx.2
  obtain ⟨_, htop, hcut⟩ := (hb.and hgap).exists
  have hbt : b < τ := hcut.1 _ htop.1
  refine ⟨τ, du, hbase, hgraph, b, hb, hbt, ht, hta, hdu, hgap, hbase', hgraph', hnonneg,
    hzero, hsmooth, hpos, ?_⟩
  intro hloss
  have hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf S τ (φ x)) (FastLeaf s τ x) := by
    filter_upwards [hgap] with x hx
    obtain ⟨L, P, _, _, hl, hq, _, _, e, _, heq, _⟩ := hx.2.2.2
    rw [hl.leaf, hq.leaf]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨e v, heq v⟩
    · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hvw
      exact congrArg P.param (e.injective (L.injective
        ((heq v).trans (hvw.trans (heq w).symm))))
    · rintro _ ⟨v, rfl⟩
      refine ⟨P.param (e.symm v), mem_range_self _, ?_⟩
      rw [← heq, e.apply_symm_apply]
  have hv := hb.mono fun _ hx => (show ∀ q ∈ _, q ≤ b from fun q hq => hx.2 hq)
  exact window_gain f F μ he hp hfac hm hφ hid ht hta (hgap.mono fun _ hx => hx.2.1)
    (hgap.mono fun _ hx => hx.2.2.1) hbij hbase' hgraph' hvol (hbt.trans hta) hloss
    (fun _ _ hu heps => verticalWindowBound_of_rates f F μ he hp hm hφ hid hv hu heps)

end InvariantGraphs
