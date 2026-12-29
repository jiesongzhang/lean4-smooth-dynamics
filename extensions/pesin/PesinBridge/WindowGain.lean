import PesinBridge.WindowPacking
import PesinBridge.WindowSeparation
import PesinBridge.WindowExcursion
import PesinBridge.WindowCut
import PesinBridge.WindowOuter
import PesinBridge.WindowTrackingStep
import PesinBridge.WindowLimit
import PesinBridge.GraphBallBase
import PesinBridge.LabelRateDiameter
import PesinBridge.LowerBalls

/-!
# Dimension gain from vertical control across an entropy gap

Move the auxiliary partition cut above the chosen geometric rate while
preserving the given entropy difference. Tracking bounds then allow one
to use the entropy loss as the mass gain on a window of scales. Passing
to the endpoint forces positivity of the vertical rate.
-/

open SmoothDynamics.GraphPacking
open scoped Topology
open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory ENNReal NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin SmoothDynamics.GraphDimension

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d k : ℕ} {N M : Type}
  [MetricSpace N] [ChartedSpace E(d) N] [MetricSpace M] [ChartedSpace E(k) M]
  {α β : ℝ} {proj : N → M} {φ : M → N}
  [IsManifold I(d) ∞ N] [IsManifold I(k) ∞ M]
  [RiemannianBundle R(d,N)] [RiemannianBundle R(k,M)]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [ConnectedSpace N]
  [IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)] [IsRiemannianManifold I(d) N]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
  {a b τ hbase hgraph : ℝ}

set_option maxHeartbeats 3200000 in
/-- The one-sided entropy loss estimate with sharp endpoint constants. -/
theorem window_gain (f : C1PlusHolderDiffeo I(k) M α)
    (F : C1PlusHolderDiffeo I(d) N β) (μ : Measure M) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (μ.map φ)]
    (he : Ergodic f μ) (hp : ContMDiff I(d) I(k) ∞ proj)
    (hfac : Function.Semiconj proj F f) (hm : Continuous φ)
    (hφ : Function.Semiconj φ f F) (hid : Function.LeftInverse proj φ)
    (hτ : 0 < τ) (hτa : τ < a)
    (hf : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(k) f x ∩ Ici τ) a)
    (hF : ∀ᵐ x ∂μ, IsLeast (exponentsAt I(d) F (φ x) ∩ Ici τ) a)
    (hbij : ∀ᵐ x ∂μ, BijOn proj (FastLeaf F.toHomeomorph.toEquiv τ (φ x))
      (FastLeaf f.toHomeomorph.toEquiv τ x))
    (hb : HasFastEntropy μ f.toHomeomorph.toEquiv τ hbase)
    (hg : HasFastEntropy (μ.map φ) F.toHomeomorph.toEquiv τ hgraph)
    (hvol : μ ≪ (μH[(k : ℝ)] : Measure M)) (hba : b < a)
    (hloss : 0 < hbase - hgraph)
    (hvert : ∀ u e : ℝ, max 0 b < u → 0 < e →
      VerticalWindowBound μ f.toHomeomorph.toEquiv φ u e) :
    0 < b ∧ ENNReal.ofReal ((k : ℝ) + (1 / b - 1 / a) * (hbase - hgraph)) ≤
      lowerHD (μ.map φ) ∧
      (k : ℝ) < (k : ℝ) + (1 / b - 1 / a) * (hbase - hgraph) ∧
      lowerHD (μ.map φ) ≤ dimH (range φ) ∧
      ENNReal.ofReal ((k : ℝ) + 1 - b / a) ≤ lowerBoxDim (range φ) := by
  have hr := lowerHD_map_le_dimH_range (μ := μ) hm.measurable
  have hdim : lowerHD (μ.map φ) < ⊤ := by
    let : IsFiniteMeasure (μH[(d : ℝ)] : Measure N) :=
      (hausdorff_finite_and_lower_balls d N).1
    have hv : dimH (univ : Set N) ≤ ((d : ℝ≥0) : ℝ≥0∞) := by
      apply dimH_le_of_hausdorffMeasure_ne_top
      rw [NNReal.coe_natCast]
      exact measure_ne_top _ _
    exact ((hr.trans (dimH_mono (subset_univ _))).trans hv).trans_lt ENNReal.coe_lt_top
  obtain ⟨gM, hgM, hgM'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨gM, hgM.continuous, hgM'⟩
  obtain ⟨gN, hgN, hgN'⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(d) ∞ E(d) R(d,N)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(d) R(d,N) := ⟨gN, hgN.continuous, hgN'⟩
  obtain ⟨K, hK⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv f.holder.1
  obtain ⟨L, hL⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    proj (hp.of_le (by simp))
  have hwin : ∀ c s : ℝ, max 0 b < c → c < s → τ < s → s < a →
      (∀ D q : ℝ, D < hbase - hgraph → q < (1 / c - 1 / s) * D →
        ENNReal.ofReal ((k : ℝ) + q) ≤ lowerHD (μ.map φ)) ∧
      (∀ θ : ℝ, c / s < θ → ∀ᵐ x ∂μ, ∀ᶠ ρ : ℝ in 𝓝[>] 0,
        Excursion φ x ρ (ρ ^ θ)) := by
    intro c s hc hcs hτs hsa
    obtain ⟨t, hst, hta⟩ := exists_between hsa
    obtain ⟨u, hbu, huc⟩ := exists_between hc
    have hu := (max_lt_iff.mp hbu).1
    have hτt := hτs.trans hst
    obtain ⟨e, he0, he'⟩ := exists_between
      (lt_min hu (lt_min (sub_pos.mpr huc)
        (lt_min (sub_pos.mpr (hcs.trans hst)) (sub_pos.mpr hτt))))
    obtain ⟨heu, hec, het, heτ⟩ :=
      (show e < u ∧ e < c - u ∧ e < t - c ∧ e < t - τ by
        simpa only [lt_min_iff] using he')
    obtain ⟨P, B, mB, hB, label, p, hgen, hfin, href, hrate⟩ :=
      exists_window_cut f F μ he hp hfac hm hφ hid hτ hτt hta hf hF hbij hb hg
    have hout := p.measurable_outer he (hτ.trans hτt) hK
    have htrack := (hvert u e hbu he0).tracking_of_outer (c := c)
      hout hm hφ f.toHomeomorph.symm.continuous hτ (by linarith only [heτ]) hu he0
      heu.le (by linarith only [hec]) (by linarith only [het])
    constructor
    · intro D q hD hq
      have htest := htrack.loss_test href he hφ P.measurable_index p.increasing hgen hfin
        (hD.trans_eq hrate.symm)
      exact htest.dimension he P.measurable_index p.increasing hm.measurable hL hid
        (max_lt_iff.mp hc).1 hcs hq (ae_lowerExponent_of_ac_hausdorff hvol)
        (p.diameter_blocks he (hτ.trans hτs) hst)
    · intro θ hθ
      have hsep := htrack.separation href he hφ hm f.toHomeomorph.symm.continuous
        p hgen hfin (hloss.trans_eq hrate.symm) (hτ.trans hτs) hst
      exact ae_excursion_of_block I(k) he (max_lt_iff.mp hc).1 hcs hθ hsep
  obtain ⟨hb0, hlower, hpos⟩ := window_limit hτ hτa hba hloss (Nat.cast_nonneg k) hdim
    (fun c s D q hc hcs hτs hsa => (hwin c s hc hcs hτs hsa).1 D q)
  refine ⟨hb0, hlower, hpos, hr, window_packing hm hL hid hvol
    ((div_lt_one (hτ.trans hτa)).mpr hba) ?_⟩
  intro θ hθ hθ'
  have ht := (div_pos hb0 (hτ.trans hτa)).trans hθ
  have hlt := (div_lt_iff₀ (hτ.trans hτa)).mp hθ
  obtain ⟨s, hs, hsa⟩ := exists_between
    (max_lt hτa ((div_lt_iff₀' ht).mpr hlt))
  obtain ⟨hτs, hs'⟩ := max_lt_iff.mp hs
  have hs0 := hτ.trans hτs
  obtain ⟨c, hbc, hc⟩ := exists_between ((div_lt_iff₀' ht).mp hs')
  have hcs := hc.trans (mul_lt_of_lt_one_left hs0 hθ')
  exact (hwin c s (by rwa [max_eq_right hb0.le]) hcs hτs hsa).2 θ ((div_lt_iff₀ hs0).mpr hc)

end InvariantGraphs
