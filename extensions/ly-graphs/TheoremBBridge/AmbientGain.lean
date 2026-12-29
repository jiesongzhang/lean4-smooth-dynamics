import TheoremBBridge.AmbientBoth
import TheoremBBridge.AmbientLower
import TheoremBBridge.ProjectionCost

/-!
# Simultaneous terminal gains under a factor map

The two terminal observations on the extension may be constructed
separately. Their projected labels enter through the three-label
comparison, which requires no exact dimension on the base.
-/

open ErgodicTheory
open InvariantGraphs.SpectralOrder InvariantGraphs.LedrappierYoung
open ErgodicTheory.Multifractal InvariantGraphs.TwoSided.Counting
open MeasureTheory Filter Set Bundle Manifold ErgodicTheory.Entropy
open InvariantGraphs SmoothDynamics.Frame SmoothDynamics.LocalDimension
open scoped ENNReal NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y] [RiemannianBundle TX(n,Y)]
    [IsContinuousRiemannianBundle V(n) TX(n,Y)] [IsRiemannianManifold I(n) Y]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [ChartedSpace V(d) X] [IsManifold I(d) 1 X] [RiemannianBundle TX(d,X)]
    [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X]
    {ν : Measure Y} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Y ≃ᵐ Y} {T : X ≃ᵐ X} {proj : Y → X} {α β : ℝ}

variable {P : FactorFlag ν μ F.toEquiv T.toEquiv proj}
    {Q : FactorFlag ν μ F.symm.toEquiv T.symm.toEquiv proj}

omit [IsContinuousRiemannianBundle V(d) TX(d,X)] [IsRiemannianManifold I(d) X] in
private theorem TangentComparison.both_tests (hP : TangentComparison n d F T P)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hu : ChartHolder n F β) (hq : P.q ≠ 0) :
    (∃ a > 0, PlaqueExpansion ν F.toEquiv P.up.terminalLabel a) ∧
      ∀ b > 0, WordGrowth ν F.toEquiv.symm b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, S, _, G, _, _, _, hl, _⟩ := hP
  have h := G.ambient_tests S he hF hFi hu hq
  have hterm : P.up.terminalLabel = G.profile.terminalLabel := by
    rw [FactorProfile.terminalLabel, FactorProfile.terminalLabel,hl]
    rfl
  rw [hterm]
  exact h

theorem TangentComparison.lower_both (hP : TangentComparison n d F T P)
    (hQ : TangentComparison n d F.symm T.symm Q)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    (hn : ¬ NoZeroRate n ν F) (hq : P.q ≠ 0) (hr : Q.q ≠ 0) :
    lowerHD μ + ENNReal.ofReal P.gain + ENNReal.ofReal Q.gain ≤ lowerHD ν := by
  have he' := Ergodic.symm (e := F) he
  have hn' : ¬ NoZeroRate n ν F.symm := fun h => hn (h.symm he' hFi hF)
  have hD := hP.projected_cost he hF hFi hf hfi hu hb hn hq
  have hE := hQ.projected_cost he' hFi hF hfi hf (hu.inverse hF hFi) (hb.inverse hf hfi) hn' hr
  obtain ⟨⟨a,ha,h₁⟩,hQ'⟩ := hP.both_tests he hF hFi hu hq
  obtain ⟨⟨b,hb',h₂⟩,hP'⟩ := hQ.both_tests he' hFi hF (hu.inverse hF hFi) hr
  obtain ⟨_,hL⟩ := smooth_lipschitz hF
  obtain ⟨_,hJ⟩ := smooth_lipschitz hFi
  obtain ⟨_,_,_,patches⟩ := choose_metric_patches (d:=d) (X:=X)
  obtain ⟨_,_,_,_,_,_,P₀,_,hu₀,hball⟩ := Atlas.manifold_atlas patches hfi (hb.inverse hf hfi)
  obtain ⟨_,_,_,_,hl,j⟩ := P₀.embedding hu₀ hball
  have hm := HasMesh.of_bilipschitz hl j (isCompact_range hl.continuous).isBounded
  have hrel := h₁.lower_both h₂ (hP' _ (half_pos ha)) (hQ' _ (half_pos hb'))
    (half_lt_self ha) (half_lt_self hb') he he' hL hJ P.factor P.lip hD hE hm
    P.up.terminal_dimension Q.up.terminal_dimension P.base.terminal_dimension Q.base.terminal_dimension
    (ENNReal.ofReal_toReal_le (a := lowerHD μ))
  have hfin : lowerHD μ ≠ ∞ := riemannian_lowerHD_ne_top d μ
  rw [← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg P.gain_nonneg,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg P.gain_nonneg) Q.gain_nonneg,
    ← P.dimension_identity, ← Q.dimension_identity]
  exact hrel

end LedrappierYoung
