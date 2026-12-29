import TheoremBBridge.AmbientRefinement
import TheoremBBridge.SpectralFactor
import TheoremBRectangles
import TheoremBGeneral

/-!
# A full entropy refinement at the final projected level

The finite past used in the upper word estimates may refine the
terminal label. The new label is still subordinate at the same cut,
so the projected atomic overlap persists.
-/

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

theorem TangentComparison.projected_cost (hP : TangentComparison n d F T P)
    (he : Ergodic F ν)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hf : ContMDiff I(d) I(d) 1 T) (hfi : ContMDiff I(d) I(d) 1 T.symm)
    (hu : ChartHolder n F β) (hb : ChartHolder d T α)
    (hn : ¬ NoZeroRate n ν F) (hq : P.q ≠ 0) :
    ProjectedCost ν F.toEquiv (P.base.terminalLabel.pull proj P.factor.measurable) := by
  obtain ⟨_, _, lam, ρ, _, _, _, _, _, _, A, _, _, S, R, G, H, J, hχ, _, _, _, hlab, _⟩ := hP
  have ht : Ergodic T μ := P.factor.ergodic_of_ergodic_semiconj he T.measurable P.intertwines
  have Z := R.leafSpectrum ht hf hfi hb
  obtain ⟨B, W, h, hw, ho, heq, hfast⟩ := G.terminal_refinement S he hF hFi hu hn hq
  refine ⟨B, W, h, hw, ho, heq, ?_⟩
  have hq' := Nat.one_le_iff_ne_zero.mpr hq
  have hc := J.pos P.q hq' le_rfl
  rw [← hχ] at hfast
  rw [FactorProfile.terminalLabel, ite_eq_right hq, hlab]
  change ∀ᵐ z ∂ν, 0 < (B.law ν z).real
    {w | (UnstableFlag.level A (index J.strict P.χ P.q)).l (proj w) =
      (UnstableFlag.level A (index J.strict P.χ P.q)).l (proj z)}
  rcases index_cases J.strict P.χ hq' with ⟨he', he''⟩ | ⟨j, he', hj⟩
  · rw [he']
    exact Z.observed_point P.factor P.intertwines P.lip hfi.continuous hc hfast he''
  · rw [he', UnstableFlag.level, ite_eq_right (Nat.succ_ne_zero _)]
    exact Z.observed P.factor P.intertwines P.lip hfi.continuous hc hfast hj
      (H.intrinsic j (hc.trans_le hj.1.2)).1

end LedrappierYoung
