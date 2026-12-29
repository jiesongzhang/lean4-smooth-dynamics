import TheoremBBridge.SpectrumRank
import LedrappierYoung.BothDirections
import RenormalisationCLT.Pesin.Unstable.ChartsTransition

/-!
# One differentiability hypothesis for the two manifold libraries

Castro's preferred charts suffice for the Ledrappier–Young estimates
in arbitrary overlapping source and target charts. The inverse in
the same class just exchanges the two Hölder assumptions.
-/

open Manifold Bundle MeasureTheory Filter Set
open RenormalisationCLT.Pesin RenormalisationCLT.PesinUnstable.Charts
open scoped Topology ContDiff

namespace LedrappierYoung

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(d) M]
  [IsManifold I(d) ∞ M] {α : ℝ}

/-- The derivative in any pair of preferred charts satisfies the LY
local estimate, at the original Hölder exponent. -/
theorem chartHolder_of_pesin {g : M → M}
    (h : IsC1PlusHolder I(d) I(d) α g) (hα : 0 < α) (hα' : α ≤ 1) :
    ChartHolder d g α := by
  refine ⟨hα, fun i j x hi hj => ?_⟩
  let e := extChartAt I(d) i
  have hx : e x ∈ chartDom I(d) g i j := by
    have hx' : x ∈ e.source := by simpa only [e, extChartAt_source] using hi
    refine ⟨e.map_source hx', ?_⟩
    change g (e.symm (e x)) ∈ (extChartAt I(d) j).source
    rw [e.left_inv hx']
    simpa only [extChartAt_source] using hj
  obtain ⟨C, _, V, hV, hC⟩ := locHolderAt_fderiv_chartRep h hα hα' hx
  have ho := isOpen_chartDom (I := I(d)) h.1.continuous i j
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), _,
    inter_mem hV (ho.mem_nhds hx), fun y hy => ?_, fun y hy z hz => ?_⟩
  · exact ((contDiffOn_chartRep h.1 i j).contDiffAt
      (ho.mem_nhds hy.2)).differentiableAt one_ne_zero
  · rw [dist_eq_norm]
    exact (hC y hy.1 z hz.1).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))

omit [MetricSpace M] [IsManifold I(d) ∞ M] in
/-- Reverse time without re-proving any estimate. -/
noncomputable def pesinInverse (f : C1PlusHolderDiffeo I(d) M α) : C1PlusHolderDiffeo I(d) M α :=
  ⟨f.toDiffeomorph.symm, f.β_pos, f.β_le_one, f.holder_symm, f.holder⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [RiemannianBundle TX(d,M)]
    [IsContinuousRiemannianBundle E(d) TX(d,M)] [IsRiemannianManifold I(d) M]
    {μ : Measure M} [IsProbabilityMeasure μ]

/-- An entry point with the regularity data used by the fast leaf construction. -/
theorem formula_of_pesin (f : C1PlusHolderDiffeo I(d) M α) (he : Ergodic f μ)
    (hn : NoZeroRate d μ f) : RiemannianFormula d μ f.toHomeomorph.toMeasurableEquiv :=
  ledrappier_young_holder (T := f.toHomeomorph.toMeasurableEquiv)
    he f.holder.1 f.holder_symm.1 (chartHolder_of_pesin f.holder f.β_pos f.β_le_one) hn

end LedrappierYoung
