import PesinBridge.DFastSupport
import PesinBridge.DFastLabel
import PesinBridge.DFastCode
import PesinBridge.LabelRateDiameter
import PesinBridge.LossDichotomy
import PesinBridge.GraphBallBase

/-!
# A strict Hausdorff gain using only the fast partition downstairs

A tracking estimate gives a measurable encoding of the lifted equivalence
relation on the graph. If the new label has the same information rate,
conditional support forces a whole small fast tube to lift. Any defect
therefore gives strictly positive gain. No invariant manifolds, conditional
density theorem or entropy formula for the lifted map are assumed.
-/

open Filter MeasureTheory Set RenormalisationCLT.Pesin
open SmoothDynamics.ConditionalPlaques SmoothDynamics.GraphDimension
open scoped NNReal ENNReal MeasureTheory

namespace InvariantGraphs

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] {μ : Measure X} [IsProbabilityMeasure μ] {P : MeasurablePartition X}
    {f : X ≃ X} {F : Z ≃ Z} {φ : X → Z} {τ c d t : ℝ}

theorem WindowTracking.refinement (ht : WindowTracking μ f F τ φ P.index c)
    (hf : MeasurePreserving f μ μ) (hi : Continuous f.symm)
    (hφ : Function.Semiconj φ f F) (hc : c < τ) (p : FastAtoms μ f t P) :
    ∃ b : X → (ℕ → Bool) × (ℕ → ℕ → ℕ → Bool), FastRefinement μ f F τ φ P.index b := by
  obtain ⟨K,_,hK,h⟩ := ht.closed_cover hφ P.measurable_index hc
  obtain ⟨g,hg,he⟩ := fast_section_codes h
  exact fastRefinement_of_code hf hi hφ P.measurable_index p.increasing hg
    (hK.mono fun _ hx => mem_iUnion.mpr hx) he

variable [MeasurableSpace Z] [BorelSpace Z] {π : Z → X} {K : ℝ≥0}

theorem WindowTracking.tube_of_no_gain (ht : WindowTracking μ f F τ φ P.index c)
    (he : Ergodic f μ) (hi : Continuous f.symm)
    (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (hp : LipschitzWith K π) (hid : Function.LeftInverse π φ)
    (hc : 0 < c) (hcτ : c < τ) (hct : c < t)
    (p : FastAtoms μ f t P) (hb : BasePartition μ f t P.index)
    (hgen : NameGenerates μ f P.index) (hfin : FiniteStep μ f P.index)
    (hvol : μ ≪ (μH[d] : Measure X)) (hd : 0 ≤ d)
    (hno : lowerHD (μ.map φ) ≤ ENNReal.ofReal d) :
    ∀ᵐ x ∂μ, ∃ r > (0 : ℝ), ∀ y ∈ Tube f t r x, φ y ∈ FastLeaf F τ (φ x) := by
  obtain ⟨b,hb'⟩ := ht.refinement he.toMeasurePreserving hi hφ hcτ p
  obtain ⟨_,hle,_,hiff⟩ := hb'.conditional_invariance he.toMeasurePreserving hφ
    hb.meas p.increasing hgen hfin
  apply ht.tube_of_conditional hφ hb.meas hcτ hb.support
  apply hiff.mp
  refine hle.eq_or_lt.resolve_right ?_
  intro hlt
  obtain ⟨D,hD,hD'⟩ := exists_between (sub_pos.mpr hlt)
  obtain ⟨s,hcs,hst⟩ := exists_between hct
  have hratio : 0 < 1 / c - 1 / s := sub_pos.mpr (one_div_lt_one_div_of_lt hc hcs)
  obtain ⟨q,hq,hq'⟩ := exists_between (mul_pos hratio hD)
  have htest := ht.loss_test hb' he hφ hb.meas p.increasing hgen hfin hD'
  have hgain := htest.dimension he hb.meas p.increasing hm.measurable hp hid hc hcs hq'
    (ae_lowerExponent_of_ac_hausdorff hvol) (p.diameter_blocks he (hc.trans hcs) hst)
  exact (not_le.mpr (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hd hq) |>.mpr
    (lt_add_of_pos_right d hq))) (hgain.trans hno)

end InvariantGraphs
