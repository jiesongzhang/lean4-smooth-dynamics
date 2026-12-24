module

public import PesinBridge.CompactHausdorff
public import PesinBridge.Tube
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A measurable logarithmic Jacobian from shrinking backward tubes

Both volumes are measured in the ambient metric. Pulling the tube
relation back along the inverse map on the second factor gives the
closed relation for the forward images as well.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped MeasureTheory Topology

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X ≃ X} {du : ℕ}

/-- Ratio of forward image volume to tube volume at radius `1 / (n + 1)`. -/
noncomputable def tubeRatio (f : X ≃ X) (t : ℝ) (du n : ℕ) (x : X) : ℝ :=
  ((μH[(du : ℝ)] : Measure X) (f '' Tube f t (1 / ((n : ℝ) + 1)) x)).toReal /
    ((μH[(du : ℝ)] : Measure X) (Tube f t (1 / ((n : ℝ) + 1)) x)).toReal

/-- A total function agreeing with the logarithm of the volume derivative
where the ratios have a positive limit. -/
noncomputable def tubeLogJacobian (f : X ≃ X) (t : ℝ) (du : ℕ) (x : X) : ℝ :=
  Real.log (limUnder atTop (fun n => tubeRatio f t du n x))

theorem exp_tubeLogJacobian_of_tendsto {t J : ℝ} {x : X}
    (h : Tendsto (fun n => tubeRatio f t du n x) atTop (𝓝 J)) (hj : 0 < J) :
    Real.exp (tubeLogJacobian f t du x) = J := by
  rw [tubeLogJacobian, h.limUnder_eq, Real.exp_log hj]

variable [CompactSpace X]

theorem measurable_tubeRatio (hi : Continuous f.symm) (hdu : 0 < du) (t : ℝ) (n : ℕ) :
    Measurable (tubeRatio f t du n) := by
  have hd : 0 < (du : ℝ) := Nat.cast_pos.mpr hdu
  have hc := isClosed_tube hi t (1 / ((n : ℝ) + 1))
  have hf : IsClosed {p : X × X | p.2 ∈ f '' Tube f t (1 / ((n : ℝ) + 1)) p.1} := by
    simp_rw [f.image_eq_preimage_symm]
    exact hc.preimage (continuous_fst.prodMk (hi.comp continuous_snd))
  exact (measurable_hausdorff_fiber hf hd).ennreal_toReal.div
    (measurable_hausdorff_fiber hc hd).ennreal_toReal

theorem measurable_tubeLogJacobian (hi : Continuous f.symm) (hdu : 0 < du) (t : ℝ) :
    Measurable (tubeLogJacobian f t du) :=
  (StronglyMeasurable.limUnder (l := atTop) (f := tubeRatio f t du)
    fun n => (measurable_tubeRatio hi hdu t n).stronglyMeasurable).measurable.log

end InvariantGraphs
