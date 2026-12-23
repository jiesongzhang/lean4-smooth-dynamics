module

public import PesinBridge.DArcCenter
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# A common ambient set of zero arclength on all center arcs

The set of points with positive center exponent is measurable. Its
intersection with every regular lifted center arc has zero arclength.
An ambient measure with almost everywhere positive center exponent is
therefore singular to every projected arclength measure, with one and the
same measurable witness for all the arcs.
-/

@[expose] public section

open MeasureTheory Set Filter SmoothDynamics.GrowthTransport
open scoped Topology

namespace InvariantGraphs.CenterArc

variable {X : Type*} [MeasurableSpace X] {f : X → X} {d : X → ℝ}

/-- Measurability does not require ergodicity or a fixed value of the exponent. -/
theorem measurableSet_positiveRate {w : X → ℕ → ℝ}
    (hw : ∀ n, Measurable fun x => w x n) (hp : ∀ x n, 0 < w x n) :
    MeasurableSet {x | ∃ c > (0:ℝ), HasRate (w x) c} := by
  let v (n : ℕ) (x : X) := (n:ℝ)⁻¹ * Real.log (w x n)
  have hv (n : ℕ) : Measurable (v n) :=
    measurable_const.mul (Real.measurable_log.comp (hw n))
  have he : {x | ∃ c > (0:ℝ), HasRate (w x) c} =
      {x | ∃ c, Tendsto (fun n => v n x) atTop (𝓝 c)} ∩
      {x | 0 < liminf (fun n => v n x) atTop} := by
    ext x
    constructor
    · rintro ⟨c,hc,h⟩
      have ht : Tendsto (fun n => v n x) atTop (𝓝 c) := h.2
      exact ⟨⟨c,ht⟩,hc.trans_eq ht.liminf_eq.symm⟩
    · rintro ⟨⟨c,ht⟩,hc⟩
      exact ⟨c, ht.liminf_eq ▸ hc, Eventually.of_forall (hp x), ht⟩
  rw [he]
  exact (measurableSet_exists_tendsto hv).inter
    (measurableSet_lt measurable_const (Measurable.liminf hv))

/-- The witness set depends only on the base dynamics and the center multiplier. -/
def positiveSet (f : X → X) (d : X → ℝ) : Set X :=
  {x | ∃ c > (0:ℝ), HasRate (jac f d x) c}

theorem measurableSet_positiveSet (hf : Measurable f) (hd : Measurable d)
    (h0 : ∀ x, d x ≠ 0) : MeasurableSet (positiveSet f d) := by
  refine measurableSet_positiveRate (w := jac f d) (fun n => ?_) (fun x n => ?_)
  · exact Finset.measurable_prod _ (fun i _ => continuous_abs.measurable.comp (hd.comp (hf.iterate i)))
  · exact Finset.prod_pos fun _ _ => abs_pos.mpr (h0 _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → V} {γ : ℝ → V} {z : V →L[ℝ] ℝ} {D K l r : ℝ}
    {proj : V → X} {e : X → V} {μ : Measure X}

namespace InvariantLine

/-- A zero-arclength statement on the base, counting every passage of
the projected curve. -/
theorem positiveSet_null (h : InvariantLine F proj f e d)
    (hf : Measurable f) (hd : Measurable d) (hproj : Measurable (proj ∘ γ))
    (hg : ContDiff ℝ 1 γ) (hlr : l ≤ r) (htan : Tangent proj e γ l r)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|) :
    (arcLengthMeasure γ l r).map (proj ∘ γ) (positiveSet f d) = 0 := by
  rw [Measure.map_apply hproj (measurableSet_positiveSet hf hd h.nonzero)]
  exact compl_mem_ae_iff.mp (h.ae_no_positive_center_rate hg hlr htan hD hK hcone)

/-- The ambient measure and the pushed-forward arclength are singular. -/
theorem singular (h : InvariantLine F proj f e d)
    (hf : Measurable f) (hd : Measurable d) (hproj : Measurable (proj ∘ γ))
    (hg : ContDiff ℝ 1 γ) (hlr : l ≤ r) (htan : Tangent proj e γ l r)
    (hD : ∀ p, |z (F p) - z p| ≤ D) (hK : 0 ≤ K)
    (hcone : ∀ x, 1 ≤ K * |z (e x)|)
    (hpos : ∀ᵐ x ∂μ, ∃ c > (0:ℝ), HasRate (jac f d x) c) :
    (arcLengthMeasure γ l r).map (proj ∘ γ) ⟂ₘ μ :=
  ⟨positiveSet f d, measurableSet_positiveSet hf hd h.nonzero,
    h.positiveSet_null hf hd hproj hg hlr htan hD hK hcone, mem_ae_iff.mp hpos⟩

end InvariantLine

end InvariantGraphs.CenterArc
