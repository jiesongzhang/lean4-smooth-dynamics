import PesinBridge.Backwards
import PesinBridge.FastAtoms

/-!
# A single family of plaques suffices for leafwise absolute continuity

No leaf partition is fixed. A product image meeting the ergodic measure
in a nonsingular part suffices. The parameter maps need only have
Lipschitz inverses along individual slices. The Lipschitz constants
can be unbounded and need not be given measurably.
-/

open Filter MeasureTheory Set SmoothDynamics.FastLeaves
open scoped ENNReal NNReal MeasureTheory

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {f : X ≃ X} {t : ℝ} {du : ℕ}

/-- A Borel set meeting each fast leaf in a Hausdorff null set is null.
The condition does not involve labels, conditional probabilities, or Jacobians. -/
def FastFubini (μ : Measure X) (f : X ≃ X) (t : ℝ) (du : ℕ) : Prop :=
  ∀ D : Set X, MeasurableSet D →
    (∀ x, (μH[(du : ℝ)] : Measure X) (D ∩ FastLeaf f t x) = 0) → μ D = 0

/-- Under ergodicity, even a common nonzero component with a reference
measure suffices. Only the forward map needs a Lipschitz bound. -/
theorem FastFubini.of_overlap [IsFiniteMeasure μ] {K : ℝ≥0}
    (hν : FastFubini ν f t du) (he : Ergodic f μ) (hi : Measurable f.symm)
    (hl : LipschitzWith K f) (hov : ¬ν ⟂ₘ μ) :
    FastFubini μ f t du := by
  intro D hD hn
  by_contra hp
  have hnull (n : ℕ) (x : X) :
      (μH[(du : ℝ)] : Measure X) ((f.symm^[n]) ⁻¹' D ∩ FastLeaf f t x) = 0 := by
    induction n generalizing x with
    | zero => exact hn x
    | succ n ih =>
      have h := hl.hausdorffMeasure_image_le (Nat.cast_nonneg du)
        ((f.symm^[n]) ⁻¹' D ∩ FastLeaf f t (f.symm x))
      rw [ih, mul_zero] at h
      refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp h)
      rintro y ⟨hy, hy'⟩
      refine ⟨f.symm y, ⟨?_, ?_⟩, f.apply_symm_apply y⟩
      · exact hy
      · rw [fastLeaf_eq] at hy' ⊢
        exact mem_symm_apply_iff.mpr hy'
  refine hov ⟨⋃ n : ℕ, (f.symm^[n]) ⁻¹' D,
    MeasurableSet.iUnion (fun n => (hi.iterate n) hD),
    measure_iUnion_null (fun n => hν _ ((hi.iterate n) hD) (hnull n)), ?_⟩
  apply ae_iff.mp
  filter_upwards [ae_frequently_backward_mem he hi hD hp] with x hx
  obtain ⟨n, hn⟩ := hx.exists
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- A measurable product image can be used without any compatibility
between its transverse coordinates and the eventual atom labels. -/
theorem fastFubini_of_map_prod {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
    (θ : Measure A) (σ : Measure U) {q : A × U → X} (hq : Measurable q)
    (hpl : ∀ᵐ a ∂θ, ∃ x, ∀ᵐ u ∂σ, q (a, u) ∈ FastLeaf f t x)
    (hac : ∀ᵐ a ∂θ, σ.map (fun u => q (a, u)) ≪ (μH[(du : ℝ)] : Measure X)) :
    FastFubini ((θ.prod σ).map q) f t du := by
  intro D hD hn
  rw [Measure.map_apply hq hD]
  apply Measure.measure_prod_null_of_ae_null (hq hD)
  filter_upwards [hpl, hac] with a ha hc
  obtain ⟨x, hx⟩ := ha
  have hz := hc (hn x)
  have he : Measurable (fun u => q (a, u)) := hq.comp measurable_prodMk_left
  have hpre := (Measure.le_map_apply he.aemeasurable (D ∩ FastLeaf f t x)).trans_eq hz
  change σ ((fun u => q (a, u)) ⁻¹' D) = 0
  refine (measure_congr ?_).trans (nonpos_iff_eq_zero.mp hpre)
  filter_upwards [hx] with u hu
  exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩

/-- It is enough to find a single product chart whose image measure is
not mutually singular to the ergodic measure. -/
theorem fastFubini_of_plaque_chart [IsFiniteMeasure μ] {K : ℝ≥0}
    (he : Ergodic f μ) (hi : Measurable f.symm) (hl : LipschitzWith K f)
    {A U : Type*} [MeasurableSpace A] [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    (θ : Measure A) (σ : Measure U) {q : A × U → X} (hq : Measurable q)
    (hov : ¬(θ.prod σ).map q ⟂ₘ μ)
    (hpl : ∀ᵐ a ∂θ, ∃ x, ∀ᵐ u ∂σ, q (a, u) ∈ FastLeaf f t x)
    (hinv : ∀ᵐ a ∂θ, ∃ C : ℝ≥0, AntilipschitzWith C (fun u => q (a, u)))
    (hac : σ ≪ (μH[(du : ℝ)] : Measure U)) :
    FastFubini μ f t du := by
  refine FastFubini.of_overlap (fastFubini_of_map_prod θ σ hq hpl ?_) he hi hl hov
  filter_upwards [hinv] with a ha
  obtain ⟨C, hC⟩ := ha
  refine Measure.AbsolutelyContinuous.mk fun D hD hz => ?_
  have hm : Measurable (fun u => q (a, u)) := hq.comp measurable_prodMk_left
  rw [Measure.map_apply hm hD]
  apply hac
  have h := hC.hausdorffMeasure_preimage_le (Nat.cast_nonneg du) D
  rwa [hz, mul_zero, nonpos_iff_eq_zero] at h

end InvariantGraphs
