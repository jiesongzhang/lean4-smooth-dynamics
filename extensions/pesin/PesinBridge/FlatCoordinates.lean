module

public import PesinBridge.SliceTransfer
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pulling a product null set back through local coordinates
-/

@[expose] public section

open MeasureTheory Set Module
open scoped MeasureTheory NNReal

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- Pull a product null set back through an injective coordinate map
with a Lipschitz inverse on its image. The set need not be measurable. -/
theorem null_of_chart_prod_null {μ : Measure X} {k : ℕ} {K : ℝ≥0}
    {c : X → U × V} {D : Set X}
    (hd : finrank ℝ (U × V) = k)
    (hμ : μ ≪ (μH[(k : ℝ)] : Measure X))
    (hInv : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ K * dist (c x) (c y))
    {ν : Measure U} {κ : Measure V} [ν.IsAddHaarMeasure] [κ.IsAddHaarMeasure]
    (h : (ν.prod κ) (c '' D) = 0) : μ D = 0 := by
  rcases D.eq_empty_or_nonempty with hD | ⟨x, hx⟩
  · simp [hD]
  let : Nonempty X := ⟨x⟩
  subst k
  have hz := Measure.absolutelyContinuous_isAddHaarMeasure
    (μH[finrank ℝ (U × V)] : Measure (U × V)) (ν.prod κ) h
  have hinj : InjOn c D := by
    intro a ha b hb he
    have hh := hInv a ha b hb
    rw [he, dist_self, mul_zero] at hh
    exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)
  let g := Function.invFunOn c D
  have hg : LeftInvOn g c D := hinj.leftInvOn_invFunOn
  have hl : LipschitzOnWith K g (c '' D) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hg ha, hg hb]
    exact hInv a ha b hb
  have hbound := hl.hausdorffMeasure_image_le (Nat.cast_nonneg (finrank ℝ (U × V)))
  rw [hz, mul_zero] at hbound
  apply hμ
  have hs : D ⊆ g '' (c '' D) := fun a ha => ⟨c a, mem_image_of_mem c ha, hg ha⟩
  exact measure_mono_null hs
    (nonpos_iff_eq_zero.mp hbound)

end InvariantGraphs
