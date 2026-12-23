module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Uniform bounds from a Hausdorff area formula

An area identity on the whole source set controls the log density on
every finite-measure piece. The source and target need not be measurable
or have sigma-finite Hausdorff measure.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal MeasureTheory

namespace InvariantGraphs

/-- A bound depending only on the two Lipschitz constants and dimension.
The finite piece may be chosen after the bound, the density and the sets. -/
theorem ae_area_bound {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X ≃ X} {K L : ℝ≥0} (hf : LipschitzWith K f) (hi : LipschitzWith L f.symm)
    (du : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {ψ : X → ℝ} {U V S : Set X}, Measurable ψ →
      (((μH[(du : ℝ)] : Measure X).restrict U).withDensity
        (fun y => ENNReal.ofReal (Real.exp (ψ y)))).map f =
          (μH[(du : ℝ)] : Measure X).restrict V →
      MapsTo f U V → S ⊆ U → MeasurableSet S → (μH[(du : ℝ)] : Measure X) S ≠ ∞ →
      ∀ᵐ y ∂(μH[(du : ℝ)] : Measure X).restrict S, |ψ y| ≤ B := by
  let B := max ((K : ℝ) ^ du) ((L : ℝ) ^ du)
  have he : B ≤ Real.exp B :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B)
  have hpow (M : ℝ≥0) (hM : (M : ℝ) ^ du ≤ B) :
      (M : ℝ≥0∞) ^ (du : ℝ) ≤ ENNReal.ofReal (Real.exp B) := by
    have h := ENNReal.ofReal_le_ofReal (hM.trans he)
    rwa [ENNReal.ofReal_pow M.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.rpow_natCast] at h
  have hK := hpow K (le_max_left _ _)
  have hL := hpow L (le_max_right _ _)
  refine ⟨B, (pow_nonneg K.coe_nonneg du).trans (le_max_left _ _), ?_⟩
  intro ψ U V S hψ ha hmaps hsub hs hfin
  let ρ := (μH[(du : ℝ)] : Measure X)
  let J := fun y => ENNReal.ofReal (Real.exp (ψ y))
  have hm : Measurable J := (Real.continuous_exp.measurable.comp hψ).ennreal_ofReal
  let : IsFiniteMeasure (ρ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hset (C : Set X) (hc : MeasurableSet C) :
      ∫⁻ y in C, J y ∂(ρ.restrict S) = ρ (f '' (C ∩ S)) := by
    have hcs := hc.inter hs
    have hcu : C ∩ S ⊆ U := inter_subset_right.trans hsub
    have hv : f '' (C ∩ S) ⊆ V := image_subset_iff.mpr (hcu.trans hmaps)
    have hfm : MeasurableSet (f '' (C ∩ S)) := by
      rw [f.image_eq_preimage_symm]
      exact hi.continuous.measurable hcs
    have h := congrArg (fun m : Measure X => m (f '' (C ∩ S))) ha
    rw [Measure.map_apply hf.continuous.measurable hfm, preimage_image_eq _ f.injective,
      withDensity_apply _ hcs, Measure.restrict_restrict hcs, inter_eq_left.mpr hcu,
      Measure.restrict_apply hfm, inter_eq_left.mpr hv] at h
    rw [Measure.restrict_restrict hc]
    exact h
  have hup : J ≤ᵐ[ρ.restrict S] fun _ => ENNReal.ofReal (Real.exp B) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
    intro C hc _
    rw [hset C hc, setLIntegral_const, Measure.restrict_apply hc]
    exact (hf.hausdorffMeasure_image_le (Nat.cast_nonneg du) _).trans
      (mul_le_mul_left hK _)
  have hlo : (fun _ => ENNReal.ofReal (Real.exp (-B))) ≤ᵐ[ρ.restrict S] J := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const
    intro C hc _
    rw [hset C hc, setLIntegral_const, Measure.restrict_apply hc]
    have h := hi.hausdorffMeasure_image_le (Nat.cast_nonneg du) (f '' (C ∩ S))
    rw [f.symm_image_image] at h
    have hh := h.trans (mul_le_mul_left hL _)
    refine (mul_le_mul_right hh _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  filter_upwards [hlo, hup] with y h₁ h₂
  exact abs_le.mpr ⟨Real.exp_le_exp.mp ((ENNReal.ofReal_le_ofReal_iff
    (Real.exp_pos (ψ y)).le).mp h₁), Real.exp_le_exp.mp
    ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos B).le).mp h₂)⟩

end InvariantGraphs
