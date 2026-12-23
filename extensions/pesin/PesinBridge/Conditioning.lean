module

public import PesinBridge.Gibbs
public import PesinBridge.MassRatio
public import SmoothDynamics.ConditionalCylinder
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Conditioning reduces information, including its equality case

Disintegrate over the finer label. Both conditioning laws are then
constant almost surely on that fiber. Tonelli and the log inequality
apply without choosing or enumerating the positive-mass subatoms.
-/

@[expose] public section

open MeasureTheory MeasurableSpace ProbabilityTheory Filter Set
open scoped ENNReal
open SmoothDynamics.ConditionalPlaques SmoothDynamics.ConditionalTower

namespace InvariantGraphs

variable {X Y B C : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace C] [MeasurableEq C] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : X → Y} {b : X → B} {c : X → C}

/-- Mass of the observed fiber of c, conditional on a. -/
noncomputable def weight (μ : Measure X) [IsProbabilityMeasure μ] (a : X → Y)
    (c : X → C) (x : X) : ℝ≥0∞ :=
  law μ a x {y | c y = c x}

omit [StandardBorelSpace Y] in
theorem measurable_weight (μ : Measure X) [IsProbabilityMeasure μ]
    (ha : Measurable a) (hc : Measurable c) : Measurable (weight μ a c) := by
  let K := (condExpKernel μ (mY.comap a)).comap id (measurable_id'' ha.comap_le)
  have he : MeasurableSet {z : X × X | c z.2 = c z.1} :=
    measurableSet_eq_fun (hc.comp measurable_snd) (hc.comp measurable_fst)
  exact Kernel.measurable_kernel_prodMk_left (κ := K) he

/-- Almost every fine fiber sees the two conditioning measures as constants. -/
theorem ae_fixed_laws (μ : Measure X) [IsProbabilityMeasure μ]
    (hb : Measurable b) (h : mY.comap a ≤ mB.comap b) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂law μ b x, law μ a y = law μ a x ∧ law μ b y = law μ b x := by
  filter_upwards [ae_same_observation (μ := μ) hb.comap_le
    (measurable_iff_comap_le.mpr h), ae_same_label (μ := μ) hb] with x hx hy
  filter_upwards [hx, hy] with y h₁ h₂
  exact ⟨law_eq_of_label_eq h₁, law_eq_of_label_eq h₂⟩

omit [StandardBorelSpace B] in
theorem bind_law_eq (μ : Measure X) [IsProbabilityMeasure μ] (hb : Measurable b) :
    μ.bind (law μ b) = μ := by
  ext s hs
  have hm := (condExpKernel μ (mB.comap b)).measurable.mono hb.comap_le le_rfl
  rw [Measure.bind_apply hs hm.aemeasurable]
  change (∫⁻ y, condExpKernel μ (mB.comap b) y s ∂μ) = _
  rw [← lintegral_trim hb.comap_le (measurable_condExpKernel hs),
      ← Measure.bind_apply hs (condExpKernel μ (mB.comap b)).aemeasurable,
      condExpKernel_comp_trim hb.comap_le]

theorem lintegral_weight_ratio_le (μ : Measure X) [IsProbabilityMeasure μ]
    (hb : Measurable b) (h : mY.comap a ≤ mB.comap b) (hc : Measurable c) :
    (∫⁻ x, weight μ a c x / weight μ b c x ∂μ) ≤ 1 := by
  let r (x : X) := weight μ a c x / weight μ b c x
  have hm := (condExpKernel μ (mB.comap b)).measurable.mono hb.comap_le le_rfl
  calc
    _ = ∫⁻ x, r x ∂μ.bind (law μ b) := by rw [bind_law_eq μ hb]
    _ ≤ ∫⁻ x, ∫⁻ y, r y ∂law μ b x ∂μ := Measure.lintegral_bind_le r μ hm.aemeasurable
    _ ≤ ∫⁻ _x, 1 ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_fixed_laws μ hb h] with x hx
      refine le_trans (le_of_eq ?_) (lintegral_mass_ratio_le (law μ b x) (law μ a x) hc)
      apply lintegral_congr_ae
      filter_upwards [hx] with y hy
      unfold r weight
      rw [hy.1, hy.2]
    _ = 1 := by simp

/-- Conditional Gibbs inequality and rigidity for any standard Borel
observation with finite information relative to the coarse label. -/
theorem conditioned_information (ha : Measurable a) (hb : Measurable b)
    (h : mY.comap a ≤ mB.comap b) (hc : Measurable c)
    (hpos : ∀ᵐ x ∂μ, 0 < (weight μ a c x).toReal)
    (hint : Integrable (fun x => -Real.log (weight μ a c x).toReal) μ) :
    (∀ᵐ x ∂μ, 0 < (weight μ b c x).toReal) ∧
    Integrable (fun x => -Real.log (weight μ b c x).toReal) μ ∧
    (∫ x, -Real.log (weight μ b c x).toReal ∂μ) ≤ ∫ x, -Real.log (weight μ a c x).toReal ∂μ ∧
    ((∫ x, -Real.log (weight μ b c x).toReal ∂μ) = ∫ x, -Real.log (weight μ a c x).toReal ∂μ ↔
      ∀ᵐ x ∂μ, (weight μ b c x).toReal = (weight μ a c x).toReal) :=
  gibbs_of_ratio (measurable_weight μ ha hc) (measurable_weight μ hb hc)
    (fun _ => prob_le_one) hpos hint (lintegral_weight_ratio_le μ hb h hc)

/-- Equality of the weights at sampled points determines the conditional
distribution of the entire observation, simultaneously on all Borel sets. -/
theorem ae_map_of_weights (hb : Measurable b)
    (h : mY.comap a ≤ mB.comap b) (hc : Measurable c)
    (hpos : ∀ᵐ x ∂μ, 0 < (weight μ b c x).toReal)
    (heq : ∀ᵐ x ∂μ, (weight μ b c x).toReal = (weight μ a c x).toReal) :
    ∀ᵐ x ∂μ, (law μ b x).map c = (law μ a x).map c := by
  filter_upwards [ae_fixed_laws μ hb h, ae_ae_condExpKernel hb.comap_le (hpos.and heq)]
    with x hx hy
  apply map_eq_of_mass_eq _ _ hc
  · filter_upwards [hx, hy] with y h₁ h₂
    exact h₁.2 ▸ (ENNReal.toReal_pos_iff.mp h₂.1).1
  · filter_upwards [hx, hy] with y h₁ h₂
    rw [← h₁.1, ← h₁.2]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h₂.2.symm

end InvariantGraphs
