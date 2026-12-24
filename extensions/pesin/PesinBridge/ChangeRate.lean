module

public import PesinBridge.EntropyRigidity
public import PesinBridge.JoinMass
public import PesinBridge.MeanTransfer
import Mathlib.Tactic.Linarith

/-!
# Changing the partition by a measurable coboundary

At a point where both conditional overlap probabilities are positive,
compute the mass of the joint refinement in two orders. The difference
of one-step informations is a coboundary, with no moment assumption on
the logarithm of either overlap.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter
open SmoothDynamics.ConditionalCylinder

namespace InvariantGraphs

private theorem log_overlap {a b j p q p' q' : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hj : 0 ≤ j) (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p') (hq' : 0 < q')
    (h₁ : j * p = a * p') (h₂ : j * q = b * q') :
    0 < b ∧ -Real.log b - -Real.log a =
      (Real.log q' - Real.log p') - (Real.log q - Real.log p) := by
  have hj' : 0 < j := lt_of_le_of_ne hj fun h => by
    rw [← h, zero_mul] at h₁
    exact (mul_pos ha hp').ne h₁
  have hb' : 0 < b := lt_of_le_of_ne hb fun h => by
    rw [← h, zero_mul] at h₂
    exact (mul_pos hj' hq).ne' h₂
  have e := congrArg Real.log h₁
  have e' := congrArg Real.log h₂
  rw [Real.log_mul hj'.ne' hp.ne', Real.log_mul ha.ne' hp'.ne'] at e
  rw [Real.log_mul hj'.ne' hq.ne', Real.log_mul hb'.ne' hq'.ne'] at e'
  exact ⟨hb', by linarith⟩

/-- Two increasing labels with almost surely positive conditional
overlaps in both directions have the same rate. Finiteness of just
one of the two rates suffices. -/
theorem stepRate_of_overlap {X Y B : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {b : X → B} {f : X ≃ X}
    (hf : MeasurePreserving f μ μ) (ha : Measurable a) (hb : Measurable b)
    (hia : mY.comap a ≤ (mY.comap a).comap f)
    (hib : mB.comap b ≤ (mB.comap b).comap f)
    (hp : ∀ᵐ x ∂μ, 0 < (weight μ a b x).toReal)
    (hq : ∀ᵐ x ∂μ, 0 < (weight μ b a x).toReal)
    (hfin : FiniteStep μ f a) :
    FiniteStep μ f b ∧ stepRate μ f b = stepRate μ f a := by
  let w (x : X) := Real.log (weight μ b a x).toReal - Real.log (weight μ a b x).toReal
  let u (x : X) := -Real.log (mass μ f a x 1)
  let v (x : X) := -Real.log (mass μ f b x 1)
  have he : ∀ᵐ x ∂μ, 0 < mass μ f b x 1 ∧ v x - u x = w (f x) - w x := by
    filter_upwards [hfin.1, hp, hq, hf.quasiMeasurePreserving.ae (hp.and hq),
      join_mass hf ha hb hia hib, join_mass_swap hf ha hb hia hib] with x hx h₁ h₂ h₃ he he'
    exact log_overlap hx measureReal_nonneg measureReal_nonneg h₁ h₂ h₃.1 h₃.2 he he'
  have hw : Measurable w := (measurable_weight μ hb ha).ennreal_toReal.log.sub
    (measurable_weight μ ha hb).ennreal_toReal.log
  have hv : Measurable v := (measurable_weight μ hb (hb.comp hf.measurable)).ennreal_toReal.log.neg
  have hv' : ∀ᵐ x ∂μ, 0 ≤ v x := ae_of_all _ fun _ =>
    neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one)
  have hu : Integrable u μ := hfin.2
  obtain ⟨hi, h⟩ := mean_transfer hf hu hv hw hv' (he.mono fun _ hx => hx.2)
  exact ⟨⟨he.mono fun _ hx => hx.1, hi⟩, h⟩

end InvariantGraphs
