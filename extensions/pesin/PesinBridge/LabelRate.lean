import PesinBridge.PartialEntropy
import SmoothDynamics.GrowthTransport
import ErgodicTheory.Ergodic.Birkhoff

/-!
# Conditional cylinder rates for a fast cut

The one-step information is integrable whenever the finite conditional
entropies are bounded. The product rule and Birkhoff then give an almost
sure exponential rate. For the graph comparison, both measures are
evaluated on exactly the same base cylinder.
-/

open Filter MeasureTheory MeasurableSpace Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques
open SmoothDynamics.GrowthTransport

namespace InvariantGraphs

section Increasing

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {f : X ≃ X}

/-- The conditional masses of an increasing label have a pointwise rate.
Generation and subordination are unnecessary for this step. -/
theorem FiniteStep.mass_rate (h : FiniteStep μ f a) (he : Ergodic f μ)
    (ha : Measurable a) (hi : mY.comap a ≤ (mY.comap a).comap f) :
    ∀ᵐ x ∂μ, HasRate (mass μ f a x) (-stepRate μ f a) := by
  have hf := he.toMeasurePreserving
  have hpos : ∀ᵐ x ∂μ, ∀ j : ℕ, 0 < mass μ f a (f^[j] x) 1 :=
    ae_all_iff.mpr fun j => (hf.iterate j).quasiMeasurePreserving.ae h.1
  have hint : Integrable (fun x => Real.log (mass μ f a x 1)) μ := by
    simpa only [Pi.neg_def, neg_neg] using h.2.neg
  have hb := ErgodicTheory.tendsto_birkhoffAverage_ae_integral he hint
  rw [stepRate, integral_neg, neg_neg]
  filter_upwards [hb, hpos, ae_product hf ha hi] with x hx hp hprod
  refine ⟨Eventually.of_forall fun n => ?_, hx.congr' ?_⟩
  · rw [hprod n]
    exact Finset.prod_pos fun i _ => hp i
  · filter_upwards with n
    rw [hprod n, Real.log_prod (fun j _ => (hp j).ne')]
    rfl

end Increasing

section Fast

variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {a : X → Y} {f : X ≃ X} {t r : ℝ}

theorem IncreasingSubordinate.mass_rate (ha : IncreasingSubordinate μ f t a)
    (he : Ergodic f μ) (hfin : FiniteStep μ f a) :
    ∀ᵐ x ∂μ, HasRate (mass μ f a x) (-stepRate μ f a) :=
  hfin.mass_rate he ha.meas ha.increasing

/-- Every increasing subordinate label realizes the intrinsic partial
entropy as the almost sure decay rate of its conditional cylinders. -/
theorem HasFastEntropy.mass_rate (hr : HasFastEntropy μ f t r)
    (he : Ergodic f μ) (ha : IncreasingSubordinate μ f t a) :
    ∀ᵐ x ∂μ, HasRate (mass μ f a x) (-r) := by
  have hf := he.toMeasurePreserving.measurable
  have h := hr.all_labels ha
  have hfin := (upperBound_finiteRates_iff hf ha.meas).mp h.1
  rw [h.unique (hfin.1.isLUB hf ha.meas)]
  exact ha.mass_rate he hfin.1

end Fast

section Graph

variable {M N Y B : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [MetricSpace N] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {a : M → Y} {b : M → B}
    {f : M ≃ M} {F : N ≃ N} {t : ℝ} {φ : M → N}

/-- The log ratio on a common base cylinder detects the entropy loss.
Only the coarser label needs a finiteness hypothesis. -/
theorem FastRefinement.loss_rate (h : FastRefinement μ f F t φ a b)
    (he : Ergodic f μ) (hφ : Function.Semiconj φ f F)
    (ha : Measurable a) (hi : mY.comap a ≤ (mY.comap a).comap f)
    (hgen : NameGenerates μ f a) (hfin : FiniteStep μ f a) :
    ∀ᵐ x ∂μ, HasRate
      (fun n => (law μ a x).real (atom f a x n) / (law μ b x).real (atom f a x n))
      (-(stepRate μ f a - stepRate μ f b)) := by
  have hf := he.toMeasurePreserving
  have hfb := (h.conditional_invariance hf hφ ha hi hgen hfin).1
  filter_upwards [hfin.mass_rate he ha hi, hfb.mass_rate he h.meas h.increasing,
    h.cylinders hf hφ] with x h₁ h₂ hx
  have hb : mass μ f b x = fun n => (law μ b x).real (atom f a x n) :=
    funext fun n => measureReal_congr (hx n)
  rw [hb] at h₂
  rw [neg_sub, ← neg_sub_neg (stepRate μ f a) (stepRate μ f b)]
  refine ⟨(h₁.1.and h₂.1).mono fun _ hp => div_pos hp.1 hp.2, (h₁.2.sub h₂.2).congr' ?_⟩
  filter_upwards [h₁.1, h₂.1] with n hn hn'
  rw [← mul_sub, ← Real.log_div hn.ne' hn'.ne']
  rfl

variable [MetricSpace M] [BorelSpace M] [CompactSpace M]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [IsProbabilityMeasure (μ.map φ)]
    {proj : N → M}

/-- The denominator is the projected graph conditional, and the rate
is the negative of the loss for the actual graph measure. -/
theorem FastRefinement.projected_loss_rate (h : FastRefinement μ f F t φ a b)
    (he : Ergodic f μ) (hp : Measurable proj) (hm : Measurable φ)
    (hid : Function.LeftInverse proj φ) (hfac : Function.Semiconj proj F f)
    (hφ : Function.Semiconj φ f F)
    (ha : Measurable a) (hi : mY.comap a ≤ (mY.comap a).comap f)
    (hgen : NameGenerates μ f a) (hfin : FiniteStep μ f a) :
    ∀ᵐ x ∂μ, HasRate
      (fun n => (law μ a x).real (atom f a x n) /
        ((law (μ.map φ) (b ∘ proj) (φ x)).map proj).real (atom f a x n))
      (-labelLoss μ (μ.map φ) f F a (b ∘ proj)) := by
  rw [labelLoss, ← graph_stepRate (μ := μ) h.meas hp hm hid he.toMeasurePreserving.measurable hfac]
  filter_upwards [h.loss_rate he hφ ha hi hgen hfin, graph_ae_law (μ := μ) h.meas hp hm hid]
    with x hx hproj
  rwa [hproj]

end Graph

end InvariantGraphs
