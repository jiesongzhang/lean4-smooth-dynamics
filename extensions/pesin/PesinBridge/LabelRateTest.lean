import PesinBridge.LabelRate

/-!
# Finite likelihood tests for the loss

A finite coding of the next base label can detect any strict lower
bound for the entropy loss. The same coding is used under both laws.
-/

open Filter MeasureTheory MeasurableSpace Set
open SmoothDynamics.ConditionalCylinder SmoothDynamics.ConditionalPlaques

namespace InvariantGraphs

variable {M N Y B : Type} [MeasurableSpace M] [StandardBorelSpace M]
    [MetricSpace N] [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    {μ : Measure M} [IsProbabilityMeasure μ] {a : M → Y} {b : M → B}
    {f : M ≃ M} {F : N ≃ N} {t D : ℝ} {φ : M → N}

/-- Code the next base observation by finitely many symbols. Its
log-likelihood ratio is integrable, exceeds D in expectation and
is evaluated at positive probabilities almost everywhere. -/
theorem FastRefinement.exists_loss_test (h : FastRefinement μ f F t φ a b)
    (he : Ergodic f μ) (hφ : Function.Semiconj φ f F)
    (ha : Measurable a) (hi : mY.comap a ≤ (mY.comap a).comap f)
    (hgen : NameGenerates μ f a) (hfin : FiniteStep μ f a)
    (hD : D < stepRate μ f a - stepRate μ f b) :
    ∃ (n : ℕ) (L : Y → Fin n), Measurable L ∧
      let g := L ∘ a ∘ f
      let P := fun x i => (law μ a x).real {y | g y = i}
      let Q := fun x i => (law μ b x).real {y | g y = i}
      let R := fun x => Real.log (Q x (g x)) - Real.log (P x (g x))
      Integrable R μ ∧ D < (∫ x, R x ∂μ) ∧
        (∀ᵐ x ∂μ, 0 < P x (g x)) ∧ (∀ᵐ x ∂μ, 0 < Q x (g x)) := by
  have hf := he.toMeasurePreserving
  have hfb := (h.conditional_invariance hf hφ ha hi hgen hfin).1
  obtain ⟨_, ⟨n, L, hL, rfl⟩, hlow, _⟩ :=
    (hfin.isLUB hf.measurable ha).exists_between (lt_sub_iff_add_lt.mp hD)
  let g := L ∘ a ∘ f
  have hg : Measurable g := hL.comp (ha.comp hf.measurable)
  let I := fun x => -Real.log ((law μ a x).real {y | g y = g x})
  let J := fun x => -Real.log ((law μ b x).real {y | g y = g x})
  have hI : Integrable I μ := finite_shannon_integrable μ ha hg
  have hJ : Integrable J μ := finite_shannon_integrable μ h.meas hg
  have hupper : (∫ x, J x ∂μ) ≤ stepRate μ f b := by
    have hra : Measurable[mB.comap b] a := measurable_iff_comap_le.mpr h.refines
    apply integral_mono_ae hJ hfb.2
    filter_upwards [hfb.1] with x hx
    apply neg_le_neg
    apply Real.log_le_log hx
    refine measureReal_mono ?_
    exact fun _ hy => congrArg L (hra.factorsThrough hy)
  have hlower : D + stepRate μ f b < (∫ x, I x ∂μ) :=
    hlow.trans_eq (finite_shannon μ ha hg).symm
  refine ⟨n, L, hL, ?_, ?_, ae_positive_countable_fiber ha hg,
    ae_positive_countable_fiber h.meas hg⟩
  · exact (hI.sub hJ).congr (ae_of_all μ fun _ => neg_sub_neg _ _)
  · have hlt := lt_sub_iff_add_lt.mpr ((add_le_add_right hupper D).trans_lt hlower)
    rw [← integral_sub hI hJ] at hlt
    simpa only [I, J, neg_sub_neg] using hlt

end InvariantGraphs
