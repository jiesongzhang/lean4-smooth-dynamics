/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.ConditionalPlaques
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Conditional laws for nested observations

Conditionally sampling a point given coarse information and then sampling again
given its finer information recovers the coarse conditional law. We prove equality
of the measures on a single conull set. For nested labels this yields a chain rule
for the mass of any event intersected with a finer fiber, including null fibers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace SmoothDynamics.ConditionalTower

open ConditionalPlaques

variable {X Y Z : Type*} {m n : MeasurableSpace X} [mX : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The conditional kernel reconstructs the measure restricted to any event
observable in the conditioning σ-algebra. -/
theorem comp_restrict_trim (hm : m ≤ mX) {s : Set X} (hs : MeasurableSet[m] s) :
    condExpKernel μ m ∘ₘ ((μ.trim hm).restrict s) = μ.restrict s := by
  have hd : @Measurable X (X × X) mX (m.prod mX) Function.diag :=
    (measurable_id'' hm).prod measurable_id
  ext t ht
  rw [Measure.bind_apply ht (condExpKernel μ m).aemeasurable,
    ← Measure.compProd_apply_prod hs ht, compProd_trim_condExpKernel hm,
    Measure.map_apply hd (hs.prod ht), Measure.restrict_apply ht, inter_comm]
  rfl

/-- The tower property as equality of conditional measures. This permits tests
that depend on the center, even when there are uncountably many possible tests. -/
theorem ae_bind_condExpKernel (hmn : m ≤ n) (hn : n ≤ mX) :
    ∀ᵐ x ∂μ, (condExpKernel μ m x).bind (condExpKernel μ n) = condExpKernel μ m x := by
  let K := (condExpKernel μ n).comap id (measurable_id'' hn)
  have hm := hmn.trans hn
  apply ae_of_ae_trim hm
  change ⇑(K ∘ₖ condExpKernel μ m) =ᵐ[μ.trim hm] ⇑(condExpKernel μ m)
  apply Kernel.ae_eq_of_compProd_eq
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht,
    ← Measure.bind_apply ht (K ∘ₖ condExpKernel μ m).aemeasurable,
    ← Measure.bind_apply ht (condExpKernel μ m).aemeasurable,
    ← Measure.comp_assoc, comp_restrict_trim hm hs]
  have hs' : MeasurableSet[n] s := hmn s hs
  rw [Measure.bind_apply ht K.aemeasurable]
  change (∫⁻ y in s, condExpKernel μ n y t ∂μ) = _
  rw [← lintegral_trim hn (measurable_condExpKernel ht), ← restrict_trim hn μ hs',
    ← Measure.bind_apply ht (condExpKernel μ n).aemeasurable, comp_restrict_trim hn hs']

/-- A conull condition holds almost surely in almost every conditional law. -/
theorem ae_ae_condExpKernel (hm : m ≤ mX) {p : X → Prop} (hp : ∀ᵐ y ∂μ, p y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂condExpKernel μ m x, p y := by
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_comp
  rw [condExpKernel_comp_trim hm]
  exact hp

variable [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z] {a : X → Y} {b : X → Z}

/-- The conditional law depends only on the observed label, pointwise. -/
theorem law_eq_of_label_eq {x y : X} (h : b x = b y) : law μ b x = law μ b y := by
  ext s hs
  exact (measurable_condExpKernel (μ := μ) (m := mZ.comap b) hs).factorsThrough h

variable [MeasurableEq Z]

/-- For almost every coarse center, restricting its law to *any* finer fiber
gives the mass of that fiber times its conditional law. No countability of the
set of labels or positivity of individual fiber masses is required. -/
theorem ae_restrict_fiber (hb : Measurable b) (h : mY.comap a ≤ mZ.comap b) :
    ∀ᵐ x ∂μ, ∀ z : X,
      (law μ a x).restrict {y | b y = b z} = law μ a x {y | b y = b z} • law μ b z := by
  have hsame := ae_ae_condExpKernel (h.trans hb.comap_le) (ae_same_label (μ := μ) hb)
  have hk := (condExpKernel μ (mZ.comap b)).measurable.mono hb.comap_le le_rfl
  filter_upwards [ae_bind_condExpKernel (μ := μ) h hb.comap_le, hsame] with x hx hsupp
  intro z
  let F := {y | b y = b z}
  have hF : MeasurableSet F := measurableSet_eq_fun hb measurable_const
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul]
  calc
    law μ a x (s ∩ F) = ∫⁻ y, law μ b y (s ∩ F) ∂law μ a x := by
      exact (congrArg (fun ν : Measure X => ν (s ∩ F)) hx.symm).trans
        (Measure.bind_apply (hs.inter hF) hk.aemeasurable)
    _ = ∫⁻ y, F.indicator (fun _ => law μ b z s) y ∂law μ a x := by
      apply lintegral_congr_ae
      filter_upwards [hsupp] with y hy
      by_cases hyF : y ∈ F
      · rw [indicator_of_mem hyF, ← law_eq_of_label_eq (μ := μ) (show b y = b z from hyF)]
        apply measure_congr
        filter_upwards [hy] with w hw
        exact and_iff_left (show w ∈ F from hw.trans hyF)
      · rw [indicator_of_notMem hyF, measure_eq_zero_iff_ae_notMem]
        filter_upwards [hy] with w hw
        exact fun hw' => hyF (hw.symm.trans hw'.2)
    _ = law μ a x F * law μ b z s := by
      rw [lintegral_indicator hF, setLIntegral_const, mul_comm]

/-- Chain rule for a measurable event and the finer atom through the center.
All events share the same conull set of centers. -/
theorem ae_inter_fiber (hb : Measurable b) (h : mY.comap a ≤ mZ.comap b) :
    ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
      law μ a x (s ∩ {y | b y = b x}) = law μ a x {y | b y = b x} * law μ b x s := by
  filter_upwards [ae_restrict_fiber (μ := μ) hb h] with x hx s hs
  rw [← Measure.restrict_apply hs, hx x, smul_apply, smul_eq_mul]

/-- Real-valued version of the conditional chain rule for entropy calculations. -/
theorem ae_real_inter_fiber (hb : Measurable b) (h : mY.comap a ≤ mZ.comap b) :
    ∀ᵐ x ∂μ, ∀ s : Set X, MeasurableSet s →
      (law μ a x).real (s ∩ {y | b y = b x}) =
        (law μ a x).real {y | b y = b x} * (law μ b x).real s := by
  filter_upwards [ae_inter_fiber (μ := μ) hb h] with x hx s hs
  rw [measureReal_def, hx s hs, ENNReal.toReal_mul]
  rfl

end SmoothDynamics.ConditionalTower
