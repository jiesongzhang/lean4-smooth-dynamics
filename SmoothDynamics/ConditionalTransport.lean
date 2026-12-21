/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.ConditionalPlaques
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Pushforward of conditional measures

Conditioning on the pullback of a σ-algebra commutes with pushing forward by
a measure-preserving map. The exceptional set is independent of the test set,
so one may subsequently use balls and plaques depending on the center.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SmoothDynamics.ConditionalPlaques

namespace SmoothDynamics.ConditionalTransport

variable {X Y Z : Type*} {m : MeasurableSpace Y} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {T : X → Y}

/-- The conditional distribution of an observable given a label is obtained
by pushing the conditional law forward. This equality of measures upgrades
the fixed-test-set identity in mathlib using uniqueness of disintegration. -/
theorem ae_condDistrib_eq_map_law [Nonempty Y] {a : X → Z}
    (hT : Measurable T) (ha : Measurable a) :
    ∀ᵐ x ∂μ, condDistrib T a μ (a x) = Measure.map T (law μ a x) := by
  let κ := (condDistrib T a μ).comap a ha
  let η := ((condExpKernel μ (MeasurableSpace.comap a inferInstance)).map T).comap id
    (measurable_id'' ha.comap_le)
  have he : κ =ᵐ[μ] η := by
    apply Kernel.ae_eq_of_compProd_eq
    apply Measure.ext_prod
    intro s t hs ht
    rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
    exact lintegral_congr_ae (ae_restrict_of_ae
      (condDistrib_apply_ae_eq_condExpKernel_map hT ha ht))
  filter_upwards [he] with x hx
  simpa only [κ, η, Kernel.comap_apply, Kernel.map_apply _ hT, id_eq, law] using hx

/-- Conditional measures transform equivariantly for an arbitrary pulled-back
sub-σ-algebra. The map may be noninvertible and the measures need only be finite. -/
theorem ae_map_condExpKernel (hT : MeasurePreserving T μ ν)
    (hm : m ≤ mY) :
    ∀ᵐ x ∂μ, Measure.map T (condExpKernel μ (m.comap T) x) = condExpKernel ν m (T x) := by
  rcases isEmpty_or_nonempty Y with h | h
  · exact ae_of_all _ fun x => (h.false (T x)).elim
  have hν := hT.map_eq
  subst ν
  have hid : @Measurable Y Y mY m id := measurable_id'' hm
  have hcomp : @Measurable X Y mX m (id ∘ T) := hid.comp hT.measurable
  have hk := condDistrib_map (ν := μ) (mβ := m)
    (@Measurable.aemeasurable _ _ mY m id _ hid) measurable_id.aemeasurable
    hT.aemeasurable
  have hk' := @ae_of_ae_map _ _ mX m μ (id ∘ T)
    (@Measurable.aemeasurable _ _ mX m _ _ hcomp) _ hk
  have hpush := @ae_condDistrib_eq_map_law X Y Y mX mY _ _ m μ _ T _ _
    hT.measurable hcomp
  filter_upwards [hk', hpush] with x hx hy
  rw [condExpKernel_apply_eq_condDistrib (m := m), inf_of_le_left hm]
  exact hy.symm.trans hx.symm

/-- Conditioning on a pulled-back label and then projecting gives the
downstairs conditional law, simultaneously on all measurable sets. -/
theorem ae_map_law (hT : MeasurePreserving T μ ν) {a : Y → Z} (ha : Measurable a) :
    ∀ᵐ x ∂μ, Measure.map T (law μ (a ∘ T) x) = law ν a (T x) := by
  unfold law
  rw [← MeasurableSpace.comap_comp]
  exact ae_map_condExpKernel hT ha.comap_le

end SmoothDynamics.ConditionalTransport
