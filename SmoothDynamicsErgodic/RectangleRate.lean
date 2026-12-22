/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RectangleMass
import Mathlib.MeasureTheory.Function.FactorsThrough
public import SmoothDynamicsErgodic.Basic
public import SmoothDynamicsErgodic.FiltrationInfo
public import SmoothDynamicsErgodic.MovingMaker

/-!
# Conditional Shannon–McMillan theorem for two observation speeds

For a finite observation p with a slow factor b, condition on the past of p.
Observe the full process for k(n) steps and the slow process for n steps.
The decay rate is the full entropy minus the missing fraction of the fast
entropy. No independence, distortion estimates, or symbolic coding of the
underlying system are required.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open SmoothDynamics SmoothDynamics.Subordinate SmoothDynamics.ConditionalPlaques
open SmoothDynamics.TwoSpeed SmoothDynamics.ConditionalCylinder SmoothDynamics.GrowthTransport
open ErgodicTheory.Entropy ErgodicTheory.Krieger
open scoped Topology

namespace SmoothDynamicsErgodic

variable {X Y I J : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mY : MeasurableSpace Y] [StandardBorelSpace Y]
  [mI : MeasurableSpace I] [StandardBorelSpace I] [Fintype I]
  [mJ : MeasurableSpace J] [StandardBorelSpace J]
  {μ : Measure X} [IsProbabilityMeasure μ] {p : X → I} {b : I → J}

/-- Entropy of a finite observation given a σ-algebra. -/
noncomputable def cost (μ : Measure X) [IsProbabilityMeasure μ] (A : MeasurableSpace X)
    (hp : Measurable[mX] p) : ℝ := by
  let _ : MeasurableSpace X := mX
  exact condEntropy μ A (symbolPartition μ hp).cells

/-- When the next label is equivalent to adding a single finite symbol to the
current label, the decay exponent is the conditional entropy of that symbol. -/
theorem rate_of_symbol {T : X → X} {a : X → Y} (ht : Ergodic T μ)
    (ha : Measurable a) (hp : Measurable p)
    (he : (mY.comap a).comap T = mI.comap p ⊔ mY.comap a) :
    ∀ᵐ x ∂μ, HasRate (mass μ T a x) (-cost μ (mY.comap a) hp) := by
  have inc : mY.comap a ≤ (mY.comap a).comap T := by rw [he]; exact le_sup_right
  have hpair : mY.comap (a ∘ T) =
      MeasurableSpace.comap (fun x => (p x, a x)) inferInstance := by
    rw [← MeasurableSpace.comap_comp, he]
    exact (MeasurableSpace.comap_prodMk p a).symm
  have h₁ : Measurable[mY.comap (a ∘ T)] p := by
    rw [measurable_iff_comap_le, ← MeasurableSpace.comap_comp, he]
    exact le_sup_left
  have h₂ : Measurable[MeasurableSpace.comap (fun x => (p x, a x)) inferInstance]
      (a ∘ T) := measurable_iff_comap_le.mpr hpair.le
  have hm : ∀ᵐ x ∂μ, mass μ T a x 1 = (law μ a x).real {y | p y = p x} := by
    filter_upwards [ae_same_label (μ := μ) ha] with x hx
    apply measureReal_congr
    filter_upwards [hx] with y hy
    exact ⟨fun h => h₁.factorsThrough h, fun h => h₂.factorsThrough (Prod.ext h hy)⟩
  have hi : (fun x => -Real.log (mass μ T a x 1)) =ᵐ[μ]
      condInfoFun (𝒜 := mY.comap a) (symbolPartition μ hp) := by
    rw [← symbol_info hp]
    filter_upwards [hm] with x hx
    rw [hx]
  apply cylinder_rate_of_log ht ha inc
  · have hq := ae_all_iff.mpr fun i => ae_pos_on_set (μ := μ) ha.comap_le
      (hp (measurableSet_singleton i))
    filter_upwards [hm, hq] with x hx hxx
    rw [hx]
    exact ENNReal.toReal_pos (hxx (p x) rfl).ne' (measure_ne_top _ _)
  · exact integrable_neg_iff.mp ((integrable_condInfoFun ha.comap_le _).congr hi.symm)
  · have e := integral_congr_ae hi
    rw [integral_neg, integral_condInfoFun_eq_condEntropy ha.comap_le] at e
    exact neg_injective (by rw [neg_neg]; exact e)

variable {T : X ≃ X} {k : ℕ → ℕ} {θ : ℝ}

omit [StandardBorelSpace J] in
/-- A triangular prefix of the finite-window information recovers the
corresponding fraction of the fast conditional entropy. -/
theorem window_average (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (hk : ∀ n, k n ≤ n)
    (hθ : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n =>
      (∑ j ∈ Finset.range (k n), -Real.log (chance T p b μ (n-j) (T^[j] x))) / (n : ℝ))
      atTop (𝓝 (θ * cost μ (fastAlg T p b) (hp.comp ht.measurable))) := by
  have hw (n : ℕ) : winAlg T p b n ≤ mX :=
    (measurable_window ht.measurable hi hp hb n).comap_le
  have hf : fastAlg T p b ≤ mX := (measurable_fast ht.measurable hi hp hb).comap_le
  obtain ⟨hl, g, hg, hg'⟩ := filtration_info (μ := μ) (hp.comp ht.measurable)
    (winAlg T p b) (win_mono T p b) hw
  rw [iSup_win T p b hb] at hl
  have hL : ∀ᵐ x ∂μ, Tendsto (fun n => -Real.log (chance T p b μ n x)) atTop
      (𝓝 (condInfoFun (𝒜 := fastAlg T p b) (symbolPartition μ (hp.comp ht.measurable)) x)) := by
    rw [← symbol_info (hp.comp ht.measurable)]
    exact hl
  have H := moving_maker ht
    (fun n => show Measurable (fun x => -Real.log (chance T p b μ n x)) by
      change Measurable (fun x => -Real.log
        ((condExpKernel μ (winAlg T p b n) x).real {y | (p ∘ T) y = (p ∘ T) x}))
      rw [symbol_info (hp.comp ht.measurable)]
      exact measurable_condInfoFun (hw n) _)
    (integrable_condInfoFun hf _) hg hg' hL hk hθ
  rw [integral_condInfoFun_eq_condEntropy hf] at H
  exact H

/-- **Two-speed conditional entropy theorem.** The full symbol is observed
for a fraction θ of the time. The slow symbol is always observed. -/
theorem rectangle_rate (ht : Ergodic T μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (hk : ∀ n, k n ≤ n)
    (hθ : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 θ)) :
    ∀ᵐ x ∂μ, HasRate (fun n => weight T p b μ x (k n) n)
      (-(cost μ (pastAlg T p) (hp.comp ht.measurable) -
        (1 - θ) * cost μ (fastAlg T p b) (hp.comp ht.measurable))) := by
  have hfull := rate_of_symbol ht (measurable_past hi hp) (hp.comp ht.measurable)
    (refinement T p)
  have hid : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (Nat.cast_pos.mpr hn).ne').symm
  filter_upwards [hfull, ae_log_weight ht.toMeasurePreserving hi hp hb,
    window_average ht hi hp hb (k := id) (fun _ => le_rfl) hid,
    window_average ht hi hp hb hk hθ] with x hrate hlog ha hd
  have he (n : ℕ) : weight T p b μ x n n = mass μ T (past T p) x n := by
    rw [weight, rect_diag]; rfl
  refine ⟨?_, ?_⟩
  · filter_upwards [hrate.1] with n hn
    rw [← he] at hn
    exact hn.trans_le (measureReal_mono (rect_anti T p b x n (hk n)))
  · rw [show ∀ a d : ℝ, -(a - (1-θ)*d) = -a + 1*d - θ*d by intros; ring]
    apply ((hrate.tendsto_log_div.add ha).sub hd).congr'
    filter_upwards [hrate.1] with n hn
    rw [← he] at hn ⊢
    rw [hlog n n le_rfl hn, hlog n (k n) (hk n) hn, id_eq, div_eq_inv_mul]
    ring

end SmoothDynamicsErgodic
