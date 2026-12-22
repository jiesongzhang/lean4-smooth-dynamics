/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.Subordinate
public import SmoothDynamics.ConditionalCylinder
public import SmoothDynamics.EntropyDimension

/-!
# Past partitions with two observation speeds

For a full observation `p` and a factor `b` of the alphabet, the fast plaque
fixes the full past and the entire slow itinerary. A rectangle fixes the
full past up to time `k` and the slow past up to time `n`. These definitions
do not put a probability distribution on the alphabet.
-/

@[expose] public section

open MeasureTheory MeasurableSpace Filter Set Metric
open SmoothDynamics.Subordinate SmoothDynamics.GrowthTransport

namespace SmoothDynamics.TwoSpeed

variable {X I J : Type*} (T : X ≃ X) (p : X → I) (b : I → J)

/-- The information available if the slow process is known until time `n`. -/
def window (n : ℕ) (x : X) : (ℕ → I) × (ℕ → J) :=
  (past T p x, past T (b ∘ p) (T^[n] x))

/-- The increasing limit of the windows, identifying a fast plaque. -/
def fast (x : X) : (ℕ → I) × (ℕ → J) :=
  (past T p x, fun n => b (p (T^[n] x)))

/-- A mixed cylinder through `x` with horizons `k` and `n`. -/
def rect (x : X) (k n : ℕ) : Set X :=
  {y | past T p (T^[k] y) = past T p (T^[k] x) ∧
    past T (b ∘ p) (T^[n] y) = past T (b ∘ p) (T^[n] x)}

/-- A pair of metric inclusions, with no measure bounds. -/
def Fits [MetricSpace X] {Y : Type*} (a : X → Y) (x : X) (D : ℕ → Set X) (χ : ℝ) : Prop :=
  ∃ r s : ℕ → ℝ, HasRate r (-χ) ∧ HasRate s (-χ) ∧
    ∀ᶠ n in atTop, r n ≤ s n ∧ ball x (r n) ∩ {y | a y = a x} ⊆ D n ∧
      D n ∩ {y | a y = a x} ⊆ ball x (s n)

theorem rect_eq (x : X) {k n : ℕ} (hk : k ≤ n) :
    rect T p b x k n =
      {y | window T p b (n-k) (T^[k] y) = window T p b (n-k) (T^[k] x)} := by
  ext y
  simp only [rect, window, mem_ofPred_eq, Prod.mk.injEq, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hk]

variable [mI : MeasurableSpace I] [mJ : MeasurableSpace J]

/-- The σ-algebra of the mixed observation, before looking at fast symbols. -/
abbrev winAlg (n : ℕ) := MeasurableSpace.comap (window T p b n) inferInstance

/-- The σ-algebra of the fast plaque. -/
abbrev fastAlg := MeasurableSpace.comap (fast T p b) inferInstance

theorem winAlg_eq (n : ℕ) :
    winAlg T p b n = pastAlg T p ⊔ (pastAlg T (b ∘ p)).comap (T^[n]) := by
  unfold winAlg window pastAlg
  rw [comap_comp]
  exact comap_prodMk _ _

theorem past_le_win (n : ℕ) : pastAlg T p ≤ winAlg T p b n := by
  rw [winAlg_eq]
  exact le_sup_left

theorem past_factor (hb : Measurable b) : pastAlg T (b ∘ p) ≤ pastAlg T p := by
  have hm : Measurable (fun s : ℕ → I => fun j => b (s j)) :=
    measurable_pi_iff.mpr fun j => hb.comp (measurable_pi_apply _)
  exact (hm.comp (measurable_iff_comap_le.mpr (le_refl (pastAlg T p)) :
    Measurable[pastAlg T p] (past T p))).comap_le

theorem win_zero (hb : Measurable b) : winAlg T p b 0 = pastAlg T p := by
  rw [winAlg_eq, Function.iterate_zero, MeasurableSpace.comap_id,
    sup_eq_left.mpr (past_factor T p b hb)]

theorem win_mono : Monotone (winAlg T p b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [winAlg_eq, winAlg_eq, Function.iterate_succ', ← comap_comp]
  exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (increasing T (b ∘ p)))

/-- The next full symbol advances the past and reduces the remaining slow
horizon by one. This identity drives the conditional chain rule. -/
theorem win_step (n : ℕ) :
    (winAlg T p b n).comap T = mI.comap (p ∘ T) ⊔ winAlg T p b (n+1) := by
  rw [winAlg_eq, winAlg_eq, MeasurableSpace.comap_sup,
    refinement, comap_comp, Function.iterate_succ,
    sup_assoc]

theorem fast_eq : fastAlg T p b = pastAlg T p ⊔
    ⨆ n : ℕ, mJ.comap (fun x => b (p (T^[n] x))) := by
  unfold fastAlg fast
  rw [show (inferInstance : MeasurableSpace ((ℕ → I) × (ℕ → J))) =
    MeasurableSpace.prod inferInstance inferInstance from rfl, comap_prodMk]
  exact congrArg (pastAlg T p ⊔ ·) (comap_process_pi (fun n x => b (p (T^[n] x))))

theorem past_le_fast : pastAlg T p ≤ fastAlg T p b := by
  rw [fast_eq]
  exact le_sup_left

theorem fast_step (hb : Measurable b) :
    (fastAlg T p b).comap T = mI.comap (p ∘ T) ⊔ fastAlg T p b := by
  rw [fast_eq, MeasurableSpace.comap_sup, refinement, MeasurableSpace.comap_iSup, sup_assoc]
  congr 1
  simp only [comap_comp, Function.comp_def, ← Function.iterate_succ_apply]
  conv_rhs => rw [← sup_iSup_nat_succ, ← sup_assoc]
  have h0 : mJ.comap (fun x => b (p (T^[0] x))) ≤ pastAlg T p :=
    (hb.comp ((measurable_pi_apply 0).comp (measurable_iff_comap_le.mpr
      (le_refl (pastAlg T p)) : Measurable[pastAlg T p] (past T p)))).comap_le
  rw [sup_eq_left.mpr h0]

theorem iSup_win (hb : Measurable b) : (⨆ n, winAlg T p b n) = fastAlg T p b := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    induction n with
    | zero => rw [win_zero T p b hb]; exact past_le_fast T p b
    | succ n ih =>
      rw [winAlg_eq, Function.iterate_succ', ← comap_comp, refinement, MeasurableSpace.comap_sup,
        comap_comp, Function.comp_assoc, ← Function.iterate_succ']
      rw [winAlg_eq] at ih
      refine sup_le (past_le_fast T p b) (sup_le ?_ (le_sup_right.trans ih))
      rw [fast_eq]
      exact le_sup_of_le_right (le_iSup (fun k => mJ.comap (fun x => b (p (T^[k] x)))) (n+1))
  · rw [fast_eq]
    refine sup_le ((past_le_win T p b 0).trans (le_iSup _ 0))
      (iSup_le fun n => le_iSup_of_le n ?_)
    rw [winAlg_eq]
    refine le_sup_of_le_right ?_
    have h : mJ.comap (b ∘ p) ≤ pastAlg T (b ∘ p) :=
      ((measurable_pi_apply 0).comp (measurable_iff_comap_le.mpr
      (le_refl (pastAlg T (b ∘ p))) : Measurable[pastAlg T (b ∘ p)] (past T (b ∘ p)))).comap_le
    have he := MeasurableSpace.comap_mono (g := T^[n]) h
    rw [comap_comp] at he
    exact he

variable [MeasurableSpace X] {T p b}

theorem measurable_window (ht : Measurable T) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) (n : ℕ) : Measurable (window T p b n) :=
  (measurable_past hi hp).prodMk ((measurable_past hi (hb.comp hp)).comp (ht.iterate n))

theorem measurable_fast (ht : Measurable T) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) : Measurable (fast T p b) :=
  (measurable_past hi hp).prodMk
    (measurable_pi_iff.mpr fun n => (hb.comp hp).comp (ht.iterate n))

end SmoothDynamics.TwoSpeed
