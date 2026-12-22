/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.TwoSpeed

/-!
# Conditional mass of a rectangle

Fix the slow itinerary up to time `n`, then reveal the full symbols successively.
At step `k` the conditional probability of the next symbol is evaluated at the
shifted center with a remaining slow horizon of `n - k`. The identity is
simultaneous in both horizons. No independence or uniform distortion is assumed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set
open SmoothDynamics.Subordinate SmoothDynamics.ConditionalPlaques

namespace SmoothDynamics.TwoSpeed

variable {X I J : Type*} (T : X ≃ X) (p : X → I) (b : I → J)

theorem rect_diag (x : X) (n : ℕ) :
    rect T p b x n n = ConditionalCylinder.atom T (past T p) x n := by
  ext y
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  change past T p (T^[n] y) = past T p (T^[n] x) at h
  exact funext fun j => congrArg b (congrFun h j)

theorem rect_succ (x : X) (k n : ℕ) :
    rect T p b x (k+1) n =
      {y | p (T (T^[k] y)) = p (T (T^[k] x))} ∩ rect T p b x k n := by
  ext y
  simp only [rect, mem_ofPred_eq, mem_inter_iff, Function.iterate_succ_apply']
  constructor
  · rintro ⟨he, hs⟩
    exact ⟨congrFun he 0, funext fun j => by simpa using congrFun he (j+1), hs⟩
  · rintro ⟨he, h, hs⟩
    refine ⟨funext ?_, hs⟩
    rintro (_ | j)
    · exact he
    · simpa using congrFun h j

theorem rect_anti (x : X) (n : ℕ) : Antitone (fun k => rect T p b x k n) :=
  antitone_nat_of_succ_le fun k => (rect_succ T p b x k n).le.trans inter_subset_right

variable [mX : MeasurableSpace X] [StandardBorelSpace X]
  [mI : MeasurableSpace I] [mJ : MeasurableSpace J] (μ : Measure X) [IsFiniteMeasure μ]

/-- The mass of a mixed cylinder conditional on the full past at time zero. -/
noncomputable def weight (x : X) (k n : ℕ) : ℝ :=
  (law μ (past T p) x).real (rect T p b x k n)

/-- The next full symbol conditional on the past and the finite slow window. -/
noncomputable def chance (n : ℕ) (x : X) : ℝ :=
  (law μ (window T p b n) x).real {y | p (T y) = p (T x)}

variable {T p b μ} [StandardBorelSpace I] [StandardBorelSpace J]

/-- A conditional chain rule along one row of the triangular array. -/
theorem ae_weight_succ (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) :
    ∀ᵐ x ∂μ, ∀ n k : ℕ, k ≤ n → weight T p b μ x (k+1) n =
      weight T p b μ x k n * chance T p b μ (n-k) (T^[k] x) := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ?_
  have hk := ht.iterate k
  have hw := measurable_window ht.measurable hi hp hb (n-k)
  have hle : pastAlg T p ≤ (winAlg T p b (n-k)).comap (T^[k]) := by
    refine le_trans ?_ (MeasurableSpace.comap_mono (past_le_win T p b (n-k)))
    rw [pastAlg, comap_comp]
    exact ConditionalCylinder.iterate_le (increasing T p) k
  unfold winAlg at hle
  rw [comap_comp] at hle
  filter_upwards [ConditionalTower.ae_real_inter_fiber (μ := μ) (a := past T p)
    (hw.comp hk.measurable) hle, ConditionalTransport.ae_map_law hk hw] with x hx hm hkn
  let S := {y | p (T y) = p (T (T^[k] x))}
  have hs : MeasurableSet S := (hp.comp ht.measurable) (measurableSet_singleton _)
  have h := hx (T^[k] ⁻¹' S) (hk.measurable hs)
  unfold weight chance
  rw [rect_succ, rect_eq T p b x hkn, ← hm, Measure.real, Measure.real,
    Measure.real, Measure.map_apply hk.measurable hs]
  exact h

/-- Telescoping information up to a variable cutoff. We need positivity only
for the last rectangle, since all earlier ones contain it. -/
theorem ae_log_weight (ht : MeasurePreserving T μ μ) (hi : Measurable T.symm)
    (hp : Measurable p) (hb : Measurable b) :
    ∀ᵐ x ∂μ, ∀ n k : ℕ, k ≤ n → 0 < weight T p b μ x n n →
      Real.log (weight T p b μ x k n) =
        Real.log (weight T p b μ x 0 n) -
          ∑ j ∈ Finset.range k, -Real.log (chance T p b μ (n-j) (T^[j] x)) := by
  filter_upwards [ae_weight_succ ht hi hp hb] with x hx n
  intro k hk hpos
  have pos (i : ℕ) (hi : i ≤ n) : 0 < weight T p b μ x i n :=
    hpos.trans_le (measureReal_mono (rect_anti T p b x n hi))
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' := Nat.le_of_succ_le hk
    have he := hx n k hk'
    have hprod := he ▸ (pos (k+1) hk)
    have hc : chance T p b μ (n-k) (T^[k] x) ≠ 0 :=
      right_ne_zero_of_mul hprod.ne'
    rw [he, Real.log_mul (pos k hk').ne' hc, ih hk', Finset.sum_range_succ,
      ← sub_sub, sub_neg_eq_add]

end SmoothDynamics.TwoSpeed
