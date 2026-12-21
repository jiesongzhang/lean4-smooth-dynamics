/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.QuotientFlags
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Projecting two-sided growth rates

The sequences here are norms along one orbit. Their underlying vectors may live
in different fibers at different times. For a nonzero vector, eventual positivity
prevents the real logarithm at zero from producing a spurious exponent.

At a regular point, the growth rates of a nonzero vector in forward and backward
time are the largest active exponent and the negative of the smallest one. These
extremal rates characterize membership in a single exponent space. A tempered
bound for the projection in both directions suffices to transport the splitting.
-/

@[expose] public section

open Filter
open scoped Topology

namespace SmoothDynamics.GrowthTransport

/-- An eventually positive scalar sequence has logarithmic growth rate `a`. -/
def HasRate (u : ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < u n) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (u n)) atTop (𝓝 a)

variable {u v c : ℕ → ℝ} {a b d : ℝ}

theorem hasRate_const (ha : 0 < a) : HasRate (fun _ ↦ a) 0 := by
  refine ⟨Eventually.of_forall fun _ ↦ ha, ?_⟩
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (Real.log a)

/-- A subexponential multiplicative loss costs no exponential growth. -/
theorem HasRate.le_of_tempered (hv : HasRate v b) (hu : HasRate u a)
    (hc : HasRate c 0) (h : ∀ᶠ n in atTop, v n ≤ c n * u n) : b ≤ a := by
  have hlim := hc.2.add hu.2
  rw [zero_add] at hlim
  apply le_of_tendsto_of_tendsto hv.2 hlim
  filter_upwards [hv.1, hu.1, hc.1, h] with n hvn hun hcn hn
  rw [← mul_add, ← Real.log_mul hcn.ne' hun.ne']
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hvn hn) (by positivity)

/-- Domination by a fixed constant is a special case. -/
theorem HasRate.le_of_bounded (hv : HasRate v b) (hu : HasRate u a)
    (hd : 0 < d) (h : ∀ᶠ n in atTop, v n ≤ d * u n) : b ≤ a :=
  hv.le_of_tempered hu (hasRate_const hd) h

variable {E B : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
  {U : ℝ → Submodule ℝ E} {V : ℝ → Submodule ℝ B}
  {p : E →ₗ[ℝ] B}
  {upF upB : E → ℕ → ℝ} {baseF baseB : B → ℕ → ℝ}

/-- A bound after projection with a subexponential factor. The factor may
depend on the vector and the time direction. -/
def TemperedOver (v u : ℕ → ℝ) : Prop :=
  ∃ c, HasRate c 0 ∧ ∀ᶠ n in atTop, v n ≤ c n * u n

/-- Pure source rates and the extremal-rate test on the target give surjectivity
at every exponent, including exponents not present on one side. The proof uses
both directions and requires no projection lower bound. -/
theorem map_eq_of_growth (hp : Function.Surjective p) (hU : iSup U = ⊤)
    (hV : iSupIndep V)
    (hu : ∀ i, ∀ x ∈ U i, x ≠ 0 → HasRate (upF x) i ∧ HasRate (upB x) (-i))
    (hv : ∀ y, y ≠ 0 → ∃ r s, HasRate (baseF y) r ∧ HasRate (baseB y) s ∧
      ∀ i, r ≤ i → s ≤ -i → y ∈ V i)
    (hbound : ∀ x, p x ≠ 0 →
      TemperedOver (baseF (p x)) (upF x) ∧ TemperedOver (baseB (p x)) (upB x)) :
    ∀ i, (U i).map p = V i := by
  apply QuotientFlags.map_eq_of_le hp hU hV
  rintro i _ ⟨x, hx, rfl⟩
  by_cases hz : p x = 0
  · rw [hz]
    exact (V i).zero_mem
  have hx0 : x ≠ 0 := fun he ↦ hz (he ▸ p.map_zero)
  obtain ⟨hf, hb⟩ := hu i x hx hx0
  obtain ⟨r, s, hrf, hsb, htest⟩ := hv (p x) hz
  obtain ⟨⟨_, hcf, hpf⟩, _, hcb, hpb⟩ := hbound x hz
  exact htest i (hrf.le_of_tempered hf hcf hpf) (hsb.le_of_tempered hb hcb hpb)

end SmoothDynamics.GrowthTransport
