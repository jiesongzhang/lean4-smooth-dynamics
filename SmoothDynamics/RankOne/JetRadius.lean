/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.JetCut
public import SmoothDynamics.RankOne.JetDecay

/-!
# Contraction on the retained jet

The uniform estimate on scalar jets gives the same rate on the dual
column. The retained linear action inherits the radius bound.
-/

@[expose] public section

open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {V R B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : V ≃L[ℝ] V} {A : R ≃L[ℝ] R} {F : B ≃L[ℝ] B} {r c : ℝ}

/-- The radius bound holds even if the projection is oblique. -/
theorem SpectralSplit.radius_le (X : SpectralSplit T A F r) :
    gelfandRadius A.toContinuousLinearMap ≤ gelfandRadius T.toContinuousLinearMap := by
  refine gelfandRadius_le_of_norm_pow_le (‖X.p‖ * ‖X.i‖) (fun n ↦ ?_)
  have he : A.toContinuousLinearMap ^ n =
      X.p.comp ((T.toContinuousLinearMap ^ n).comp X.i) := by
    apply ContinuousLinearMap.ext
    intro x
    change (A.toContinuousLinearMap ^ n) x = X.p ((T.toContinuousLinearMap ^ n) (X.i x))
    rw [clm_pow_iterate A n x, clm_pow_iterate T n (X.i x), ← X.inclusion.iterate_right n x]
    exact (X.left _).symm
  rw [he]
  refine (X.p.opNorm_comp_le ((T.toContinuousLinearMap ^ n).comp X.i)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((T.toContinuousLinearMap ^ n).opNorm_comp_le X.i) (norm_nonneg X.p)).trans ?_
  exact le_of_eq ((mul_assoc ‖X.p‖ ‖T.toContinuousLinearMap ^ n‖ ‖X.i‖).symm.trans
    (mul_right_comm _ _ _))

namespace ScalarJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {f : E ≃ₜ E}

/-- Powers still act by duality, even though an arbitrary representative
of a scalar jet need not transform exactly under the original return. -/
theorem power_pairing (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm)
    (h0 : f 0 = 0) (n : ℕ) (v : Column E d) (q : Space E d) :
    ((representation d f hf hi h0).toContinuousLinearMap ^ n) v q =
      v ((action d hf h0 ^ n) q) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ (action d hf h0)]
    exact ih (action d hf h0 q)

/-- The full Taylor column has spectral radius at most any strict
contraction rate of the derivative at zero. -/
theorem radius_bound (d : ℕ) (hf : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm)
    (h0 : f 0 = 0) (hfc : ‖fderiv ℝ f 0‖ < c) (hc : c < 1) :
    gelfandRadius (representation d f hf hi h0).toContinuousLinearMap ≤ c := by
  have hc0 := (norm_nonneg (fderiv ℝ f 0)).trans hfc.le
  obtain ⟨C, hC, h⟩ := action_pow_bound d hf h0 hfc hc
  refine gelfandRadius_le_of_bound (C := C) hc0 (fun n ↦ ?_)
  have hCn := mul_nonneg hC (pow_nonneg hc0 n)
  refine ContinuousLinearMap.opNorm_le_bound _ hCn (fun v ↦ ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hCn (norm_nonneg v)) (fun q ↦ ?_)
  rw [power_pairing (d := d) (f := f) hf hi h0 n v q]
  exact (v.le_opNorm_of_le (h n q)).trans_eq
    ((mul_left_comm ‖v‖ (C * c ^ n) ‖q‖).trans (mul_assoc _ _ _).symm)

end ScalarJet

end SmoothDynamics.RankOne
