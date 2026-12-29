import PesinBridge.GapSequence

/-!
# Exponential rescaling along the past

At time `-n` multiply the chart coordinates by `exp (σ n)`. The
derivative of each conjugated step is the old derivative evaluated
at the original point and multiplied by `exp (-σ)`. Thus both block
rates shift, even when the slow block originally had positive rate.
For nonnegative times we use the same one-step shift at unit input
scale to keep uniform estimates on the bi-infinite sequence.
-/

open scoped NNReal ContDiff
open RenormalisationCLT.Pesin.Maldonado

noncomputable section

namespace SmoothDynamics.Pesin.GapSequence

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def changeScale (g : E ≃ₜ E) (r s : ℝ) : E ≃ₜ E where
  toFun x := Real.exp s • g (Real.exp r • x)
  invFun y := Real.exp (-r) • g.symm (Real.exp (-s) • y)
  left_inv x := by
    simp only [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      Homeomorph.symm_apply_apply]
  right_inv y := by
    simp only [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
      Homeomorph.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem scaled_fderiv {g : E → E} (hg : ContDiff ℝ 1 g) (r s : ℝ) (x : E) :
    fderiv ℝ (fun p => Real.exp s • g (Real.exp r • p)) x =
      Real.exp (s + r) • fderiv ℝ g (Real.exp r • x) := by
  have h := (((hg.differentiable one_ne_zero (Real.exp r • x)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.exp r))).const_smul (Real.exp s)
  refine h.fderiv.trans ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, Real.exp_add]

private theorem scaled_error {g : E → E} {δ σ : ℝ} (hg : ContDiff ℝ 1 g)
    (hδ : 0 ≤ δ) (h : LipschitzWith δ.toNNReal (fun p => g p - fderiv ℝ g 0 p))
    {r s : ℝ} (hrs : s + r ≤ σ) :
    let f := fun p => Real.exp s • g (Real.exp r • p)
    LipschitzWith (Real.exp σ * δ).toNNReal (fun p => f p - fderiv ℝ f 0 p) := by
  dsimp only
  rw [scaled_fderiv hg, smul_zero]
  have he (p : E) : Real.exp s • g (Real.exp r • p) -
      (Real.exp (s + r) • fderiv ℝ g 0) p =
      Real.exp s • (g (Real.exp r • p) - fderiv ℝ g 0 (Real.exp r • p)) := by
    rw [smul_sub, map_smul, smul_smul, smul_apply, Real.exp_add]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [he, he, dist_smul₀]
  refine (mul_le_mul_of_nonneg_left (h.dist_le_mul _ _) (norm_nonneg _)).trans ?_
  rw [dist_smul₀, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.coe_toNNReal _ hδ, Real.coe_toNNReal _ (by positivity)]
  calc
    _ = Real.exp (s + r) * δ * dist x y := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hrs) hδ) dist_nonneg

end Scaling

variable {du ds : ℕ} {a b K δ σ : ℝ} (S : GapSequence du ds a b K δ)

private def scaledStep (σ : ℝ) (i : ℤ) : Coord du ds ≃ₜ Coord du ds :=
  changeScale (S.F i) (σ * min (i : ℝ) 0) (-σ - σ * min (i : ℝ) 0)

private theorem step_deriv (σ : ℝ) (i : ℤ) (p : Coord du ds) :
    fderiv ℝ (S.scaledStep σ i) p =
      Real.exp (-σ) • fderiv ℝ (S.F i) (Real.exp (σ * min (i : ℝ) 0) • p) := by
  have h := scaled_fderiv (S.smooth i)
    (σ * min (i : ℝ) 0) (-σ - σ * min (i : ℝ) 0) p
  rw [sub_add_cancel] at h
  exact h

private theorem inverse_deriv (σ : ℝ) (i : ℤ) (p : Coord du ds) :
    fderiv ℝ (S.scaledStep σ i).symm p =
      Real.exp σ • fderiv ℝ (S.F i).symm (Real.exp (-(-σ - σ * min (i : ℝ) 0)) • p) := by
  let r := σ * min (i : ℝ) 0
  have h := scaled_fderiv (S.inverse i) (-(-σ - r)) (-r) p
  rw [show -r + -(-σ - r) = σ by ring] at h
  exact h

/-- The spectral shift on the whole sequence. Both forward and inverse
nonlinear errors remain controlled. -/
def zoom (hσ : 0 ≤ σ) :
    GapSequence du ds (a - σ) (b - σ) (Real.exp σ * K) (Real.exp σ * δ) := by
  have hs := Real.exp_le_exp.mpr (neg_le_self hσ)
  have hd := S.δ_pos.le
  refine {
    F := S.scaledStep σ
    β := S.β
    β_pos := S.β_pos
    β_le := S.β_le
    K_one := one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr hσ) S.K_one
    δ_pos := mul_pos (Real.exp_pos _) S.δ_pos
    smooth := fun i => ContDiff.const_smul (Real.exp (-σ - σ * min (i : ℝ) 0))
      ((S.smooth i).comp (contDiff_id.const_smul (Real.exp (σ * min (i : ℝ) 0))))
    inverse := fun i => ContDiff.const_smul (Real.exp (-(σ * min (i : ℝ) 0)))
      ((S.inverse i).comp (contDiff_id.const_smul (Real.exp (-(-σ - σ * min (i : ℝ) 0)))))
    zero := fun i => ?_
    norm := fun i => ?_
    norm_inv := fun i => ?_
    fast := fun i u => ?_
    slow := fun i v => ?_
    lip := fun i => ?_
    lip_inv := fun i => ?_
    holder := fun i p q => ?_
  }
  · simp [scaledStep, changeScale, S.zero]
  · rw [step_deriv, smul_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul hs (S.norm i) (norm_nonneg _) (Real.exp_pos _).le
  · rw [inverse_deriv, smul_zero, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (S.norm_inv i) (Real.exp_pos _).le
  · obtain ⟨hz, hu⟩ := S.fast i u
    rw [step_deriv, smul_zero, smul_apply, Prod.smul_snd, hz, smul_zero,
      Prod.smul_fst, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ⟨rfl, ?_⟩
    rw [show a - σ = -σ + a by ring, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  · obtain ⟨hz, hv⟩ := S.slow i v
    rw [step_deriv, smul_zero, smul_apply, Prod.smul_fst, hz, smul_zero,
      Prod.smul_snd, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ⟨rfl, ?_⟩
    rw [show b - σ = -σ + b by ring, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
  · exact scaled_error (S.smooth i) hd (S.lip i) (r := σ * min (i : ℝ) 0)
      (s := -σ - σ * min (i : ℝ) 0) (by rw [sub_add_cancel]; exact neg_le_self hσ)
  · exact scaled_error (S.inverse i) hd (S.lip_inv i) (r := -(-σ - σ * min (i : ℝ) 0))
      (s := -(σ * min (i : ℝ) 0)) (by linarith)
  · rw [step_deriv, step_deriv]
    erw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (S.holder i _ _) (Real.exp_pos _).le).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
    have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hσ (min_le_right (i : ℝ) 0))
    exact mul_le_mul hs (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hh)
        S.β_pos.le) hd) (by positivity) (Real.exp_pos _).le

theorem zoom_apply (hσ : 0 ≤ σ) (i : ℤ) (z : Coord du ds) :
    (S.zoom hσ).F i z =
      Real.exp (-σ - σ * min (i : ℝ) 0) • S.F i (Real.exp (σ * min (i : ℝ) 0) • z) :=
  rfl

theorem zoom_symm_apply (hσ : 0 ≤ σ) (i : ℤ) (z : Coord du ds) :
    ((S.zoom hσ).F i).symm z = Real.exp (-(σ * min (i : ℝ) 0)) •
      (S.F i).symm (Real.exp (σ + σ * min (i : ℝ) 0) • z) := by
  rw [show σ + σ * min (i : ℝ) 0 = -(-σ - σ * min (i : ℝ) 0) by ring]
  rfl

theorem zoom_past_apply (hσ : 0 ≤ σ) (n : ℕ) (z : Coord du ds) :
    (S.zoom hσ).F (-((n + 1 : ℕ) : ℤ)) z =
      Real.exp (σ * n) • S.F (-((n + 1 : ℕ) : ℤ)) (Real.exp (-σ * ((n : ℝ) + 1)) • z) := by
  rw [zoom_apply]
  push_cast
  rw [min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    -((n : ℝ) + 1) ≤ 0), show -σ - σ * -((n : ℝ) + 1) = σ * n by ring,
    mul_neg, neg_mul]

theorem zoom_past_symm_apply (hσ : 0 ≤ σ) (n : ℕ) (z : Coord du ds) :
    ((S.zoom hσ).F (-((n + 1 : ℕ) : ℤ))).symm z =
      Real.exp (σ * ((n : ℝ) + 1)) •
        (S.F (-((n + 1 : ℕ) : ℤ))).symm (Real.exp (-σ * n) • z) := by
  rw [zoom_symm_apply]
  push_cast
  rw [min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    -((n : ℝ) + 1) ≤ 0), show σ + σ * -((n : ℝ) + 1) = -σ * n by ring,
    mul_neg, neg_neg]

@[simp] theorem zoom_beta (hσ : 0 ≤ σ) : (S.zoom hσ).β = S.β := rfl

/-- At any point the scalar in the chain rule is independent of time. -/
theorem fderiv_zoom (hσ : 0 ≤ σ) (i : ℤ) (p : Coord du ds) :
    fderiv ℝ ((S.zoom hσ).F i) p =
      Real.exp (-σ) • fderiv ℝ (S.F i) (Real.exp (σ * min (i : ℝ) 0) • p) :=
  S.step_deriv σ i p

theorem fderiv_zoom_symm (hσ : 0 ≤ σ) (i : ℤ) (p : Coord du ds) :
    fderiv ℝ ((S.zoom hσ).F i).symm p =
      Real.exp σ • fderiv ℝ (S.F i).symm (Real.exp (σ + σ * min (i : ℝ) 0) • p) := by
  rw [show σ + σ * min (i : ℝ) 0 = -(-σ - σ * min (i : ℝ) 0) by ring]
  exact S.inverse_deriv σ i p

/-- Commuting square between two consecutive scales on a backward orbit. -/
theorem zoom_past_symm_scaled (hσ : 0 ≤ σ) (n : ℕ) (p : Coord du ds) :
    ((S.zoom hσ).F (-((n + 1 : ℕ) : ℤ))).symm (Real.exp (σ * n) • p) =
      Real.exp (σ * ((n : ℝ) + 1)) • (S.F (-((n + 1 : ℕ) : ℤ))).symm p := by
  rw [zoom_past_symm_apply, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_smul]

end SmoothDynamics.Pesin.GapSequence
