module

public import Billiards.Level

/-!
# Strictly positive curvature in the usual geometric sense

For a regular parametrization the inward normal component of acceleration
is strictly positive. Dividing it by the squared speed gives curvature.
We prove the identity by comparing the second derivative of the defining
function on the curve with its second derivative on the tangent line.
-/

@[expose] public section
noncomputable section
namespace Billiards.Rounding
open InnerProductSpace Optics
open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {γ : ℝ → E}

theorem chain_second (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ γ) (t : ℝ) :
    deriv (deriv (F ∘ γ)) t =
      fderiv ℝ (fderiv ℝ F) (γ t) (deriv γ t) (deriv γ t) +
      fderiv ℝ F (γ t) (deriv (deriv γ) t) := by
  have hd (u : ℝ) := (hg.differentiable (by simp) u).hasDerivAt
  have he : deriv (F ∘ γ) = fun u ↦ fderiv ℝ F (γ u) (deriv γ u) := by
    funext u
    exact ((hf.differentiable (by simp) (γ u)).hasFDerivAt.comp_hasDerivAt u (hd u)).deriv
  have hdf : ContDiff ℝ ∞ (fderiv ℝ F) := hf.fderiv_right le_rfl
  have hdg : ContDiff ℝ ∞ (deriv γ) := hg.deriv'
  have h₁ := (hdf.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have h₂ := (hdg.differentiable (by simp) t).hasDerivAt
  rw [he]
  exact (h₁.clm_apply h₂).deriv

theorem Positive.hessian (h : Positive F) (x : E) {v : E} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ F) x v v := by
  let a (t : ℝ) := x + t • v
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd : deriv a = fun _ ↦ v := by
    funext u
    have hh : HasDerivAt a v u := by
      simpa [a] using (((hasDerivAt_id' u).smul_const v).const_add x)
    exact hh.deriv
  have ht : 0 < deriv (deriv (F ∘ a)) 0 := h.second x v hv 0
  rw [chain_second h.smooth ha,hd] at ht
  simpa [a] using ht

theorem Positive.normal_acceleration [CompleteSpace E] (h : Positive F) (h₀ : F 0 < 1)
    (hg : ContDiff ℝ ∞ γ) (he : ∀ t, F (γ t) = 1) {t : ℝ} (ht : deriv γ t ≠ 0) :
    ⟪deriv (deriv γ) t,dir (gradient F (γ t))⟫_ℝ < 0 := by
  have hh := h.hessian (γ t) ht
  have hs := chain_second h.smooth hg t
  have hz : deriv (deriv (F ∘ γ)) t = 0 := by
    rw [show F ∘ γ = fun _ ↦ 1 from funext he]
    simp
  rw [hz] at hs
  rw [dir,real_inner_smul_right,real_inner_comm,inner_gradient_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (h.regular h₀ (he t)))) (by linarith)

def curvature (γ : ℝ → E) (N : E → E) (t : ℝ) :=
  -⟪deriv (deriv γ) t,N (γ t)⟫_ℝ / ‖deriv γ t‖^2

end Billiards.Rounding
