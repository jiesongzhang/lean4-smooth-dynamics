import TheoremBBridge.SlopeUnstableGraph

/-!
# Continuous tangent field of the backward graph

Differentiability at zero is enough. The recentering identity then gives
the derivative at every other point. The estimates on the tangent
sequence give a continuous line field and the one-step invariance law.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {B : ℕ → Coeff → Coeff} {ρ a K s t : ℝ}

variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ a K) (hF : ContDiff ℝ 1 F)

def linear (F : Coeff ≃ₜ Coeff) (x : Coeff) (n : ℕ) (v : Coeff) :=
  fderiv ℝ F (F.symm^[n+1] x) v

set_option maxHeartbeats 600000
include H hF

theorem expansion_zero (x : Coeff) (n : ℕ) :
    HasFDerivAt (expansion F ρ x n) (fderiv ℝ F (F.symm^[n+1] x)) 0 := by
  let p := F.symm^[n+1] x
  let d := ρ^(n+1)
  have hd : d ≠ 0 := (pow_pos (rho_pos H) _).ne'
  have hg : HasFDerivAt (fun v : Coeff => p + d⁻¹ • v)
      (d⁻¹ • ContinuousLinearMap.id ℝ Coeff) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : Coeff)).const_smul d⁻¹).const_add p
  have hh : HasFDerivAt F (fderiv ℝ F p) (p + d⁻¹ • (0 : Coeff)) := by
    simpa using (hF.differentiable one_ne_zero p).hasFDerivAt
  have he := (((hh.comp (0 : Coeff) (f := fun v : Coeff => p + d⁻¹ • v) hg).sub_const (F p)).const_smul d)
  have hEq : d • (fderiv ℝ F p).comp (d⁻¹ • ContinuousLinearMap.id ℝ Coeff) = fderiv ℝ F p := by
    ext v
    simp [smul_inv_smul₀ hd]
  rw [hEq] at he
  have hh' : expansion F ρ x n = fun v => d • (F (p + d⁻¹ • v) - F p) := by
    funext v
    simp only [expansion,sec,diff,inv_inv,sub_sub_sub_cancel_right]
    rfl
  rw [hh']
  exact he

theorem derivative_tower (x : Coeff) :
    ∀ n, DifferentiableAt ℝ (expansion F ρ x n) (base (expansion_bounds H x) 0 n) := by
  intro n
  have hh : base (expansion_bounds H x) 0 n = 0 := by rw [base,orbit_zero]; rfl
  rw [hh]
  exact (expansion_zero H hF _ _).differentiableAt

theorem tangent_eq (x : Coeff) :
    tangent (expansion F ρ x) (base (expansion_bounds H x) 0) = linear F x := by
  funext n v
  have hh : base (expansion_bounds H x) 0 n = 0 := by rw [base,orbit_zero]; rfl
  rw [tangent,hh,(expansion_zero H hF x n).fderiv]
  rfl

theorem linear_bounds (x : Coeff) : Bounds (linear F x) ρ a K := by
  rw [← tangent_eq H hF x]
  exact tangent_bounds (expansion_bounds H x) _ (derivative_tower H hF x)

def field (H : Bounds (diff F) ρ a K) (hF : ContDiff ℝ 1 F) (x : Coeff) :=
  orbit (linear_bounds H hF x) 1 0

theorem field_height (x : Coeff) : field H hF x 2 = 1 := orbit_height _ _

theorem field_norm (x : Coeff) : ‖field H hF x‖ = 1 := by
  apply le_antisymm
  · exact (orbit_norm (linear_bounds H hF x) 1 0).trans_eq abs_one
  simpa only [field_height,abs_one] using coeff_le (field H hF x) 2

theorem cont_field : Continuous (field H hF) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply orbit_tendsto (linear_bounds H hF) _ _ tendsto_const_nhds
  intro n v
  have hc := hF.continuous_fderiv one_ne_zero
  have hc' : Continuous (fun y => linear F y n v) :=
    (hc.comp (F.symm.continuous.iterate (n+1))).clm_apply (continuous_const (y := v))
  exact hc'.continuousAt

theorem graph_at_zero (x : Coeff) : HasDerivAt (graph H x) (field H hF x) 0 := by
  have h := orbit_deriv (expansion_bounds H x) 0 (derivative_tower H hF x) 0
  have hu : orbit (tangent_bounds (expansion_bounds H x) _ (derivative_tower H hF x)) 1 =
      orbit (linear_bounds H hF x) 1 := by
    congr 1
    exact tangent_eq H hF x
  rw [hu] at h
  exact h.const_add x

theorem graph_deriv (x : Coeff) (s : ℝ) :
    HasDerivAt (graph H x) (field H hF (graph H x s)) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (graph_at_zero H hF (graph H x s)).tendsto_slope_zero.congr
  intro t
  rw [zero_add,graph_zero,graph_recenter]

theorem graph_C1 (x : Coeff) : ContDiff ℝ 1 (graph H x) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (graph_deriv H hF x s).differentiableAt,?_⟩
  have he : deriv (graph H x) = field H hF ∘ graph H x :=
    funext fun s => (graph_deriv H hF x s).deriv
  rw [he]
  exact (cont_field H hF).comp (show Continuous (graph H x) from
    continuous_iff_continuousAt.mpr fun s => (graph_deriv H hF x s).continuousAt)

end
end LedrappierYoung.StrongArc.Cone.Backward
