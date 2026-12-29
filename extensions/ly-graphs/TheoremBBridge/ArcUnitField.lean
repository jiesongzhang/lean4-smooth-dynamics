import TheoremBBridge.CLFlat

/-!
# A continuous unit representative of the center direction

Normalize the velocity of the circle action at signed time zero.
This supplies a representative for computing the arclength oscillation.
-/

open Manifold Bundle
open scoped ContDiff
open LedrappierYoung.StrongArc

namespace LedrappierYoung.Vertical

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,E)

variable {M W : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : SmoothFrame 3 M W} {C : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {f : M ≃ M} {a : ℝ} {u : M → ℝ → M}

theorem CenterCircles.continuous_unit (H : CenterCircles Q f C a u) :
    ∃ v : M → W, Continuous v ∧ ∀ x, ‖v x‖ = 1 ∧ Q.q x (v x) ∈ C x := by
  let w (x : M) := DiskContraction.vel Q (u x) 0
  have hc : Continuous w := H.first.comp (continuous_id.prodMk continuous_const)
  have hp (x : M) : 0 < ‖w x‖ := norm_pos_iff.mpr (H.regular x 0)
  refine ⟨fun x => ‖w x‖⁻¹ • w x, (hc.norm.inv₀ (fun x => (hp x).ne')).smul hc, ?_⟩
  intro x
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (hp x),inv_mul_cancel₀ (hp x).ne']
  have ht : Q.q (u x 0) (w x) ∈ C (u x 0) := by
    unfold w DiskContraction.vel
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact H.tangent x 0
  rw [H.origin] at ht
  rw [map_smul]
  exact (C x).smul_mem _ ht

end LedrappierYoung.Vertical
