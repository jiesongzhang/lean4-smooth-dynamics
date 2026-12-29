import TheoremBBridge.CLTangent
import TheoremBBridge.SlopeUnstableModel

/-!
# Global center curves in the eigenbasis

The line field is already given by the invariant line theorem. Its
normalization fixes the parameter on each center curve. The past bound
uses the same weight as the center-unstable graph construction.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {r : Fin 3 → ℝ} {δ γ : ℝ} {F : Coeff ≃ₜ Coeff} {p : Coeff → Coeff}

theorem chords_of_narrow (hF : ContDiff ℝ 1 F) (N : Narrow (fderiv ℝ F) r δ γ) :
    Chords F r δ := by
  intro v w i
  have hδ := N.error
  have hd (x : Coeff) (_ : x ∈ (univ : Set Coeff)) :
      ‖fderiv ℝ F x - Backward.diag r‖ ≤ δ :=
    ContinuousLinearMap.opNorm_le_bound _ hδ.le fun u => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      rw [Real.norm_eq_abs]
      exact N.rows x u j
  exact (coeff_le (F v - F w - Backward.diag r (v-w)) i).trans
    (convex_univ.norm_image_sub_le_of_norm_fderiv_le'
      (fun x _ => hF.differentiable one_ne_zero x) hd (mem_univ w) (mem_univ v))

theorem gap_of_narrow (N : Narrow (fderiv ℝ F) r δ γ) (hc : |r 1| = 1) :
    ∃ ρ K : ℝ, (|r 0|+1)/2 < ρ ∧ Gap r ρ δ K := by
  have hs : |r 0| + 3*δ < 1 := by linarith [N.gap 0 1 (by decide),N.small]
  have hu : 1 + 3*δ < |r 2| := by linarith [N.gap 1 2 (by decide),N.small]
  have hδ := N.error
  have hδ' : 3*δ < 1 := by linarith [abs_nonneg (r 0)]
  have hh : max ((|r 0|+1)/2) (1/(1+2*δ)) < 1-δ := by
    refine max_lt (by linarith) ((div_lt_iff₀ (by positivity)).mpr ?_)
    nlinarith
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hh
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hρ
  have hp : 0 < ρ := by linarith [abs_nonneg (r 0)]
  have hr : 0 < |r 2| := by linarith
  have hi : ρ⁻¹ < 1+2*δ := by
    rw [← one_div,div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ (by positivity)).mp h₂
  let K := max ((|r 0|+δ)/ρ) (max (ρ+δ) ((ρ⁻¹+δ)/|r 2|))
  have hK : K < 1 := max_lt ((div_lt_one hp).mpr (by linarith))
    (max_lt (by linarith) ((div_lt_one hr).mpr (by linarith)))
  refine ⟨ρ,K,h₁,hp,by linarith,hδ,le_max_of_le_left (by positivity),hK,hc,?_,?_,?_⟩
  · exact (div_le_iff₀ hp).mp (le_max_left _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  exact (div_le_iff₀ hr).mp (le_max_of_le_right (le_max_right _ _))

theorem center_curves (hF : ContDiff ℝ 1 F) (N : Narrow (fderiv ℝ F) r δ γ)
    (hc : |r 1| = 1) (P : Line F.toEquiv (fderiv ℝ F) 1 p) :
    ∃ g : Coeff → ℝ → Coeff, Continuous (fun q : Coeff × ℝ => g q.1 q.2) ∧
      (∀ x, g x 0 = x) ∧ (∀ x t, HasDerivAt (g x) (p (g x t)) t) ∧
      ∀ x t (n : ℕ), ((|r 0|+1)/2)^n * ‖F.symm^[n] (g x t) - F.symm^[n] x‖ ≤ |t| := by
  obtain ⟨ρ,K,hρ,G⟩ := gap_of_narrow N hc
  have H := chords_of_narrow hF N
  refine ⟨graph G H, graph_continuous G H, graph_zero G H, ?_, ?_⟩
  · intro x t
    rw [← tangent_eq G N P (graph G H x t)]
    exact graph_deriv G H hF x t _
  intro x t n
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρ.le n)
    (norm_nonneg _)).trans (graph_past G H x t n)

end
end LedrappierYoung.StrongArc.Cone.Center
