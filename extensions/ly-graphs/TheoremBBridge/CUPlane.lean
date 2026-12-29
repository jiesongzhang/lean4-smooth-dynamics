import TheoremBBridge.CUField
import TheoremBBridge.SlopeUnstableModel
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Center-unstable surfaces without a coherence hypothesis

The graph obtained from weighted backward orbits is 1-Lipschitz. Its
directional derivatives are the zeroth components of the bounded
linearized orbits. They give a continuous linear map at each point, so
the finite-dimensional Lipschitz criterion gives a Fréchet derivative
everywhere. Projection onto the two free coordinates is a left inverse
after subtracting the base point. In particular the graph is immersed.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (Seq diff expansion linear diag)

variable {r : Fin 3 → ℝ} {ρ K : ℝ}
variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ r K) (hF : ContDiff ℝ 1 F)

set_option maxHeartbeats 800000

section

include H hF

theorem graph_line (x : Coeff) (s v : ℝ × ℝ) :
    HasLineDerivAt ℝ (graph H x) (field H hF (graph H x s) v) s v := by
  rw [hasLineDerivAt_iff_tendsto_slope_zero,field_apply]
  let y := graph H x s
  have hd := orbit_tendsto (choose_bound (expansion_bounds H y)) (linear_bounds H hF y)
    (secants_linear H hF y) (tendsto_const_nhds (x := v)) 0
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [graph_recenter]
  change orbit (choose_bound (expansion_bounds H y) t) v 0 =
    t⁻¹ • (graph H y (t • v) - y)
  rw [← orbit_slope _ _ (show t ≠ 0 from ht),graph,add_sub_cancel_left]
  rfl

theorem graph_deriv (x : Coeff) (s : ℝ × ℝ) :
    HasFDerivAt (graph H x) (field H hF (graph H x s)) s := by
  have hl : LipschitzWith 1 (graph H x) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using graph_lip H x p q
  exact hl.hasFDerivAt_of_hasLineDerivAt_of_closure (s := univ) (by simp)
    (fun v _ => graph_line H hF x s v)

theorem graph_C1 (x : Coeff) : ContDiff ℝ 1 (graph H x) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun s => (graph_deriv H hF x s).differentiableAt,?_⟩
  have he : fderiv ℝ (graph H x) = field H hF ∘ graph H x :=
    funext fun s => (graph_deriv H hF x s).fderiv
  rw [he]
  exact (field_continuous H hF).comp (show Continuous (graph H x) from
    continuous_iff_continuousAt.mpr fun s => (graph_deriv H hF x s).continuousAt)

theorem graph_immersion (x : Coeff) (s : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (graph H x) s) := by
  rw [(graph_deriv H hF x s).fderiv]
  exact Function.LeftInverse.injective (g := axes) (field_axes H hF _)

end

/-- The midpoint weight fits both gaps since the row error is less than
a third of the separation of any pair of consecutive moduli. -/
theorem bounds_of_narrow (F : Coeff ≃ₜ Coeff) (hF : ContDiff ℝ 1 F)
    {r : Fin 3 → ℝ} {δ γ : ℝ} (H : Narrow (fderiv ℝ F) r δ γ)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) :
    ∃ K : ℝ, Bounds (diff F) ((|r 0|+1)/2) r K := by
  let ρ := (|r 0|+1)/2
  have hδ := H.error
  have hg := H.gap 0 1 (by decide)
  have hp : |r 0|+δ < ρ := by unfold ρ; linarith [H.small]
  have hρ : 0 < ρ := by unfold ρ; positivity
  let K := max ((|r 0|+δ)/ρ) (ρ+δ)
  have h0 : 0 < K := lt_max_of_lt_left (by positivity)
  have herr : 3 * δ ≤ 1 - |r 0| := by linarith only [H.small,hg,hc]
  have h1 : K < 1 := max_lt ((div_lt_one hρ).mpr hp) (by unfold ρ; linarith only [herr,hs])
  have hlt : |r 0|+δ ≤ K*ρ := (div_le_iff₀ hρ).mp (le_max_left _ _)
  have hgt (i : Fin 3) (hi : i ≠ 0) : ρ+δ ≤ K*|r i| := by
    have he : 1 ≤ |r i| := by
      fin_cases i
      · contradiction
      · exact hc.ge
      · exact hf.le
    exact (show ρ + δ ≤ K from le_max_right _ _).trans (le_mul_of_one_le_right h0.le he)
  have hb (v w : Coeff) (i : Fin 3) :
      |F v i - F w i - r i * (v i - w i)| ≤ δ * ‖v-w‖ := by
    have hd (x : Coeff) (_ : x ∈ (univ : Set Coeff)) :
        ‖fderiv ℝ F x - diag r‖ ≤ δ :=
      ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v => by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
        rw [Real.norm_eq_abs]
        exact H.rows x v j
    exact (coeff_le (F v - F w - diag r (v-w)) i).trans
      (convex_univ.norm_image_sub_le_of_norm_fderiv_le'
        (fun x _ => hF.differentiable one_ne_zero x) hd (mem_univ w) (mem_univ v))
  refine ⟨K,hρ,fun i hi => ?_,h0.le,h1,by simp [diff],?_,?_⟩
  · exact (le_add_of_nonneg_right hδ.le).trans (hgt i hi)
  · intro n v w
    simp only [diff,Pi.sub_apply,sub_sub_sub_cancel_right]
    have hi : |v 0 - w 0| ≤ ‖v-w‖ := coeff_le (v-w) 0
    have he : |r 0 * (v 0 - w 0)| ≤ |r 0| * ‖v-w‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    have h := abs_add_le (F v 0 - F w 0 - r 0 * (v 0-w 0)) (r 0 * (v 0-w 0))
    rw [sub_add_cancel] at h
    refine (h.trans (add_le_add (hb v w 0) he)).trans ?_
    rw [← add_mul,add_comm δ]
    exact mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
  intro n v w i hi
  rw [sub_sub_sub_comm,← mul_sub]
  simp only [diff,Pi.sub_apply,sub_sub_sub_cancel_right]
  exact (hb v w i).trans (mul_le_mul_of_nonneg_right
    (by change δ ≤ K * |r i| - ρ; linarith [hgt i hi]) (norm_nonneg _))

/-- The weighted backward class of each point of the covering space is
an immersed two-plane. Its parametrization is given by the center and
fast coordinate differences, with no choice of local section. -/
theorem exists_plane (F : Coeff ≃ₜ Coeff) (hF : ContDiff ℝ 1 F)
    {r : Fin 3 → ℝ} {δ γ : ℝ} (H : Narrow (fderiv ℝ F) r δ γ)
    (hs : |r 0| < 1) (hc : |r 1| = 1) (hf : 1 < |r 2|) (x : Coeff) :
    ∃ G : ℝ × ℝ → Coeff, G 0 = x ∧ ContDiff ℝ 1 G ∧ Function.Injective (fderiv ℝ G 0) ∧
      (∀ p, ∃ C : ℝ, ∀ n : ℕ, ((|r 0|+1)/2)^n * ‖F.symm^[n] (G p) - F.symm^[n] x‖ ≤ C) ∧
      (∀ y : Coeff, (∃ C : ℝ, ∀ n : ℕ,
        ((|r 0|+1)/2)^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ C) →
          G (y 1 - x 1, y 2 - x 2) = y) := by
  obtain ⟨K,P⟩ := bounds_of_narrow F hF H hs hc hf
  refine ⟨graph P x,graph_zero P x,graph_C1 P hF x,graph_immersion P hF x 0,
    fun p => ⟨‖p‖,graph_bound P x p⟩,?_⟩
  rintro y ⟨C,hC⟩
  exact (graph_unique P hC).symm

end
end LedrappierYoung.StrongArc.Cone.CU
