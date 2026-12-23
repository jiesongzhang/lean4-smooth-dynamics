import PesinBridge.LocalInverse
import PesinBridge.DenseProjection

/-!
# Regularity of a continuous lift through an immersion

Project the immersion onto as many coordinates as there are parameters.
The resulting inverse branch computes the lift on a neighborhood.
-/

open Filter Topology Metric
open RenormalisationCLT.PesinUnstable.Charts SmoothDynamics.Pesin

namespace InvariantGraphs

variable {U V E : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α β γ : ℝ}

omit [NormedSpace ℝ U] [NormedSpace ℝ V] in
theorem lower_holder_exponent {p : U → V} {x : U} (hg : LocHolderAt p α x)
    (h₀ : 0 ≤ γ) (h : γ ≤ α) : LocHolderAt p γ x := by
  obtain ⟨C, hC, s, hs, hH⟩ := hg
  refine ⟨C, hC, s ∩ ball x (1/2), inter_mem hs (ball_mem_nhds _ (by norm_num)),
    fun a ha b hb => ?_⟩
  have h₁ := mem_ball.mp ha.2
  have h₂ := mem_ball.mp hb.2
  have hd : ‖a-b‖ ≤ 1 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right a b x]
  exact (hH a ha.1 b hb.1).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hd h₀ h) hC)

private theorem project_holder {p : U → E} {x : U} (A : E →L[ℝ] V)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (hp : ContDiffAt ℝ 1 p x)
    (hh : LocHolderAt (fderiv ℝ p) γ x) :
    LocHolderAt (fderiv ℝ (A ∘ p)) γ x :=
  LocHolderAt.fderiv_comp hγ A.contDiff.contDiffAt hp
    (LocHolderAt.of_contDiffAt ((A.contDiff (n := 2)).contDiffAt.fderiv_right (by norm_num)) hγ') hh

set_option maxHeartbeats 800000 in
theorem holder_of_lift [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {p : V → E} {g : U → V} {u : U}
    (hg : ContinuousAt g u) (hp : ContDiffAt ℝ 1 p (g u))
    (hi : Function.Injective (fderiv ℝ p (g u)))
    (hh : LocHolderAt (fderiv ℝ p) α (g u))
    (hq : ContDiffAt ℝ 1 (p ∘ g) u) (hl : LocHolderAt (fderiv ℝ (p ∘ g)) β u)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1) (ha : γ ≤ α) (hb : γ ≤ β) :
    ContDiffAt ℝ 1 g u ∧ LocHolderAt (fderiv ℝ g) γ u := by
  let := FiniteDimensional.completeSpace ℝ V
  obtain ⟨A, hA⟩ := exists_projection_family E V
  obtain ⟨i, D, hD⟩ := hA _ hi
  let F := A i ∘ p
  have hc : ContDiffAt ℝ 1 F (g u) := (A i).contDiff.contDiffAt.comp _ hp
  have hd : HasFDerivAt F (D : V →L[ℝ] V) (g u) := by
    rw [← hD]
    exact (A i).hasFDerivAt.comp _ (hp.differentiableAt one_ne_zero).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph F hd one_ne_zero
  have hs : g u ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have ht : (F ∘ g) u ∈ e.target := e.map_source hs
  have he : e.symm ((F ∘ g) u) = g u := e.left_inv hs
  have hd' : HasFDerivAt e (D : V →L[ℝ] V) (e.symm ((F ∘ g) u)) := by rw [he]; exact hd
  have hc' : ContDiffAt ℝ 1 e (e.symm ((F ∘ g) u)) := by rw [he]; exact hc
  have h₁ := e.contDiffAt_symm ht hd' hc'
  have h₂ := holder_fderiv_symm hγ ht hd' hc' (by
    rw [he]
    exact project_holder (A i) hγ hγ' hp (lower_holder_exponent hh hγ ha))
  have h₃ : ContDiffAt ℝ 1 (F ∘ g) u := (A i).contDiff.contDiffAt.comp _ hq
  have h₄ : LocHolderAt (fderiv ℝ (F ∘ g)) γ u :=
    project_holder (A i) hγ hγ' hq (lower_holder_exponent hl hγ hb)
  have heq : e.symm ∘ (F ∘ g) =ᶠ[𝓝 u] g := by
    filter_upwards [hg (e.open_source.mem_nhds hs)] with x hx
    exact e.left_inv hx
  exact ⟨(h₁.comp u h₃).congr_of_eventuallyEq heq.symm,
    (LocHolderAt.fderiv_comp hγ h₁ h₃ h₂ h₄).congr heq.fderiv⟩

end InvariantGraphs
