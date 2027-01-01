/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.Wall
public import SmoothDynamics.RankOne.Chart

/-!
# The retraction on the transported plaque

Here the parameter change is only a homeomorphism. A smooth jet map with a
smooth local left inverse suffices: the linear projection never has to
preserve the entire embedded leaf, only the specified points.
-/

@[expose] public section

open Filter Function
open scoped Topology ContDiff

namespace SmoothDynamics.RankOne

variable {X E V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If the embedded retraction agrees with a linear projection near zero,
the retraction is smooth at zero. The left inverse is needed only as a germ. -/
theorem smooth_of_jet_projection {J : E → V} {K : V → E} {R : E → E}
    (hJ : ContDiffAt ℝ ∞ J 0) (hK : ContDiffAt ℝ ∞ K (J 0))
    (hinv : ∀ᶠ z in 𝓝 (0 : E), K (J z) = z)
    (hR : ContinuousAt R 0) (h0 : R 0 = 0)
    (P : V →ₗ[ℝ] V) (hP : ∀ᶠ z in 𝓝 (0 : E), P (J z) = J (R z)) :
    ContDiffAt ℝ ∞ R 0 := by
  let L := P.toContinuousLinearMap
  have hl : ContDiffAt ℝ ∞ (L ∘ J) 0 := L.contDiff.contDiffAt.comp 0 hJ
  have he : (L ∘ J) 0 = J 0 := by
    change P (J 0) = J 0
    rw [hP.self_of_nhds, h0]
  have hk : ContDiffAt ℝ ∞ K ((L ∘ J) 0) := by rw [he]; exact hK
  refine (hk.comp 0 hl).congr_of_eventuallyEq ?_
  have hi : ∀ᶠ z in 𝓝 (0 : E), K (J (R z)) = R z := by
    have ht : Tendsto R (𝓝 0) (𝓝 0) := by simpa only [h0] using hR.tendsto
    exact ht.eventually hinv
  filter_upwards [hP, hi] with z hz hv
  change R z = K (P (J z))
  rw [hz, hv]

/-- The nonlinear retraction defined using the original topological coordinates. -/
def transportRetraction (h : X ≃ₜ E) (π : X → X) (z : E) : E :=
  h (π (h.symm z))

omit [NormedSpace ℝ E] in
/-- Pulling a retraction through a homeomorphism preserves idempotence. -/
theorem transportRetraction_idempotent (h : X ≃ₜ E) {π : X → X}
    (hπ : ∀ x, π (π x) = π x) (z : E) :
    transportRetraction h π (transportRetraction h π z) = transportRetraction h π z := by
  simp only [transportRetraction, Homeomorph.symm_apply_apply, hπ]

/-- Local conclusion of the wall argument on the given interval plaque.
The bounds and the covariance are given in parameter coordinates. The result
is a differentiability conclusion in the actual leaf coordinates. -/
theorem smooth_transport_of_wall {J : E → V} {K : V → E}
    (h : X ≃ₜ E) (hzero : h 0 = 0) (π : X → X)
    (hc : ContinuousAt π 0) (hp : π 0 = 0)
    (hJ : ContDiffAt ℝ ∞ J 0) (hK : ContDiffAt ℝ ∞ K (J 0))
    (hinv : ∀ᶠ z in 𝓝 (0 : E), K (J z) = z)
    {C θ : ℝ} {d : ℕ} (hh : PolynomialHolder (J ∘ h) C θ d)
    (D : ℕ → X ≃ X) (T : ℕ → V ≃ₗ[ℝ] V) (e : ℕ)
    (heq : ∀ n x, T n (J (h x)) = J (h (D n x)))
    (hcomm : ∀ n x, D n (π x) = π (D n x))
    (hend : ∀ x, ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖D n (π x)‖ + ‖(D n).symm (π x)‖ ≤ M * (1 + (n : ℝ)) ^ e)
    (hfast : ∀ x, ∃ B q : ℝ, 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ n, ‖D n x - D n (π x)‖ ≤ B * q ^ n) :
    ContDiffAt ℝ ∞ (transportRetraction h π) 0 := by
  obtain ⟨P, _, _, _, _, hP⟩ := wall_projection hh π D T e heq hcomm hend hfast
  have hsymm : h.symm 0 = 0 := by rw [← hzero, h.symm_apply_apply]
  have hc' : ContinuousAt π (h.symm 0) := by rw [hsymm]; exact hc
  have hr : ContinuousAt (transportRetraction h π) 0 :=
    h.continuous.continuousAt.comp (hc'.comp h.symm.continuous.continuousAt)
  have hr0 : transportRetraction h π 0 = 0 := by
    rw [transportRetraction, hsymm, hp, hzero]
  refine smooth_of_jet_projection hJ hK hinv hr hr0 P (Eventually.of_forall fun z ↦ ?_)
  simpa only [Function.comp_apply, Homeomorph.apply_symm_apply, transportRetraction]
    using hP (h.symm z)

/-- The fixed subspace and zero fiber of a transported projection are
straightened simultaneously. -/
theorem transported_chart [CompleteSpace E] {h : X ≃ₜ E} {π : X → X}
    (hs : ContDiffAt ℝ ∞ (transportRetraction h π) 0)
    (h0 : transportRetraction h π 0 = 0) (hπ : ∀ x, π (π x) = π x) :
    let R := transportRetraction h π
    let P := fderiv ℝ R 0
    ∃ e : OpenPartialHomeomorph E E, 0 ∈ e.source ∧ (e : E → E) = retractChart R P ∧
      e 0 = 0 ∧ ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      ∀ᶠ z in 𝓝 (0 : E), e (R z) = P (e z) ∧
        (R z = z ↔ P (e z) = e z) ∧ (R z = 0 ↔ P (e z) = 0) :=
  exists_retraction_chart (by simp) hs h0 (hs.differentiableAt (by simp)).hasFDerivAt
    (Eventually.of_forall (transportRetraction_idempotent h hπ))

end SmoothDynamics.RankOne
