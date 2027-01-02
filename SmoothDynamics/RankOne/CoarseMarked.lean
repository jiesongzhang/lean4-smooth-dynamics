/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseLinear
public import SmoothDynamics.RankOne.CoarseCompact
public import SmoothDynamics.RankOne.CoarseDirection

/-!
# A contracting step seen in model logarithm coordinates

Use full charts at every center. A single marked automorphism gives
both the smooth periodic dynamics and the transport equations of all
the ordered selectors. The only norm condition on its smooth derivative
is strict contraction at the center of each full chart.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X Z E W : Type*} [MetricSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {p : X → E → X} {e : X → W}

/-- An action in model logarithm coordinates of a full plaque. -/
def Acts (H : Marking X Z E) (p : X → E → X) (g : X → X) (T : Z ≃L[ℝ] Z) : Prop :=
  ∀ x z, g (p x (H.chart x z)) = p (g x) (H.chart (g x) (T z))

/-- A marked contracting direction, including the dense periodic set.
All smoothness and continuity of derivatives are in the original full
plaque coordinates E. The model logarithm space is Z. -/
structure Marked (e : X → W) (p : X → E → X) (Z : Type*) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (N : ℕ) where
  H : Marking X Z E
  L : LinearFlag Z N
  F : X ≃ₜ X
  A : Z ≃L[ℝ] Z
  stable : gelfandRadius A.toContinuousLinearMap < 1
  preserves : L.Preserved A
  action : Acts H p F A
  smooth : ∀ x, ContDiff ℝ ∞ (H.change F A x)
  inverse : ∀ x, ContDiff ℝ ∞ (H.change F A x).symm
  derivatives : ContinuousPlaqueDerivatives (fun x ↦ H.change F A x)
  contracts : ∀ x, ‖fderiv ℝ (H.change F A x) 0‖ < 1
  B : W → W
  extension : ∀ x, B (e (F x)) = e x
  outer : ∀ x, ContDiffAt ℝ ∞ B (e x)
  d : Set X
  dense : Dense d
  maps : MapsTo F d d
  cycles : ∀ x ∈ d, ∃ m : ℕ, 0 < m ∧ F^[m] x = x

namespace Marked

variable (M : Marked e p Z N)

/-- The transported projections. -/
def R := M.L.selectors M.H

theorem covers (x : X) (w : E) : M.F (p x w) = p (M.F x) (M.H.change M.F M.A x w) := by
  obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
  rw [M.H.change_apply, M.action]

/-- The original step in the model charts supplies every regularity
input for the deletion argument, except for the periodic wall data. -/
noncomputable def direction [CompactSpace X] [FiniteDimensional ℝ E] (x₀ : X) :
    Direction e p M.R N := by
  let c := M.H.change M.F M.A
  let b := fun x ↦ (c x).symm
  let τ : M.d → M.d := fun x ↦ ⟨M.F x.val, M.maps x.property⟩
  have hτ : Semiconj Subtype.val τ M.F := fun _ ↦ rfl
  have hper (x : M.d) : ∃ n : ℕ, 0 < n ∧ τ^[n] x = x := by
    obtain ⟨n, hn, h⟩ := M.cycles x x.property
    exact ⟨n, hn, Subtype.ext ((hτ.iterate_right n x).trans h)⟩
  have hz : ∀ x, c x 0 = 0 := M.H.change_zero M.F M.A
  have hbz (x) : b x 0 = 0 :=
    (c x).injective (((c x).apply_symm_apply 0).trans (hz x).symm)
  have hc := germ_of_uniform M.derivatives.smooth hz (M.H.joint_change M.F.continuous M.A)
  have hu := compact_inverse (c := c) M.derivatives hz
    (fun x ↦ (M.inverse x).differentiable (by simp) _)
  have hb := germ_of_uniform hu hbz (M.H.joint_inverse M.F.continuous M.A)
  let hq := compact_contraction x₀ M.derivatives M.contracts
  let q := Classical.choose hq
  have h := Classical.choose_spec hq
  let D : Forward e p M.R N M.F.toEquiv :=
    ⟨fun x ↦ c x, q,
      ⟨M.F.continuous, hc, h.1, h.2.2, M.L.transports M.H M.preserves M.F⟩,
      h.2.1, Eventually.of_forall fun z x ↦ M.covers x z, M.B, M.extension, M.outer⟩
  exact ⟨M.L.endpoints M.H, M.F.toEquiv, D, fun x ↦ b x, hb,
    Eventually.of_forall fun z x ↦ (c x).symm_apply_apply z, M.d, M.dense, τ, hτ, hper⟩

end Marked


end SmoothDynamics.RankOne.Coarse
