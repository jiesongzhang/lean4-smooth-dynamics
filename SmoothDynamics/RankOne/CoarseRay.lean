/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseRegular
public import SmoothDynamics.RankOne.CoarseShort
import Mathlib.Tactic.Positivity

/-!
# Contracting rays from model estimates in the original coordinates

The model estimates are on the topological projections of the full
plaques. They need no smooth parametrization of a slope. Passing to the
new coordinates costs a Lipschitz constant, leaving the exponent and
the linear action unchanged.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E J V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℕ → X → E → E} {i N : ℕ} {v : X → E → E} {p : X → E → X}
    {e : X → W} {F : Equiv.Perm X} {g : X → X} {T : V →L[ℝ] V}

/-- The original plaque followed by selection of a single model slope,
before constructing any smooth parameters on that slope. -/
def projected (p : X → E → X) (R : ℕ → X → E → E) (i : ℕ) : X → E → X :=
  fun x ↦ p x ∘ R i x

omit [NormedSpace ℝ W] in
theorem Slice.model (S : Slice R i v J) (A : ModelPlaque g e (projected p R i) T) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Nonempty (ModelPlaque g e (S.plaque p a) T) := by
  have hu : ∀ᶠ z in 𝓝 (0 : E), z ∈ ball 0 1 := ball_mem_nhds _ one_pos
  filter_upwards [S.regular.disks, scaled_eventually (S.regular.small hu),
    scaled_eventually S.image] with a ha hm hi
  refine ⟨A.act, fun x z ↦ A.log x (S.param x (a • z)), A.θ, A.pos, A.lt_one, ?_,
    ?_, A.covariance, ?_, A.target⟩
  · intro x
    simp [S.regular.zero, A.centered]
  · intro x z hz
    rw [A.chart x _ (hm z hz x)]
    exact congrArg (p x) (hi z hz x)
  · obtain ⟨H, hH, hh⟩ := A.source
    obtain ⟨L, hL, hl⟩ := ha.lipschitz
    refine ⟨H * L ^ A.θ, by positivity, fun x z hz w hw ↦ ?_⟩
    apply (hh x _ (hm z hz x) _ (hm w hw x)).trans
    rw [mul_assoc, ← Real.mul_rpow hL.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hl x z hz w hw) A.pos.le) hH.le

/-- The ray supplied to the Anosov criterion, for every sufficiently
small positive scale in a smooth slice. -/
theorem Forward.ray [MetricSpace X] (D : Forward e p R N F) (S : Slice R i v J) (hi : i < N)
    (hc : Function.Commute F g) (ht : gelfandRadius T < 1)
    (A : Nonempty (ModelPlaque g e (projected p R i) T)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ContractingRay g e (S.plaque p a) T := by
  obtain ⟨A⟩ := A
  obtain ⟨n, hn⟩ := D.short S hi
  filter_upwards [hn, S.model A] with a ha hm
  refine ⟨ht, hm, F ^ n, ?_, ha⟩
  rw [Equiv.Perm.coe_pow]
  exact hc.iterate_left n


end SmoothDynamics.RankOne.Coarse
