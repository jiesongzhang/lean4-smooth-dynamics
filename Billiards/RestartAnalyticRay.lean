module

public import Billiards.RestartFlowLaw

/-!
# Parallel secants of a strictly convex oval

The height parameter may run over a whole interval of secants. The
initial line can extend outside the body, so the displacement to the
first hit may be signed. The outgoing end is distinguished by its
strictly positive incident scalar product with the outward normal.
Subsequent displacements are ordinary positive flight times.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Analytic defining functions with normalized differential and local normal charts. -/
def Regular (O : Oval E) : Prop :=
  ∀ q ∈ frontier O.body, ∃ (G : E → ℝ) (N : E → E),
    AnalyticAt ℝ G q ∧ AnalyticAt ℝ N q ∧
    HasFDerivAt G (innerSL ℝ (O.normal q)) q ∧
    ∀ᶠ p in 𝓝 q, (G p = 0 ↔ p ∈ frontier O.body) ∧
      (p ∈ frontier O.body → N p = O.normal p) ∧ (G p < 0 → p ∈ interior O.body)

structure Rays (O : Oval E) (v : E) where
  J : Set ℝ
  domain : IsOpen J
  connected : IsPreconnected J
  p : ℕ → ℝ → E
  u : ℕ → ℝ → E
  d : ℕ → ℝ → ℝ
  start : AnalyticOnNhd ℝ (p 0) J
  initial : ∀ x ∈ J, u 0 x = v
  unit : ‖v‖ = 1
  step : ∀ n x, x ∈ J → p (n+1) x = p n x + d n x • u n x
  forward : ∀ n x, x ∈ J → 0 < d (n+1) x
  wall : ∀ n x, x ∈ J → p (n+1) x ∈ frontier O.body
  incoming : ∀ n x, x ∈ J → 0 < ⟪u n x, O.normal (p (n+1) x)⟫_ℝ
  reflect : ∀ n x, x ∈ J → u (n+1) x = bounce (u n x) (O.normal (p (n+1) x))

variable {O : Oval E} {v : E}

namespace Rays

variable (B : Rays O v)

theorem speed (n : ℕ) (x : ℝ) (hx : x ∈ B.J) : ‖B.u n x‖ = 1 := by
  induction n with
  | zero => rw [B.initial x hx, B.unit]
  | succ n ih =>
    rw [B.reflect n x hx, Flow.bounce_norm _ _ (O.unit _ (B.wall n x hx)), ih]

theorem dist_step (n : ℕ) (x : ℝ) (hx : x ∈ B.J) :
    dist (B.p (n+1) x) (B.p n x) = |B.d n x| := by
  rw [B.step n x hx, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, B.speed n x hx, mul_one]

theorem bounded_flights : ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ B.J, |B.d (n+1) x| ≤ C := by
  obtain ⟨C, hC⟩ := O.compact.bddAbove_image continuous_norm.continuousOn
  refine ⟨C+C, fun n x hx => ?_⟩
  rw [← B.dist_step _ x hx, dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add
    (hC ⟨_, O.boundary_inside (B.wall _ x hx), rfl⟩)
    (hC ⟨_, O.boundary_inside (B.wall _ x hx), rfl⟩))

/-- Each leg gives an actual impact when its starting point is in the
closed body and its flight time is positive. -/
theorem impact (n : ℕ) (x : ℝ) (hx : x ∈ B.J) (hp : B.p n x ∈ O.body)
    (hd : 0 < B.d n x) :
    Flow.Impact O (B.p n x, B.u n x) (B.d n x) (B.p (n+1) x, B.u (n+1) x) := by
  have he : B.p (n+1) x ≠ B.p n x := dist_pos.mp (by
    rw [B.dist_step _ x hx, abs_of_pos hd]
    exact hd)
  have hw := B.wall n x hx
  refine ⟨hd, ?_, (B.step n x hx).symm, hw, (B.reflect n x hx).symm⟩
  intro s hs ht
  have lt := (div_lt_one hd).mpr ht
  refine O.strict.openSegment_subset hp (O.boundary_inside hw) he.symm
    ⟨1-s/B.d n x, s/B.d n x, sub_pos.mpr lt, div_pos hs hd, by ring, ?_⟩
  change _ = B.p n x + s • B.u n x
  rw [B.step n x hx, smul_add, smul_smul, div_mul_cancel₀ _ hd.ne', sub_smul, one_smul]
  abel

/-- A sequence of secants approaching a tangent supporting line. -/
structure Grazing where
  top : E
  contact : top ∈ frontier O.body
  tangent : ⟪v, O.normal top⟫_ℝ = 0
  x : ℕ → ℝ
  inside : ∀ k, x k ∈ B.J
  height : Tendsto (fun k => ⟪B.p 0 (x k), O.normal top⟫_ℝ) atTop
    (𝓝 ⟪top, O.normal top⟫_ℝ)

/-- Regular dependence on the secant parameter. -/
structure Analytic : Prop where
  position : ∀ n, AnalyticOnNhd ℝ (B.p n) B.J
  velocity : ∀ n, AnalyticOnNhd ℝ (B.u n) B.J
  time : ∀ n, AnalyticOnNhd ℝ (B.d n) B.J

end Rays
end Billiards.AnalyticObstruction
