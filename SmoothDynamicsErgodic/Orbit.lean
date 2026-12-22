/-
Copyright (c) 2026 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamicsErgodic.Generator
public import SmoothDynamicsErgodic.MatrixFlags

/-!
# Tangent norms and matrix growth

The observation map into the manifold is only a semiconjugacy. No derivative
of the observation map is used. In particular it can be a continuous graph
with no differentiability in the base variable.
-/

@[expose] public section

noncomputable section

open MeasureTheory ErgodicTheory Bundle Manifold Filter
open scoped Topology

namespace SmoothDynamics

open GrowthTransport MatrixFlags

/-- Uniformly comparable norms define the same Lyapunov rates. The sequence
may take the value zero before the eventual positivity threshold. -/
theorem hasRate_of_comparable {u v : ℕ → ℝ} {r C : ℝ} (hc : 0 < C)
    (h₁ : ∀ n, u n ≤ C * v n) (h₂ : ∀ n, v n ≤ C * u n) (hu : HasRate u r) :
    HasRate v r := by
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [hu.1] with n hn
    exact pos_of_mul_pos_right (hn.trans_le (h₁ n)) hc.le
  have hC := (hasRate_const hc).2
  have hl := hu.2.sub hC
  have hh := hC.add hu.2
  rw [sub_zero] at hl
  rw [zero_add] at hh
  refine ⟨hv, tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_⟩
  · filter_upwards [hu.1, hv] with n hn hp
    have ht := Real.log_le_log hn (h₁ n)
    rw [Real.log_mul hc.ne' hp.ne'] at ht
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · filter_upwards [hu.1, hv] with n hn hp
    have ht := Real.log_le_log hp (h₂ n)
    rw [Real.log_mul hc.ne' hn.ne'] at ht
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ht (by positivity)

namespace Frame

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "T(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {d : ℕ} {M : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace E(d) M] [IsManifold I(d) 1 M]
    [RiemannianBundle T(d,M)] {φ : X → M} {g : M → M}

/-- A norm taken at the actual endpoint of the derivative orbit. -/
def tangentNorm (d : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace E(d) M]
    [RiemannianBundle T(d,M)] (g : M → M) (z : M) (v : TangentSpace I(d) z) (j : ℕ) : ℝ :=
  ‖mfderiv I(d) I(d) (g^[j]) z v‖

theorem cocycle_mat (a : Choice d M) (hg : ContMDiff I(d) I(d) 1 g)
    (h : Function.Semiconj φ T g) (j : ℕ) (x : X) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (cocycle (gen a g ∘ φ) T j x) =
      mat a a (g^[j]) (φ x) := by
  induction j generalizing x with
  | zero => rw [cocycle_zero, map_one, Function.iterate_zero, mat_id]
  | succ j ih =>
    rw [cocycle_succ, map_mul, ih, h x, Function.comp_apply, to_gen,
      Function.iterate_succ, mat_comp a a a hg (hg.iterate j)]
    rfl

theorem forward_rate_iff (a : Choice d M) (hg : ContMDiff I(d) I(d) 1 g)
    (h : Function.Semiconj φ T g) (x : X) (v : TangentSpace I(d) (φ x)) (r : ℝ) :
    HasRate (forward (gen a g ∘ φ) T x (a.e (φ x) v)) r ↔
    HasRate (tangentNorm d g (φ x) v) r := by
  obtain ⟨C, hc, hb⟩ := a.bound
  have hv (j : ℕ) : forward (gen a g ∘ φ) T x (a.e (φ x) v) j =
      ‖a.e (g^[j] (φ x)) (mfderiv I(d) I(d) (g^[j]) (φ x) v)‖ := by
    rw [forward, cocycle_mat a hg h, mat]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have up (j : ℕ) : forward (gen a g ∘ φ) T x (a.e (φ x) v) j ≤
      C * tangentNorm d g (φ x) v j := by
    rw [hv, tangentNorm]
    exact ((a.e _).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb _).1 (norm_nonneg _))
  have down (j : ℕ) : tangentNorm d g (φ x) v j ≤
      C * forward (gen a g ∘ φ) T x (a.e (φ x) v) j := by
    rw [hv, tangentNorm]
    let z := g^[j] (φ x)
    let w := mfderiv I(d) I(d) (g^[j]) (φ x) v
    have hh := (a.e z).symm.toContinuousLinearMap.le_opNorm (a.e z w)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hb z).2 (norm_nonneg _))
  exact ⟨hasRate_of_comparable hc up down, hasRate_of_comparable hc down up⟩

theorem backward_rate_iff (a : Choice d M) {F : M ≃ M}
    (hf : ContMDiff I(d) I(d) 1 F) (hi : ContMDiff I(d) I(d) 1 F.symm)
    (h : Function.Semiconj φ T F) (x : X) (v : TangentSpace I(d) (φ x)) (r : ℝ) :
    HasRate (backward (gen a F ∘ φ) T x (a.e (φ x) v)) r ↔
    HasRate (tangentNorm d F.symm (φ x) v) r := by
  have he : backwardGen (gen a F ∘ φ) T = gen a F.symm ∘ φ := by
    funext y
    rw [backwardGen, Function.comp_apply, gen_inv a F hf hi, ← h (T.symm y),
      T.apply_symm_apply, Function.comp_apply]
  have h' : Function.Semiconj φ T.symm F.symm :=
    h.inverses_right T.apply_symm_apply F.left_inv
  rw [backward_eq, he]
  exact forward_rate_iff a hi h' x v r

end Frame
end SmoothDynamics
