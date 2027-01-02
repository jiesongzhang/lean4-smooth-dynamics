/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseTail
public import SmoothDynamics.RankOne.CoarseMarked
import Mathlib.Tactic.Positivity

/-!
# Smoothness and contraction of full returns at periodic centers

The period need not be common. The smooth derivative at the origin is
controlled by products along the periodic orbit, while attraction of
all points follows by conjugating the linear model.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X Z E W : Type*} [MetricSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {p : X → E → X} {e : X → W}

/-- Model contraction passes to each positive power with the same
leading constant. -/
theorem model_decay {A : Z ≃L[ℝ] Z}
    (ha : gelfandRadius A.toContinuousLinearMap < 1) {m : ℕ} (hm : 0 < m) :
    ∃ B q : ℝ, 0 ≤ B ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ, ∀ z w : Z,
      ‖(A ^ m)^[n] z - (A ^ m)^[n] w‖ ≤ B * q ^ n * ‖z - w‖ := by
  obtain ⟨r, hr, hr'⟩ := exists_between ha
  have hr₀ := (gelfandRadius_nonneg _).trans_lt hr
  obtain ⟨B, hb, hB⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A.toContinuousLinearMap hr
  refine ⟨B, r ^ m, hb.le, pow_pos hr₀ m, pow_lt_one₀ hr₀.le hr' hm.ne', fun n z w ↦ ?_⟩
  rw [← clm_pow_iterate, ← clm_pow_iterate, ← map_sub, clm_pow_equiv, ← pow_mul, ← pow_mul]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

omit [NormedSpace ℝ E] in
theorem Marking.attracts (H : Marking X Z E) (x : X) {A : Z ≃L[ℝ] Z}
    (ha : gelfandRadius A.toContinuousLinearMap < 1) {m : ℕ} (hm : 0 < m) (w : E) :
    Tendsto (fun n ↦ (H.change id (A ^ m) x)^[n] w) atTop (𝓝 0) := by
  obtain ⟨z, rfl⟩ := (H.chart x).surjective w
  obtain ⟨B, q, _, hq, hq', h⟩ := model_decay ha hm
  have ht : Tendsto (fun n : ℕ ↦ B * q ^ n * ‖z‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul B).mul_const ‖z‖
  have hz : Tendsto (fun n : ℕ ↦ (A ^ m)^[n] z) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ht
    simpa only [iterate_fixed (map_zero (A ^ m)) n, sub_zero] using h n z 0
  have hc : Tendsto (H.chart x) (𝓝 0) (𝓝 0) := by
    simpa only [H.zero] using (H.chart x).continuous.tendsto 0
  have he : Semiconj (H.chart x) (A ^ m : Z ≃L[ℝ] Z) (H.change id (A ^ m) x) :=
    fun y ↦ (H.change_apply id _ x y).symm
  exact (hc.comp hz).congr (fun n ↦ he.iterate_right n z)

namespace Marked

variable (M : Marked e p Z N)

/-- Along a moving center, model powers are iterates of the same
smooth chart changes. -/
theorem change_succ (x : X) (n : ℕ) :
    M.H.change M.F^[n + 1] (M.A ^ (n + 1)) x =
      (M.H.change M.F^[n] (M.A ^ n) x).trans (M.H.change M.F M.A (M.F^[n] x)) := by
  ext w
  obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
  rw [Homeomorph.trans_apply, M.H.change_apply, M.H.change_apply, M.H.change_apply,
    iterate_succ_apply', pow_succ']
  rfl

theorem change_iterate (x : X) (n : ℕ) :
    let f := M.H.change M.F^[n] (M.A ^ n) x
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (0 < n → ‖fderiv ℝ f 0‖ < 1) := by
  induction n with
  | zero =>
    have he : M.H.change M.F^[0] (M.A ^ 0) x = Homeomorph.refl E := by
      ext w
      obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
      rw [M.H.change_apply, pow_zero]
      rfl
    rw [he]
    exact ⟨contDiff_id, contDiff_id, fun h ↦ (Nat.lt_irrefl _ h).elim⟩
  | succ n ih =>
    rw [M.change_succ]
    let f := M.H.change M.F^[n] (M.A ^ n) x
    let g := M.H.change M.F M.A (M.F^[n] x)
    have h₁ : ContDiff ℝ ∞ g := M.smooth _
    refine ⟨h₁.comp ih.1, ih.2.1.comp (M.inverse _), fun _ ↦ ?_⟩
    change ‖fderiv ℝ (g ∘ f) 0‖ < 1
    have h₀ : f 0 = 0 := M.H.change_zero _ _ _
    rw [fderiv_comp 0 (h₁.differentiable (by simp) _) (ih.1.differentiable (by simp) _), h₀]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
    have h₂ : ‖fderiv ℝ f 0‖ ≤ 1 := by
      rcases n with _ | n
      · have he : (f : E → E) = id := by
          ext w
          obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
          dsimp only [f]
          rw [M.H.change_apply, pow_zero]
          rfl
        rw [he, fderiv_id]
        exact ContinuousLinearMap.norm_id_le
      · exact (ih.2.2 (Nat.succ_pos _)).le
    exact (mul_le_of_le_one_right (norm_nonneg _) h₂).trans_lt (M.contracts _)

theorem return_smooth (x : X) {m : ℕ} (hm : 0 < m) (hx : M.F^[m] x = x) :
    let f := M.H.change id (M.A ^ m) x
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧ gelfandRadius (fderiv ℝ f 0) < 1 := by
  have he : M.H.change M.F^[m] (M.A ^ m) x = M.H.change id (M.A ^ m) x := by
    ext w
    obtain ⟨z, rfl⟩ := (M.H.chart x).surjective w
    rw [M.H.change_apply, M.H.change_apply, hx]
    rfl
  rw [← he]
  have h := M.change_iterate x m
  exact ⟨h.1, h.2.1, (gelfandRadius_le_norm _).trans_lt (h.2.2 hm)⟩

end Marked


end SmoothDynamics.RankOne.Coarse
