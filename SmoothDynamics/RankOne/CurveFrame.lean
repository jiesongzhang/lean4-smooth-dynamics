/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.UniformSmoothness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Hölder frame of uniformly smooth arcs

The arcs need not fit together into foliations. Only their initial
velocities are compared as the base point varies. The estimates below
work on one neighborhood in an ambient coordinate chart.
-/

@[expose] public section

open Metric Set
open scoped ContDiff

namespace SmoothDynamics.RankOne

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniformly invertible moving frame and short smooth curves
realizing its columns. The data outside `U` have no conditions. -/
structure SpanningCurves (U : Set E) (d : ℕ) where
  frame : E → ((Fin d → ℝ) ≃L[ℝ] E)
  arc : E → Fin d → ℝ → E
  η : ℝ
  pos : 0 < η
  le_one : η ≤ 1
  K : ℝ
  one_le : 1 ≤ K
  bound : ∀ x ∈ U, ‖(frame x).toContinuousLinearMap‖ ≤ K
  inv_bound : ∀ x ∈ U, ‖(frame x).symm.toContinuousLinearMap‖ ≤ K
  holder : ∀ x ∈ U, ∀ y ∈ U, ∀ i : Fin d,
    ‖frame y (Pi.single i 1) - frame x (Pi.single i 1)‖ ≤ K * dist y x ^ η
  center : ∀ x ∈ U, ∀ i, arc x i 0 = x
  velocity : ∀ x ∈ U, ∀ i, fderiv ℝ (arc x i) 0 1 = frame x (Pi.single i 1)
  regular : UniformlySmooth (fun a : U × Fin d ↦ arc a.1 a.2)

namespace SpanningCurves

variable {d : ℕ} {U : Set E} (G : SpanningCurves U d)

/-- Smoothness with uniform bounds in the curve parameter only. -/
def Along (f : E → F) : Prop :=
  UniformlySmooth (fun a : U × Fin d ↦ f ∘ G.arc a.1 a.2)

theorem K_pos : 0 < G.K := zero_lt_one.trans_le G.one_le

end SpanningCurves

/-- A collection of frames with common geometric constants and
uniform derivative estimates in the curve parameter. No compactness
or topology of the index set is required. -/
structure FrameFamily (ι : Type*) (U : Set E) (d : ℕ) where
  curves : ι → SpanningCurves U d
  η : ℝ
  pos : 0 < η
  le_one : η ≤ 1
  K : ℝ
  one_le : 1 ≤ K
  exponent : ∀ j, (curves j).η = η
  bounded : ∀ j, (curves j).K ≤ K
  regular : UniformlySmooth (fun a : ι × U × Fin d ↦ (curves a.1).arc a.2.1 a.2.2)

/-- A single frame as a one-element family. -/
def SpanningCurves.singleton {U : Set E} {d : ℕ} (G : SpanningCurves U d) :
    FrameFamily Unit U d where
  curves := fun _ ↦ G
  η := G.η
  pos := G.pos
  le_one := G.le_one
  K := G.K
  one_le := G.one_le
  exponent := fun _ ↦ rfl
  bounded := fun _ ↦ le_rfl
  regular := G.regular.reindex Prod.snd

namespace FrameFamily

variable {ι : Type*} {d : ℕ} {U : Set E} (G : FrameFamily ι U d)

/-- Bounds along the entire indexed collection of curves. -/
def Along (f : ι → E → F) : Prop :=
  UniformlySmooth (fun a : ι × U × Fin d ↦ f a.1 ∘ (G.curves a.1).arc a.2.1 a.2.2)

theorem K_pos : 0 < G.K := zero_lt_one.trans_le G.one_le

/-- The fundamental theorem of calculus on a closed subinterval
of the parameter ball, with bounds from one additional derivative. -/
private theorem along_lipschitz {γ : ℝ → F} {R B : ℝ}
    (hs : ContDiffOn ℝ ∞ γ (ball 0 R))
    (hb : ∀ t ∈ ball (0 : ℝ) R, ‖iteratedFDeriv ℝ 1 γ t‖ ≤ B)
    {t : ℝ} (ht : |t| < R) : ‖γ t - γ 0‖ ≤ B * |t| := by
  have ht' : t ∈ ball (0 : ℝ) R := by simpa [mem_ball] using ht
  have h := (convex_ball (0 : ℝ) R).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := γ)
    (fun z hz ↦ (hs.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
    (fun z hz ↦ by rw [← norm_iteratedFDeriv_one]; exact hb z hz)
    (mem_ball_self ((abs_nonneg _).trans_lt ht)) ht'
  simpa using h

theorem arc_movement :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ j, ∀ x ∈ U, ∀ i : Fin d, ∀ t : ℝ, |t| < R →
      dist ((G.curves j).arc x i t) x ≤ B * |t| := by
  obtain ⟨R, hr, hs, hb⟩ := G.regular
  obtain ⟨B, hB, h⟩ := hb 1
  refine ⟨R, B, hr, hB, fun j x hx i t ht ↦ ?_⟩
  let a : ι × U × Fin d := (j, ⟨x, hx⟩, i)
  have he : ‖(G.curves j).arc x i t - (G.curves j).arc x i 0‖ ≤ B * |t| :=
    along_lipschitz (hs a) (h a) ht
  rwa [(G.curves j).center x hx, ← dist_eq_norm] at he

theorem variation {f : ι → E → F} (hf : G.Along f) :
    ∃ R B : ℝ, 0 < R ∧ 0 < B ∧ ∀ j, ∀ x ∈ U, ∀ i : Fin d, ∀ t : ℝ, |t| < R →
      ‖f j ((G.curves j).arc x i t) - f j x‖ ≤ B * |t| := by
  obtain ⟨R, hr, hs, hb⟩ := hf
  obtain ⟨B, hB, h⟩ := hb 1
  refine ⟨R, B, hr, hB, fun j x hx i t ht ↦ ?_⟩
  let a : ι × U × Fin d := (j, ⟨x, hx⟩, i)
  have he : ‖f j ((G.curves j).arc x i t) - f j ((G.curves j).arc x i 0)‖ ≤ B * |t| :=
    along_lipschitz (hs a) (h a) ht
  rwa [(G.curves j).center x hx] at he

private theorem quadratic {γ : ℝ → E} {R B r : ℝ}
    (hs : ContDiffOn ℝ ∞ γ (ball 0 R)) (hB : 0 ≤ B)
    (hb : ∀ t ∈ ball (0 : ℝ) R, ‖iteratedFDeriv ℝ 2 γ t‖ ≤ B)
    (hr : r < R) {t : ℝ} (ht : |t| ≤ r) :
    ‖γ t - (γ 0 + t • fderiv ℝ γ 0 1)‖ ≤ B * r * r := by
  have hr0 := (abs_nonneg t).trans ht
  have hsub := closedBall_subset_ball hr (x := (0 : ℝ))
  have hd (z : ℝ) (hz : z ∈ ball (0 : ℝ) R) : ContDiffAt ℝ ∞ γ z :=
    hs.contDiffAt (isOpen_ball.mem_nhds hz)
  have hd' : ContDiffOn ℝ ∞ (fderiv ℝ γ) (ball 0 R) := fun z hz ↦
    ((hd z hz).fderiv_right (by simp)).contDiffWithinAt
  have he (z : ℝ) (hz : z ∈ closedBall (0 : ℝ) r) : ‖fderiv ℝ γ z - fderiv ℝ γ 0‖ ≤ B * r := by
    have hz' : |z| ≤ r := by simpa [mem_closedBall] using hz
    refine (along_lipschitz hd' (fun w hw ↦ ?_) (hz'.trans_lt hr)).trans
      (mul_le_mul_of_nonneg_left hz' hB)
    rw [norm_iteratedFDeriv_fderiv]
    exact hb w hw
  have h := (convex_closedBall (0 : ℝ) r).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := γ) (fun z hz ↦ (hd z (hsub hz)).differentiableAt (by simp))
    he (mem_closedBall_self hr0) (show t ∈ closedBall (0 : ℝ) r by simpa [mem_closedBall])
  have hlin : t • fderiv ℝ γ 0 1 = fderiv ℝ γ 0 t := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [hlin, ← sub_sub]
  simpa only [sub_zero, Real.norm_eq_abs] using h.trans
    (mul_le_mul_of_nonneg_left (show ‖t - 0‖ ≤ r by simpa using ht) (by positivity))

/-- Freeze the frame at `x` and compare its straight segments with
arcs based near `x`. The gain in the exponent equals the Hölder
exponent of the moving frame. -/
theorem frozen_frame (M : ℝ) (hM : 0 ≤ M) :
    ∃ R D : ℝ, 0 < R ∧ 0 < D ∧ ∀ j, ∀ x ∈ U, ∀ y ∈ U, ∀ r ∈ Ioo (0 : ℝ) R,
      dist y x ≤ M * r → ∀ i : Fin d, ∀ t : ℝ, |t| ≤ r →
        ‖(G.curves j).arc y i t - (y + t • (G.curves j).frame x (Pi.single i 1))‖ ≤
          D * r ^ (1 + G.η) := by
  obtain ⟨R, hr, hs, hb⟩ := G.regular
  obtain ⟨B, hB, h⟩ := hb 2
  have hK := G.K_pos
  refine ⟨min R 1, B + G.K * M ^ G.η, by positivity, by positivity, ?_⟩
  intro j x hx y hy r hR hxy i t ht
  obtain ⟨hr0, hr'⟩ := hR
  have hrR := lt_of_lt_of_le hr' (min_le_left _ _)
  have hr1 := (lt_of_lt_of_le hr' (min_le_right _ _)).le
  let a : ι × U × Fin d := (j, ⟨y, hy⟩, i)
  have he : ‖(G.curves j).arc y i t - ((G.curves j).arc y i 0 +
      t • fderiv ℝ ((G.curves j).arc y i) 0 1)‖ ≤ B * r * r :=
    quadratic (hs a) hB.le (h a) hrR ht
  rw [(G.curves j).center y hy, (G.curves j).velocity y hy] at he
  have hd : r ≤ r ^ G.η := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 G.le_one
  have hh := (G.curves j).holder x hx y hy i
  rw [G.exponent] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (G.bounded j)
    (Real.rpow_nonneg dist_nonneg _))
  have hh := hh'.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (dist_nonneg (x := y) (y := x)) hxy G.pos.le)
      hK.le)
  rw [Real.mul_rpow hM hr0.le] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (y + t • (G.curves j).frame y (Pi.single i 1)) _).trans ?_
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
  refine (add_le_add (he.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    (mul_le_mul ht hh (norm_nonneg _) hr0.le)).trans ?_
  rw [Real.rpow_add hr0, Real.rpow_one]
  exact le_of_eq (by ring)

end FrameFamily

namespace SpanningCurves

variable {d : ℕ} {U : Set E} (G : SpanningCurves U d)

/-- Expansion in the frame, keeping a uniform bound on the coefficients. -/
theorem coordinates {x : E} (hx : x ∈ U) (v : E) :
    ∃ w : Fin d → ℝ, (∀ i, |w i| ≤ G.K * ‖v‖) ∧
      ∑ i, w i • G.frame x (Pi.single i 1) = v := by
  let w := (G.frame x).symm v
  refine ⟨w, fun i ↦ ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm w i).trans (((G.frame x).symm.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (G.inv_bound x hx) (norm_nonneg _)))
  · have he : ∑ i, w i • (Pi.single i 1 : Fin d → ℝ) = w := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    simp_rw [← map_smul]
    rw [← map_sum, he]
    exact (G.frame x).apply_symm_apply v

theorem column_bound {x : E} (hx : x ∈ U) (i : Fin d) :
    ‖G.frame x (Pi.single i 1)‖ ≤ G.K := by
  have he := ((G.frame x).toContinuousLinearMap.le_opNorm (Pi.single i 1)).trans
    (mul_le_mul_of_nonneg_right (G.bound x hx) (norm_nonneg _))
  simpa only [ContinuousLinearEquiv.coe_coe, Pi.norm_single, norm_one, mul_one] using he

end SpanningCurves

end SmoothDynamics.RankOne
