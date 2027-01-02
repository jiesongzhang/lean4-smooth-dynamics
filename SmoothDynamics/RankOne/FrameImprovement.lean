/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.FrozenLine
public import SmoothDynamics.RankOne.FrameInterpolation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Improving the order of approximation in a moving frame

A controlled model on an enlarged ball gives polynomial approximants
on all segments of a single frozen frame. Tensor interpolation transfers
the same order to a ball of comparable radius.
-/

@[expose] public section

open Metric Set Polynomial Filter Topology

namespace SmoothDynamics.RankOne.FrameFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {d : ℕ} {U : Set E} (G : FrameFamily ι U d)

private theorem scaled_ball {K r D A s η t : ℝ}
    {x y v u w : E} (hr : 0 < r) (h1 : r ≤ 1)
    (hD : 0 < D) (hA : 0 < A) (hs : 1 ≤ s) (hη : 0 < η)
    (hy : dist y x ≤ K * r) (hv : ‖v‖ ≤ K) (ht : |t| ≤ r)
    (hu : ‖u - (y + t • v)‖ ≤ D * r ^ (1 + η)) (hw : ‖u - w‖ ≤ A * r ^ (s + η)) :
    y + t • v ∈ ball x ((2 * K + D + A + 1) * r) ∧
      u ∈ ball x ((2 * K + D + A + 1) * r) ∧ w ∈ ball x ((2 * K + D + A + 1) * r) := by
  have hpow {q : ℝ} (hq : 1 ≤ q) : r ^ q ≤ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr h1 hq
  have hl : dist (y + t • v) x ≤ 2 * K * r := by
    refine (dist_triangle _ y _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul ht hv (norm_nonneg _) hr.le) hy).trans_eq (by ring)
  have hu' : dist u x ≤ (2 * K + D) * r := by
    refine (dist_triangle _ (y + t • v) _).trans ?_
    rw [dist_eq_norm, add_mul, add_comm (2 * K * r)]
    exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left (hpow (by linarith)) hD.le)) hl
  have hw' : dist w x ≤ (2 * K + D + A) * r := by
    refine (dist_triangle _ u _).trans ?_
    rw [dist_comm w u, dist_eq_norm, add_mul, add_comm ((2 * K + D) * r)]
    exact add_le_add (hw.trans (mul_le_mul_of_nonneg_left (hpow (by linarith)) hA.le)) hu'
  simp only [mem_ball]
  exact ⟨hl.trans_lt (mul_lt_mul_of_pos_right (by linarith) hr),
    hu'.trans_lt (mul_lt_mul_of_pos_right (by linarith) hr),
    hw'.trans_lt (mul_lt_mul_of_pos_right (by linarith) hr)⟩

/-- Simultaneous line approximation for all directions in the frame
at a given center. -/
theorem line_gain {f : ι → E → ℝ} (hf : G.Along f) {a : E} {ρ t₀ s : ℝ}
    (ha : ball a ρ ⊆ U) (ht : t₀ < ρ) (hs : 1 ≤ s) (h : FlatAt f a t₀ s) :
    ∃ (R C : ℝ) (m : ℕ), 0 < R ∧ 0 < C ∧
      ∀ j, ∀ x ∈ ball a t₀, ∀ r ∈ Ioo (0 : ℝ) R, ∀ i : Fin d, ∀ y ∈ closedBall x (G.K * r),
        ∃ u : ℝ[X], u.natDegree ≤ m ∧ ∀ t : ℝ, |t| ≤ r →
          |f j (y + t • (G.curves j).frame x (Pi.single i 1)) - u.eval t| ≤ C * r ^ (s + G.η) := by
  have hρ := sub_pos.mpr ht
  obtain ⟨T, L, N, hT, hL, hflat⟩ := h
  have hK := G.K_pos
  obtain ⟨R₀, D, hR₀, hD, hframe⟩ := G.frozen_frame G.K hK.le
  obtain ⟨R₁, A, m, hR₁, hA, hγ⟩ := G.regular.polynomial_arcs (s + G.η)
  obtain ⟨R₂, B, n, hR₂, hB, hfg⟩ := UniformlySmooth.polynomial_arcs hf (s + G.η)
  let Q := 2 * G.K + D + A + 1
  have hQ : 0 < Q := by unfold Q; positivity
  let R := min (min (min R₀ R₁) (min R₂ 1)) (min ((ρ - t₀) / G.K) (T / Q))
  refine ⟨R, L * Q ^ (s - 1) * D + L * A + B,
    max (max n (m * (N * m))) N, by unfold R; positivity, by positivity, ?_⟩
  intro j x hx r hr i y hy
  have hxU := ha (ball_subset_ball ht.le hx)
  have hr0 := hr.1
  have hr' := hr.2
  unfold R at hr'
  simp only [lt_min_iff] at hr'
  obtain ⟨⟨⟨hr₀, hr₁⟩, hr₂, hr1⟩, hrρ, hrT⟩ := hr'
  have hyx := mem_closedBall.mp hy
  have hyU : y ∈ U := by
    have hx' := mem_ball.mp hx
    have hdist := hyx.trans_lt ((lt_div_iff₀' hK).mp hrρ)
    apply ha
    rw [mem_ball]
    exact (dist_triangle _ x _).trans_lt (by linarith)
  obtain ⟨p, hp, hc⟩ := hflat j x hx (Q * r)
    ⟨mul_pos hQ hr0, (lt_div_iff₀' hQ).mp hrT⟩
  let l : ι × U × Fin d := (j, ⟨y, hyU⟩, i)
  obtain ⟨g, hg, hge⟩ := hγ l r ⟨hr0, hr₁⟩
  obtain ⟨b, hb, hbe⟩ := hfg l r ⟨hr0, hr₂⟩
  obtain ⟨q, hq, hqe⟩ := hb.scalar
  simp only [Function.comp_apply, Real.norm_eq_abs, hqe] at hbe
  have H := hc.on_line hp (by positivity) hL.le y ((G.curves j).frame x (Pi.single i 1)) hg hq
    (γ := (G.curves j).arc y i) (r := r) (D := D * r ^ (1 + G.η)) (A := A * r ^ (s + G.η))
    (J := B * r ^ (s + G.η))
  rw [correction_scale hQ.le hr0] at H
  apply H
  intro t ht
  have he := hframe j x hxU y hyU r ⟨hr0, hr₀⟩ hyx i t ht
  obtain ⟨h₁, h₂, h₃⟩ := scaled_ball hr0 hr1.le hD hA hs G.pos hyx
    (((G.curves j).column_bound hxU i).trans (G.bounded j)) ht he (hge t ht)
  exact ⟨h₁, h₂, h₃, he, hge t ht, hbe t ht⟩

/-- The improved approximation holds on balls, with uniform constants
as the center and radius vary. -/
theorem patch_gain {f : ι → E → ℝ} (hf : G.Along f) {a : E} {ρ t₀ s : ℝ}
    (ha : ball a ρ ⊆ U) (ht : t₀ < ρ) (hs : 1 ≤ s) (h : FlatAt f a t₀ s) :
    ∃ (R C : ℝ) (N : ℕ) (P : ι → E → ℝ → E → ℝ), 0 < R ∧ R ≤ ρ - t₀ ∧
      ∀ j, PatchApprox (ball a t₀) (s + G.η) R C N (f j) (P j) := by
  obtain ⟨R, C, m, hR, hC, hline⟩ := G.line_gain hf ha ht hs h
  obtain ⟨A, hA, hint⟩ := exists_frame_bound (E := E) d m
  have hK := G.K_pos
  let b := min (R / G.K) (ρ - t₀)
  have hb₀ := lt_min (div_pos hR hK) (sub_pos.mpr ht)
  have approx (j : ι) (x : E) (hx : x ∈ ball a t₀) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) b) :
      ∃ p, PatchPolynomial (d * m) p ∧
        ∀ z ∈ ball x r, |f j z - p z| ≤ A * C * G.K ^ (s + G.η) * r ^ (s + G.η) := by
    have he : G.K * r ∈ Ioo (0 : ℝ) R :=
      ⟨mul_pos hK hr.1, (lt_div_iff₀' hK).mp (lt_min_iff.mp hr.2).1⟩
    have hxU := ha (ball_subset_ball ht.le hx)
    obtain ⟨p, hp, hb⟩ := hint ((G.curves j).frame x) x G.K (G.K * r) (C * (G.K * r) ^ (s + G.η))
      G.one_le (((G.curves j).bound x hxU).trans (G.bounded j))
      (((G.curves j).inv_bound x hxU).trans (G.bounded j)) he.1
      (mul_nonneg hC.le (Real.rpow_nonneg he.1.le _)) (f j) (hline j x hx _ he)
    rw [show 1 / G.K * (G.K * r) = r by field_simp, Real.mul_rpow hK.le hr.1.le] at hb
    exact ⟨p, hp, fun z hz ↦ (hb z hz).trans_eq (by ring)⟩
  choose! P hP hb using approx
  exact ⟨b, A * C * G.K ^ (s + G.η), d * m, P, hb₀, min_le_right _ _,
    fun j ↦ ⟨hb₀, by positivity, hP j, hb j⟩⟩

end SmoothDynamics.RankOne.FrameFamily
