/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseScale
public import SmoothDynamics.RankOne.ShortContraction
import Mathlib.Tactic.Positivity

/-!
# A short contraction on the new plaques

Only one contracting step is required on the full plaques. The exponent
of the power used for a child absorbs the bounds of its row and its
parametrization. A common dilation restores the unit source disk.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace SmoothDynamics.RankOne.Coarse

variable {X E J W : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R : ℕ → X → E → E} {i N : ℕ} {v : X → E → E} {p : X → E → X}
    {e : X → W} {F : Equiv.Perm X}

/-- A fixed contraction expressed only on the full stable plaques.
B is a smooth extension of its inverse in the observation space. -/
structure Forward (e : X → W) (p : X → E → X) (R : ℕ → X → E → E)
    (N : ℕ) (F : Equiv.Perm X) where
  c : X → E → E
  q : ℝ
  step : Step R N F c q
  small : q < 1
  covers : ∀ᶠ z in 𝓝 (0 : E), ∀ x, F (p x z) = p (F x) (c x z)
  B : W → W
  extension : ∀ x, B (e (F x)) = e x
  outer : ∀ x, ContDiffAt ℝ ∞ B (e x)

namespace Forward

variable (D : Forward e p R N F)

theorem covers_power (n : ℕ) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ x, F^[n] (p x z) = p (F^[n] x) (along F D.c n x z) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ _ ↦ rfl
  | succ n ih =>
    filter_upwards [ih, (D.step.power n).germ.small D.covers] with z hz hc
    intro x
    rw [iterate_succ_apply', hz, hc x _, iterate_succ_apply']
    rfl

theorem extension_power (n : ℕ) (x : X) : D.B^[n] (e (F^[n] x)) = e x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' F, iterate_succ_apply, D.extension, ih]

theorem outer_power (n : ℕ) (x : X) : ContDiffAt ℝ ∞ D.B^[n] (e x) := by
  induction n generalizing x with
  | zero => exact contDiffAt_id
  | succ n ih =>
    have h : D.B (e x) = e (F.symm x) := by simpa using D.extension (F.symm x)
    have hd : ContDiffAt ℝ ∞ D.B^[n] (D.B (e x)) := by rw [h]; exact ih _
    exact hd.comp _ (D.outer x)

include D in
/-- A single power works for all sufficiently small chart radii, on
one slope at every center. -/
theorem short (S : Slice R i v J) (hi : i < N) :
    ∃ n : ℕ, ∀ᶠ a : ℝ in 𝓝[>] 0, Nonempty (ShortContraction e (S.plaque p a) (F ^ n)) := by
  obtain ⟨K, hK, hk⟩ := S.frame.lower
  obtain ⟨L, hL, hl⟩ := S.regular.derivative_bound
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (mul_pos hK hL)) D.small
  let c := along F D.c n
  let f := S.induced F^[n] c
  have h := D.step.power n
  have hf : Leafwise f := S.regular_induced _ h.germ.leafwise
  have hq : K * (D.q ^ n * L) < 1 := by
    rw [← mul_assoc, mul_comm K, mul_assoc]
    exact (lt_div_iff₀ (mul_pos hK hL)).mp hn
  have hder : ∀ᶠ z in 𝓝 (0 : J), ∀ x,
      ‖fderiv ℝ (f x) z‖ ≤ K * (D.q ^ n * L) :=
    S.first_induced _ h.germ.leafwise h.first hl hk
  have he : ∀ᶠ z in 𝓝 (0 : J), ∀ x,
      F^[n] (p x (S.param x z)) = p (F^[n] x) (S.param (F^[n] x) (f x z)) := by
    filter_upwards [S.regular.small (D.covers_power n),
      S.transfer hi h.germ.leafwise h.transport] with z hz ht
    intro x
    exact (hz x x).trans (congrArg (p (F^[n] x)) (ht x).symm)
  refine ⟨n, ?_⟩
  filter_upwards [self_mem_nhdsWithin, scaled_eventually hder, scaled_eventually he,
    hf.rescaled_disks] with a ha hd he' hu
  have ha' : 0 < a := ha
  refine ⟨rescaled f a, D.B^[n], K * (D.q ^ n * L), mul_pos hK (mul_pos h.pos hL), hq,
    hu.zero, hu.smooth, ?_, hu.bounds, ?_, ?_, D.outer_power n⟩
  · intro x z hz
    rw [rescaled_derivative ha']
    exact hd z hz x
  · intro x z hz
    simp only [Equiv.Perm.coe_pow, Slice.plaque, rescaled, smul_inv_smul₀ ha'.ne']
    exact he' z hz x
  · intro x
    rw [Equiv.Perm.coe_pow]
    exact D.extension_power n x

end Forward


end SmoothDynamics.RankOne.Coarse
