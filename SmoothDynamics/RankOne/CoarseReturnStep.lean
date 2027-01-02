/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.CoarseLeafHolder
public import SmoothDynamics.RankOne.CoarseForward
public import SmoothDynamics.RankOne.CoarsePeriodicAtlas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the contracting step on an original leaf

The stable atlas gives forward closeness near each center. Chord
contraction and the first derivatives of the immersed leaves give a
single iterate contracting in all charts, without an adapted metric.
-/

@[expose] public section

open Bundle Filter Function Set Topology Metric
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse

variable {X J : Type*} [MetricSpace X] [NormedAddCommGroup J]
    {p : X → J → X} {F : X → X}

/-- A finite number of initial iterates requires only continuity at zero. -/
theorem StableAtlas.forward_close (P : StableAtlas F p) (hc : Continuous F) (x : X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 (0 : J), ∀ j : ℕ, dist (F^[j] (p x u)) (F^[j] x) < δ := by
  obtain ⟨N, hn⟩ := eventually_atTop.1 (P.approach 1 one_pos δ hδ)
  have hi : ∀ᶠ u in 𝓝 (0 : J), ∀ j ∈ Finset.range N, dist (F^[j] (p x u)) (F^[j] x) < δ := by
    refine (eventually_all_finset _).mpr (fun j _ ↦ ?_)
    have h : Continuous (p x) := P.joint.comp (continuous_const.prodMk continuous_id)
    have h' : Continuous (fun u ↦ dist (F^[j] (p x u)) (F^[j] x)) :=
      ((hc.iterate j).comp h).dist continuous_const
    exact h'.continuousAt.eventually (gt_mem_nhds (by simpa only [P.zero, dist_self] using hδ))
  filter_upwards [hi, ball_mem_nhds (0 : J) one_pos] with u hu hu' j
  rcases lt_or_ge j N with hj | hj
  · exact hu j (Finset.mem_range.mpr hj)
  · rw [dist_comm]
    rw [mem_ball, dist_zero_right] at hu'
    exact hn j hj x u hu'.le

variable [CompactSpace X] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {E H W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : X ≃ₘ⟮I, I⟯ X}

/-- Every sufficiently small disk may depend on the center, but the time
and norm bound are independent of the center. -/
theorem contracting_step (hg : IsAnosov I g) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x))
    (P : StableAtlas g.toEquiv p) (Q : ObservedLeaves (fun x ↦ e ∘ p x))
    (K : Marking X Z J) (A : ℕ → Z ≃L[ℝ] Z)
    (h : ∀ n : ℕ, Acts K p (g.toEquiv^[n]) (A n)) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ‖fderiv ℝ (K.change (g.toEquiv^[n]) (A n) x) 0‖ < 1 := by
  obtain ⟨m, δ, hm, hδ, hch⟩ := contracting_chords hg he hi
  obtain ⟨C, hC, hl⟩ := lower_chord Q.joint Q.diff Q.derivative Q.immersion Q.injective 1
  obtain ⟨D, hD, hu⟩ := Q.lipschitz 1 one_pos
  obtain ⟨j, hj, hj'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (gt_mem_nhds (one_div_pos.mpr (mul_pos hC hD))))).exists
  let n := m * j
  refine ⟨n, Nat.mul_pos hm hj, fun x ↦ ?_⟩
  let c := K.change (g.toEquiv^[n]) (A n) x
  have hc : c 0 = 0 := K.change_zero _ _ _
  have hb : C * D * (1 / 2 : ℝ) ^ j < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (mul_pos hC hD)).mp hj'
  apply lt_of_le_of_lt _ hb
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  have hc' : ∀ᶠ u in 𝓝 (0 : J), c u ∈ ball 0 1 := by
    have ht : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [hc] using c.continuous.tendsto 0
    exact ht.eventually (ball_mem_nhds _ one_pos)
  have hclose := P.forward_close (show Continuous g.toEquiv from g.continuous) x hδ
  filter_upwards [hclose, hc', ball_mem_nhds (0 : J) one_pos] with u hcl hv hw
  rw [mem_ball, dist_zero_right] at hv hw
  have h₁ := hu x u hw.le 0 (by simp)
  rw [comp_apply, comp_apply, P.zero, sub_zero, Real.rpow_one, ← dist_eq_norm] at h₁
  have h₂ := hl (g.toEquiv^[n] x) (c u) hv.le 0 (by simp)
  have act : g.toEquiv^[n] (p x u) = p (g.toEquiv^[n] x) (c u) := (h n).chart x u
  rw [comp_apply, comp_apply, P.zero, sub_zero, ← act, ← dist_eq_norm] at h₂
  change ‖c u - c 0‖ ≤ _
  rw [hc, sub_zero, sub_zero]
  have h₃ := (hch _ _ hcl j).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  exact h₂.trans ((mul_le_mul_of_nonneg_left h₃ hC.le).trans_eq (by ring))

end SmoothDynamics.RankOne.Coarse
