module

public import Billiards.RestartAnalyticRay

/-!
# A fixed finite number of reflections cannot give a parallel family

At a tangent supporting line, strict convexity forces the whole finite
polygon to collapse to its contact point. Each of its finitely many
normal jumps then decreases the velocity component along the limiting
outward normal. The limiting velocity is the initial velocity, so the
outgoing velocity cannot be constant on the secant interval.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Optics Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O : Oval E} {p q v : E}

theorem strict_max (hp : p ∈ frontier O.body) (hq : q ∈ O.body) (h : q ≠ p) :
    ⟪q, O.normal p⟫_ℝ < ⟪p, O.normal p⟫_ℝ := by
  have hm := O.strict.openSegment_subset (O.boundary_inside hp) hq h.symm
    (show ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ openSegment ℝ p q from
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩)
  have hs := O.strict_support hp hm
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hs
  linarith

theorem converge_to_support (hp : p ∈ frontier O.body) {z : ℕ → E}
    (hz : ∀ k, z k ∈ O.body)
    (h : Tendsto (fun k => ⟪z k, O.normal p⟫_ℝ) atTop (𝓝 ⟪p, O.normal p⟫_ℝ)) :
    Tendsto z atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := O.body ∩ {u : E | ε ≤ dist u p}
  have hc : IsCompact K :=
    O.compact.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases hk : K.Nonempty
  · have hf : Continuous (fun u : E => ⟪u, O.normal p⟫_ℝ) :=
      continuous_id.inner continuous_const
    obtain ⟨u, hu, high⟩ := hc.exists_isMaxOn hk hf.continuousOn
    have hd : ε ≤ dist u p := hu.2
    have he := strict_max hp hu.1 (dist_pos.mp (hε.trans_le hd))
    filter_upwards [h.eventually (lt_mem_nhds he)] with k ha
    exact lt_of_not_ge fun b => ha.not_ge (high (show z k ∈ K from ⟨hz k, b⟩))
  · exact Eventually.of_forall fun k => lt_of_not_ge fun b => hk ⟨z k, hz k, b⟩

namespace Rays.Grazing

variable {B : Rays O v} (G : B.Grazing)

theorem normal_limit (n : ℕ)
    (h : Tendsto (fun k => B.p (n+1) (G.x k)) atTop (𝓝 G.top)) :
    Tendsto (fun k => O.normal (B.p (n+1) (G.x k))) atTop (𝓝 (O.normal G.top)) := by
  apply (O.continuous G.top G.contact).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun k => B.wall _ _ (G.inside k)⟩

theorem small_jump (n : ℕ)
    (hu : Tendsto (fun k => B.u n (G.x k)) atTop (𝓝 v)) :
    Tendsto (fun k => B.d n (G.x k) * ⟪B.u n (G.x k), O.normal G.top⟫_ℝ)
      atTop (𝓝 0) := by
  cases n with
  | zero =>
    have h : (fun k => B.d 0 (G.x k) * ⟪B.u 0 (G.x k), O.normal G.top⟫_ℝ) =
        fun _ => (0:ℝ) := by
      funext k
      rw [B.initial _ (G.inside k), G.tangent, mul_zero]
    rw [h]
    exact tendsto_const_nhds
  | succ n =>
    obtain ⟨C, hC⟩ := B.bounded_flights
    have h : Tendsto (fun k => ⟪B.u (n+1) (G.x k), O.normal G.top⟫_ℝ) atTop
        (𝓝 ⟪v, O.normal G.top⟫_ℝ) := hu.inner tendsto_const_nhds
    rw [G.tangent] at h
    have hc := h.abs.const_mul C
    rw [abs_zero, mul_zero] at hc
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hc
    simp only [sub_zero, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC n _ (G.inside k)) (abs_nonneg _)

theorem limits (n : ℕ) :
    Tendsto (fun k => ⟪B.p n (G.x k), O.normal G.top⟫_ℝ) atTop
      (𝓝 ⟪G.top, O.normal G.top⟫_ℝ) ∧
    Tendsto (fun k => B.u n (G.x k)) atTop (𝓝 v) := by
  induction n with
  | zero =>
    refine ⟨G.height, ?_⟩
    have h : (fun k => B.u 0 (G.x k)) = fun _ => v :=
      funext fun k => B.initial _ (G.inside k)
    rw [h]
    exact tendsto_const_nhds
  | succ n ih =>
    obtain ⟨hs, hu⟩ := ih
    have h := hs.add (G.small_jump n hu)
    rw [add_zero] at h
    have he : Tendsto (fun k => ⟪B.p (n+1) (G.x k), O.normal G.top⟫_ℝ) atTop
        (𝓝 ⟪G.top, O.normal G.top⟫_ℝ) := by
      refine h.congr' (Eventually.of_forall fun k => ?_)
      dsimp only
      rw [B.step _ _ (G.inside k), inner_add_left, real_inner_smul_left]
    have hp := converge_to_support G.contact
      (fun k => O.boundary_inside (B.wall n _ (G.inside k))) he
    have hn := G.normal_limit n hp
    have hd : Tendsto (fun k => ⟪B.u n (G.x k), O.normal (B.p (n+1) (G.x k))⟫_ℝ)
        atTop (𝓝 ⟪v, O.normal G.top⟫_ℝ) := hu.inner hn
    have hf := hu.sub ((hd.const_mul 2).smul hn)
    rw [G.tangent, mul_zero, zero_smul, sub_zero] at hf
    exact ⟨he, hf.congr' (Eventually.of_forall fun k => (B.reflect n _ (G.inside k)).symm)⟩

theorem near_normal (n : ℕ) :
    ∀ᶠ k in atTop, 0 < ⟪O.normal (B.p (n+1) (G.x k)), O.normal G.top⟫_ℝ := by
  have hp := converge_to_support G.contact
    (fun k => O.boundary_inside (B.wall n _ (G.inside k))) (G.limits (n+1)).1
  have h : Tendsto (fun k => ⟪O.normal (B.p (n+1) (G.x k)), O.normal G.top⟫_ℝ)
      atTop (𝓝 ⟪O.normal G.top, O.normal G.top⟫_ℝ) :=
    (G.normal_limit n hp).inner tendsto_const_nhds
  apply h.eventually
  exact lt_mem_nhds (by rw [real_inner_self_eq_norm_sq, O.unit _ G.contact]; norm_num)

theorem decrease (n : ℕ) :
    ∀ᶠ k in atTop, ⟪B.u (n+1) (G.x k), O.normal G.top⟫_ℝ <
      ⟪B.u n (G.x k), O.normal G.top⟫_ℝ := by
  filter_upwards [G.near_normal n] with k hk
  rw [B.reflect _ _ (G.inside k), bounce, inner_sub_left, real_inner_smul_left]
  exact sub_lt_self _ (mul_pos (mul_pos (by norm_num) (B.incoming n _ (G.inside k))) hk)

theorem turned (n : ℕ) :
    ∀ᶠ k in atTop, ⟪B.u (n+1) (G.x k), O.normal G.top⟫_ℝ < 0 := by
  induction n with
  | zero =>
    filter_upwards [G.decrease 0] with k hk
    rwa [B.initial _ (G.inside k), G.tangent] at hk
  | succ n ih =>
    filter_upwards [G.decrease (n+1), ih] with k h k' using h.trans k'

include G in
theorem nonconstant {n : ℕ} (hn : 0 < n) (w : E) :
    ¬ Set.EqOn (B.u n) (fun _ => w) B.J := by
  intro h
  have hw : Tendsto (fun k => B.u n (G.x k)) atTop (𝓝 w) := by
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun k => (h (G.inside k)).symm)
  have ev := tendsto_nhds_unique hw (G.limits n).2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨k, hk⟩ := (G.turned i).exists
  have e : B.u (i+1) (G.x k) = v := (h (G.inside k)).trans ev
  rw [e, G.tangent] at hk
  exact lt_irrefl _ hk

end Rays.Grazing
end Billiards.AnalyticObstruction
