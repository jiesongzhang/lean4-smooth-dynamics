import PesinBridge.Tube
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Intrinsic balls on a fast leaf

Lengths are computed with the ambient Riemannian metric. Use paths on
the unit interval of Lipschitz constant strictly smaller than the radius.
The path must be continuous in the topology of backward tubes, ruling
out any change of branch of an immersed leaf.
-/

open Set Filter Topology Metric

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] {f : X ≃ X} {t r r' : ℝ} {x y : X}

/-- The open intrinsic ball defined by rectifiable, Lipschitz-parametrized
paths with the topology of the immersed leaf. -/
def leafBall (f : X ≃ X) (t r : ℝ) (x : X) : Set X :=
  {y | ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    (∃ L : ℝ, 0 ≤ L ∧ L < r ∧ ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
       dist (γ u) (γ v) ≤ L * dist u v) ∧
    ∀ u ∈ Icc (0:ℝ) 1, ∀ R > 0, ∀ᶠ v in 𝓝[Icc (0:ℝ) 1] u, γ v ∈ Tube f t R (γ u)}

theorem leafBall_mono (h : r ≤ r') : leafBall f t r x ⊆ leafBall f t r' x := by
  rintro y ⟨γ, h₀, h₁, ⟨L,hL,hl,hle⟩,hc⟩
  exact ⟨γ,h₀,h₁,⟨L,hL,hl.trans_le h,hle⟩,hc⟩

theorem leafBall_dist_lt (h : y ∈ leafBall f t r x) : dist x y < r := by
  obtain ⟨γ, rfl, rfl, ⟨L,_,hl,hle⟩,_⟩ := h
  have hb := hle 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  simpa using hb.trans_lt (show L * dist (0:ℝ) 1 < r by simpa using hl)

theorem mem_leafBall_self (h : 0 < r) : x ∈ leafBall f t r x := by
  refine ⟨fun _ => x, rfl, rfl, ⟨0, le_rfl,h,by simp⟩,?_⟩
  intro u hu R hR
  exact Eventually.of_forall fun v i => by simp only [dist_self]; positivity

theorem leafBall_path (h : y ∈ leafBall f t r x) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧
      (∀ u ∈ Icc (0:ℝ) 1, γ u ∈ leafBall f t r x) ∧
      ∀ u ∈ Icc (0:ℝ) 1, ∀ R > 0, ∀ᶠ v in 𝓝[Icc (0:ℝ) 1] u, γ v ∈ Tube f t R (γ u) := by
  obtain ⟨γ,hx,hy,⟨L,hL,hl,hle⟩,hc⟩ := h
  have hlip : LipschitzOnWith ⟨L,hL⟩ γ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul hle
  refine ⟨γ,hx,hy,hlip.continuousOn,?_,hc⟩
  intro u hu
  have hm : MapsTo (fun v => u * v) (Icc (0:ℝ) 1) (Icc 0 1) :=
    fun v hv => ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_left hv.1 hu.2).trans hv.2⟩
  refine ⟨fun v => γ (u*v), by simpa, by simp, ⟨L,hL,hl,?_⟩,?_⟩
  · intro v hv w hw
    refine (hle _ (hm hv) _ (hm hw)).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hu.1,
      dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  · intro v hv R hR
    have hcont : ContinuousWithinAt (fun w : ℝ => u*w) (Icc 0 1) v :=
      (continuous_const.mul continuous_id).continuousWithinAt
    exact (hcont.tendsto_nhdsWithin hm).eventually (hc _ (hm hv) R hR)

theorem leafBall_preconnected (h : y ∈ leafBall f t r x) :
    ∃ D ⊆ leafBall f t r x, IsPreconnected D ∧ x ∈ D ∧ y ∈ D := by
  obtain ⟨γ,h₀,h₁,hc,hd,_⟩ := leafBall_path h
  refine ⟨γ '' Icc 0 1, image_subset_iff.mpr hd, isPreconnected_Icc.image _ hc, ?_, ?_⟩
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, h₀⟩
  · exact ⟨1, right_mem_Icc.mpr zero_le_one, h₁⟩

end InvariantGraphs
