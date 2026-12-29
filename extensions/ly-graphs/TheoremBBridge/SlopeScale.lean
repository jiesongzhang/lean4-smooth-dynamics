import TheoremBBridge.SlopeOscillation
import Mathlib.Basic.Real.Pointwise

/-!
# Scaling the angular limit for the graph metric

A uniform constant in the comparison with the graph metric does
not affect the exponent. The angular comparison itself is only
local. Set the test displacement to zero outside its domain.
-/

open Set Filter MeasureTheory InvariantGraphs InvariantGraphs.DOscillation
open InvariantGraphs.ExampleProjective
open scoped Topology Pointwise

namespace LedrappierYoung.StrongArc.AngleComparison

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Z N : Type} [MetricSpace X] [MetricSpace Z] [MetricSpace N]
    {E : X → H ≃L[ℝ] W} {line : X → Z} {φ : X → N} {f : X ≃ X} {t b θ : ℝ}
    (D : AngleComparison E line)

noncomputable def scaled (b : ℝ) (x y : X) : ℝ :=
  if dist x y ≤ D.r then (D.B * b)⁻¹ * dist (line x) (line y) else 0

theorem scaled_le (hb : 0 < b) (h : ∀ x y, centerChord E x y ≤ b * dist (φ x) (φ y))
    (x y : X) : D.scaled b x y ≤ dist (φ x) (φ y) := by
  rw [scaled]
  split
  · rename_i hxy
    apply (inv_mul_le_iff₀ (mul_pos (one_pos.trans_le D.hB) hb)).mpr
    rw [mul_assoc]
    exact (D.upper _ _ hxy).trans
      (mul_le_mul_of_nonneg_left (h x y) (zero_le_one.trans D.hB))
  · exact dist_nonneg

theorem scaled_eq (hb : 0 < b) (x : X) {r : ℝ} (hr : r ≤ D.r) :
    angleOsc (fun y ρ => leafBall f t ρ y) (D.scaled b) x r =
      (D.B * b)⁻¹ * arcOsc f t line x r := by
  let S := (fun y => dist (line x) (line y)) '' leafBall f t r x
  have he : D.scaled b x '' leafBall f t r x = (D.B * b)⁻¹ • S := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_, ⟨y,hy,rfl⟩, (ite_eq_left ((leafBall_dist_lt hy).le.trans hr)).symm⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨y,hy,ite_eq_left ((leafBall_dist_lt hy).le.trans hr)⟩
  unfold angleOsc
  rw [he, Real.sSup_smul_of_nonneg
    (inv_nonneg.mpr (mul_pos (one_pos.trans_le D.hB) hb).le)]
  rfl

theorem scaled_tendsto (hb : 0 < b) (hθ : 0 < θ) {x : X}
    (hx : Tendsto (fun r => Real.log (arcOsc f t line x r) / Real.log r)
      (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun r => Real.log (angleOsc (fun y ρ => leafBall f t ρ y) (D.scaled b) x r) /
      Real.log r) (𝓝[>] 0) (𝓝 θ) := by
  have hc := Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log (D.B * b)⁻¹)
  have hl := hc.add hx
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [hx.eventually_const_lt hθ, Ioo_mem_nhdsGT D.hr] with r hn hr
  have hn' : arcOsc f t line x r ≠ 0 := by
    intro he
    simp only [he, Real.log_zero, zero_div, lt_self_iff_false] at hn
  rw [D.scaled_eq hb _ hr.2.le, Real.log_mul
    (inv_pos.mpr (mul_pos (one_pos.trans_le D.hB) hb)).ne' hn', add_div]

variable [MeasurableSpace X] {μ : Measure X}

include D in
theorem scaled_limit (hb : 0 < b) (h : ∀ x y, centerChord E x y ≤ b * dist (φ x) (φ y))
    (hθ : 0 < θ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (arcOsc f t line x r) / Real.log r)
      (𝓝[>] 0) (𝓝 θ)) :
    ∃ angle : X → X → ℝ, (∀ x y, angle x y ≤ dist (φ x) (φ y)) ∧
      (∀ x, 0 ≤ angle x x) ∧
      ∀ᵐ x ∂μ, Tendsto (fun r => Real.log (angleOsc (fun y ρ => leafBall f t ρ y) angle x r) /
        Real.log r) (𝓝[>] 0) (𝓝 θ) := by
  exact ⟨D.scaled b, D.scaled_le hb h, fun x => by simp [scaled],
    hlim.mono fun _ hx => D.scaled_tendsto hb hθ hx⟩

end LedrappierYoung.StrongArc.AngleComparison
