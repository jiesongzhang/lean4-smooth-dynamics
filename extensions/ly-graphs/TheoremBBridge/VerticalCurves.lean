import TheoremBBridge.VerticalCone

/-!
# Plane graphs from actual center curves in a linear projection

A lifted center curve is parametrized by height. Its projected slope
and the variation of this slope along the curve follow by differentiation.
Transversality supplies the comparison with the line observation.
-/

open Filter MeasureTheory Set InvariantGraphs InvariantGraphs.CenterArc
open LedrappierYoung.StrongArc TopologicalSpace
open scoped Topology ContDiff NNReal

namespace LedrappierYoung.Vertical

noncomputable section

variable {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X ≃ X} {v : X → ℝ} {arc : X → ℝ → X} {P : CenterLift f v V}
    {u : V →L[ℝ] ℝ} {chart : ℝ × ℝ → X} {base : V} {ρ H t y : ℝ}

/-- A lifted center curve in the coordinates of a local disk. -/
structure CenterTrace (P : CenterLift f v V) (u : V →L[ℝ] ℝ) (base : V)
    (chart : ℝ × ℝ → X) (ρ H t y : ℝ) where
  γ : ℝ → V
  smooth : ContDiff ℝ 2 γ
  start : u (γ t - base) = y
  height : ∀ s ∈ Ioo (-2*ρ) (2*ρ), P.z (γ s - base) = s
  projected : ∀ s ∈ Ioo (-2*ρ) (2*ρ), P.proj (γ s) = chart (s,u (γ s - base))
  tangent : ∀ s ∈ Ioo (-2*ρ) (2*ρ), ∃ a : ℝ, a ≠ 0 ∧ deriv γ s = a • P.e (P.proj (γ s))
  curvature : ∀ s ∈ Ioo (-2*ρ) (2*ρ), ‖deriv (deriv γ) s‖ ≤ H

/-- A transverse strong graph in the same coordinates. -/
structure StrongTrace (arc : X → ℝ → X) (chart : ℝ × ℝ → X) (ρ H t y : ℝ) where
  pos : ℝ → ℝ
  signed : ℝ → ℝ
  start : pos y = t
  zero : signed y = 0
  tilt : ∀ b ∈ Icc (-ρ) ρ, ∃ a : ℝ, HasDerivAt pos a b ∧ |a| ≤ 1/3
  speed : ∀ b ∈ Icc (-ρ) ρ, ∃ a : ℝ, HasDerivAt signed a b ∧ |a| ≤ H
  eq_arc : ∀ b ∈ Icc (-ρ) ρ, chart (pos b,b) = arc (chart (t,y)) (signed b)

namespace CenterTrace

variable (C : CenterTrace P u base chart ρ H t y)

def ordinate (s : ℝ) : ℝ := u (C.γ s - base)

theorem slope_eq {s : ℝ} (hs : s ∈ Ioo (-2*ρ) (2*ρ)) :
    P.slope u (chart (s,C.ordinate s)) = u (deriv C.γ s) := by
  have hd := ((C.smooth.differentiable (by decide)) s).hasDerivAt.sub_const base
  have hz : P.z (deriv C.γ s) = 1 := by
    have h := P.z.hasFDerivAt.comp_hasDerivAt s hd
    have he : (⇑P.z ∘ (fun r => C.γ r - base)) =ᶠ[𝓝 s] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using C.height r hr
    exact (h.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id _)
  obtain ⟨a, _, ha⟩ := C.tangent s hs
  rw [ha, map_smul, smul_eq_mul] at hz
  rw [ordinate, ← C.projected s hs, CenterLift.slope, ha, map_smul, smul_eq_mul,
    div_eq_iff (P.transverse _)]
  rw [mul_right_comm, hz, one_mul]

theorem hasDeriv {s : ℝ} (hs : s ∈ Ioo (-2*ρ) (2*ρ)) :
    HasDerivAt C.ordinate (P.slope u (chart (s,C.ordinate s))) s := by
  rw [C.slope_eq hs]
  exact u.hasFDerivAt.comp_hasDerivAt s
    (((C.smooth.differentiable (by decide)) s).hasDerivAt.sub_const base)

theorem slope_deriv {s : ℝ} (hs : s ∈ Ioo (-2*ρ) (2*ρ)) :
    ∃ b : ℝ, HasDerivAt (fun r => P.slope u (chart (r,C.ordinate r))) b s ∧ |b| ≤ ‖u‖ * H := by
  have hd : ContDiff ℝ 1 (deriv C.γ) := C.smooth.deriv'
  have he : (fun r => P.slope u (chart (r,C.ordinate r))) =ᶠ[𝓝 s] u ∘ deriv C.γ := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using C.slope_eq hr
  have h := u.hasFDerivAt.comp_hasDerivAt s ((hd.differentiable one_ne_zero) s).hasDerivAt
  refine ⟨_, h.congr_of_eventuallyEq he, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (u.le_opNorm _).trans (mul_le_mul_of_nonneg_left (C.curvature _ hs) (norm_nonneg _))

end CenterTrace

end
end LedrappierYoung.Vertical
