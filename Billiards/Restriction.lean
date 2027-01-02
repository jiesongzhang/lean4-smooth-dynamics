module

public import Billiards.OpticsCauchy
public import Billiards.Intervals

/-!
# Restriction of the disk estimates to physical heights

Complex derivatives are taken before restriction. Real differentiation of
the resulting graph gives the real part of the same complex derivative.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Topology
open Filter Metric
namespace Billiards.Gluing
open Coding Optics

def traceReal (P : ℂ → ℂ) (x : ℝ) := (P x).re

theorem real_iterate (P : ℂ → ℂ) (y : ℝ) (hp : AnalyticAt ℂ P (y:ℂ)) (n : ℕ) :
    iteratedDeriv n (traceReal P) y = (iteratedDeriv n P y).re := by
  induction n generalizing P with
  | zero => simp [traceReal]
  | succ n ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',← ih (deriv P) hp.deriv]
    have e : deriv (traceReal P) =ᶠ[𝓝 y] traceReal (deriv P) := by
      have ev : ∀ᶠ z : ℝ in 𝓝 y, AnalyticAt ℂ P (z:ℂ) :=
        Complex.continuous_ofReal.continuousAt.eventually hp.eventually_analyticAt
      filter_upwards [ev] with z hz
      exact hz.differentiableAt.hasDerivAt.real_of_complex.deriv
    exact e.iteratedDeriv_eq n

theorem distance_left (I : Beam) {x : ℝ} (hx : x ∈ I.enlarged) :
    ‖(x:ℂ) - I.left‖ ≤ 5 * I.width / 4 := by
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  change I.lower ≤ x ∧ x ≤ I.upper at hx
  unfold Beam.lower Beam.upper at hx
  constructor <;> linarith [hx.1,hx.2,I.pos]

theorem analytic_unscale (P : ℂ → ℂ) (hp : ∀ z, ‖z‖ < 2 → DifferentiableAt ℂ P z)
    (I : Beam) {x : ℝ} (hx : x ∈ I.enlarged) :
    AnalyticAt ℂ (unscale P (I.left:ℂ) I.width) (x:ℂ) := by
  have h : ‖((x:ℂ) - I.left)/(I.width:ℂ)‖ < 2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos I.pos,div_lt_iff₀ I.pos]
    linarith [distance_left I hx,I.pos]
  let g : ℂ → ℂ := fun z ↦ (z - I.left)/(I.width:ℂ)
  have hd : Differentiable ℂ g := (differentiable_id.sub_const _).div_const _
  have ha : AnalyticAt ℂ P (g ↑x) :=
    DifferentiableOn.analyticAt (s := ball 0 2)
      (fun z hz ↦ (hp z (by simpa [mem_ball] using hz)).differentiableWithinAt)
      (isOpen_ball.mem_nhds (by simpa [mem_ball,g] using h))
  exact ha.comp (hd.analyticAt _)

end Billiards.Gluing
