import TheoremBBridge.VerticalNear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Metric control from immersion at a single point

An injective derivative from a finite dimensional parameter space has
a bounded inverse on its range. The strict derivative approximation
preserves the lower bound in a neighborhood.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff NNReal

private theorem lower_of_immersion {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ E]
    {g : E → W} {x : E} (h : ContDiffAt ℝ 1 g x)
    (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ K : ℝ≥0, ∃ S ∈ 𝓝 x, ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ K * dist (g p) (g q) := by
  let A := fderiv ℝ g x
  obtain ⟨K,hK,hA⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  obtain ⟨c,hc,hc'⟩ := exists_between (inv_pos.mpr hK)
  obtain ⟨S,hS,hS'⟩ := (h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero).approximates_deriv_on_nhds (.inr hc)
  have ha : AntilipschitzWith K A := hA
  have hb : AntilipschitzWith (K⁻¹ - c)⁻¹ (S.domRestrict g) := by
    convert! (ha.domRestrict S).add_lipschitzWith hS'.lipschitzWith_sub hc'
    simp [domRestrict, A]
  exact ⟨_, S,hS,fun p hp q hq => hb.le_mul_dist (⟨p,hp⟩ : S) ⟨q,hq⟩⟩

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) 1 M]
    [RiemannianBundle TX(3,M)] [IsContinuousRiemannianBundle E(3) TX(3,M)]
    [IsRiemannianManifold I(3) M]

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

theorem chart_inverse_bound {g : ℝ × ℝ → M}
    (hs : ContMDiffAt A I(3) 1 g 0)
    (hi : Function.Injective (mfderiv A I(3) g 0)) :
    ∃ L : ℝ≥0, ∃ S ∈ 𝓝 (0 : ℝ × ℝ), ∀ p ∈ S, ∀ q ∈ S,
      dist p q ≤ L * dist (g p) (g q) := by
  let h := writtenInExtChartAt A I(3) 0 g
  have hd : ContDiffAt ℝ 1 h 0 := by
    have hu := (contMDiffAt_iff.mp hs).2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hu
    exact hu
  rw [(hs.mdifferentiableAt one_ne_zero).mfderiv_abuse,
    ModelWithCorners.range_eq_univ, fderivWithin_univ] at hi
  obtain ⟨K,S,hS,hK⟩ := lower_of_immersion hd hi
  obtain ⟨U,hU,_,B,hB,hbound⟩ := riemannian_chart (d := 3) (g 0)
  refine ⟨⟨K*B, by positivity⟩, S ∩ g ⁻¹' U, inter_mem hS (hs.continuousAt hU), ?_⟩
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
  exact (hK _ hp _ hq).trans ((mul_le_mul_of_nonneg_left
    (hbound _ hp' _ hq').1 K.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)

end
end LedrappierYoung.Vertical
