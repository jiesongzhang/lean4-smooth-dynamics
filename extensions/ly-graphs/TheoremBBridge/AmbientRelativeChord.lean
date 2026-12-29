import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TheoremBBridge.AmbientRelativeFrame

/-!
# Uniform coefficients for local chord estimates

The neighbourhood can shrink with the time of the observation. The
coefficient of its image distance is uniform over all times.
-/

open MeasureTheory Set Metric Filter Bundle Manifold
open SmoothDynamics.Frame
open scoped Topology NNReal

namespace LedrappierYoung

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," X ")" => (fun x : X => TangentSpace I(d) x)

variable {n d m : ℕ} {Y X : Type}
    [MetricSpace Y] [MeasurableSpace Y] [ChartedSpace V(n) Y] [IsManifold I(n) 1 Y]
    [RiemannianBundle TX(n,Y)]
    [MetricSpace X] [MeasurableSpace X] [ChartedSpace V(d) X] [IsManifold I(d) 1 X]
    [RiemannianBundle TX(d,X)]

noncomputable section


variable {a : Choice n Y} {b : Choice d X} {U : Y → Set Y} {W : X → Set X} {A B : ℝ}

theorem MetricPatches.frame_dist (P : MetricPatches a U A) :
    ∃ D > 0, ∀ z : Y, ∃ O ∈ 𝓝 z, ContinuousOn (framePoint a z) O ∧
      ∀ x ∈ O, ∀ y ∈ O, dist x y ≤ D * ‖framePoint a z x - framePoint a z y‖ := by
  obtain ⟨C,hC,hc⟩ := a.bound
  refine ⟨A*C,mul_pos P.size hC,fun z => ⟨U (a.pick z),
    (P.opens _).mem_nhds (P.core _ (a.hit _)),?_,?_⟩⟩
  · exact (a.e z).symm.continuous.comp_continuousOn
      (((chartAt V(n) (a.pick z)).continuousOn.mono (P.fits _)).sub continuousOn_const)
  intro x hx y hy
  refine (P.bounds _ (a.sel z) x hx y hy).2.trans ?_
  rw [framePoint_sub,mul_assoc,dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ P.size.le
  have h := (a.e z).toContinuousLinearMap.le_of_opNorm_le (hc z).1
    ((a.e z).symm (chartAt V(n) (a.pick z) x - chartAt V(n) (a.pick z) y))
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h

theorem MetricPatches.frame_image (P : MetricPatches a U A) (Q : MetricPatches b W B) :
    ∃ D > 0, ∀ g : Y → X, ContMDiff I(n) I(d) 1 g → ∀ z : Y, ∀ ε > 0, ∃ O ∈ 𝓝 z,
      ∀ x ∈ O, ∀ y ∈ O,
      ‖mfderiv I(n) I(d) g z (framePoint a z x - framePoint a z y)‖ ≤
        D * dist (g x) (g y) + ε * dist x y := by
  obtain ⟨C,hC,hc⟩ := b.bound
  refine ⟨C*B,mul_pos hC Q.size,fun g hg z ε hε => ?_⟩
  let r : ℝ≥0 := ⟨ε/(C*A), (div_pos hε (mul_pos hC P.size)).le⟩
  have hr : 0 < r := div_pos hε (mul_pos hC P.size)
  obtain ⟨D,hD,happrox⟩ :=
    (strict_chart_matrix a b hg z).approximates_deriv_on_nhds (Or.inr hr)
  let e := chartAt V(n) (a.pick z)
  let f := chartAt V(d) (b.pick (g z))
  have hz : z ∈ e.source := P.fits _ (P.core _ (a.hit _))
  refine ⟨U (a.pick z) ∩ g ⁻¹' W (b.pick (g z)) ∩ e ⁻¹' D,
    inter_mem (inter_mem ((P.opens _).mem_nhds (P.core _ (a.hit _)))
      ((hg.continuous.continuousAt) ((Q.opens _).mem_nhds (Q.core _ (b.hit _)))))
      ((e.continuousAt hz) hD),?_⟩
  rintro x ⟨⟨hx,hx'⟩,hxe⟩ y ⟨⟨hy,hy'⟩,hye⟩
  let v := e x - e y
  have h : ‖f (g x) - f (g y) - mat a b g z v‖ ≤ r * ‖v‖ := by
    have h := happrox (e x) hxe (e y) hye
    change ‖f (g (e.symm (e x))) - f (g (e.symm (e y))) - mat a b g z v‖ ≤ r * ‖v‖ at h
    rwa [e.left_inv (P.fits _ hx),e.left_inv (P.fits _ hy)] at h
  have h₁ : ‖mat a b g z v‖ ≤ ‖f (g x)-f (g y)‖ + r * ‖v‖ := by
    rw [norm_sub_rev] at h
    linarith only [norm_sub_norm_le (mat a b g z v) (f (g x)-f (g y)),h]
  have h₂ : ‖v‖ ≤ A * dist x y := by
    simpa only [v,e,←dist_eq_norm] using (P.bounds _ (a.sel z) x hx y hy).1
  have h₃ : ‖f (g x) - f (g y)‖ ≤ B * dist (g x) (g y) := by
    rw [← dist_eq_norm]
    exact (Q.bounds _ (b.sel _) _ hx' _ hy').1
  have hinv : (b.e (g z)).symm.toContinuousLinearMap (mat a b g z v) =
      mfderiv I(n) I(d) g z (framePoint a z x - framePoint a z y) := by
    rw [framePoint_sub]
    simp only [mat,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [←hinv]
  refine ((b.e _).symm.toContinuousLinearMap.le_of_opNorm_le (hc _).2 _).trans ?_
  refine (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₃
    (mul_le_mul_of_nonneg_left h₂ r.coe_nonneg))) hC.le).trans_eq ?_
  have hε' : (r:ℝ) * (C*A) = ε := div_mul_cancel₀ _ (mul_pos hC P.size).ne'
  linarith only [congrArg (fun t => t * dist x y) hε']

end
end LedrappierYoung
