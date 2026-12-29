import TheoremBBridge.AmbientRelativePatch
import TheoremBBridge.AmbientRelativeChord
import SmoothDynamicsErgodic.Orbit

/-!
# Passing from a tangent estimate to a relative centre chart

The forward and backward endpoint maps are differentiated at a single
fixed time. The error terms in their three chord estimates can be made
arbitrarily small by restricting to an open neighbourhood.
-/

open MeasureTheory Set Metric Filter Bundle Manifold
open InvariantGraphs.TwoSided.Counting SmoothDynamics.Frame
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


private theorem absorb_chords {x p q d e D C r B K ε : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hD : 0 < D) (hC : 0 < C) (hr : 0 < r) (hB : 0 < B) (hK : 0 < K)
    (he : ε * (2 * D * (C+r)) = 1)
    (h : x ≤ D * (C * (p + (B * q + ε * x)) +
      r * max (K * d + ε * x) (K * e + ε * x))) :
    x ≤ (2*D*C*(B+1)) * (p+q) + (2*D*K) * r * max d e := by
  have hm : max (K * d + ε * x) (K * e + ε * x) ≤ K * max d e + ε * x :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le) le_rfl)
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hK.le) le_rfl)
  have hn : 0 ≤ 2 * D * C * (B*p+q) := by positivity
  linarith only [h,mul_le_mul_of_nonneg_left hm (mul_pos hD hr).le,
    congrArg (fun t => t*x) he,hn]


variable {a : Choice n Y} {U : Y → Set Y} {A B D K r C : ℝ}
    {F : Y ≃ᵐ Y} {proj : Y → X} {ν : Measure Y}

omit [MeasurableSpace X] [IsManifold I(d) 1 X] in
theorem frame_compare
    (hD : 0 < D) (hB : 0 < B) (hK : 0 < K)
    (h₀ : ∀ z : Y, ∃ O ∈ 𝓝 z, ContinuousOn (framePoint a z) O ∧
      ∀ x ∈ O, ∀ y ∈ O, dist x y ≤ D * ‖framePoint a z x - framePoint a z y‖)
    (h₁ : ∀ g : Y → X, ContMDiff I(n) I(d) 1 g → ∀ z : Y, ∀ ε > 0, ∃ O ∈ 𝓝 z,
      ∀ x ∈ O, ∀ y ∈ O,
      ‖mfderiv I(n) I(d) g z (framePoint a z x - framePoint a z y)‖ ≤
        B * dist (g x) (g y) + ε * dist x y)
    (h₂ : ∀ g : Y → Y, ContMDiff I(n) I(n) 1 g → ∀ z : Y, ∀ ε > 0, ∃ O ∈ 𝓝 z,
      ∀ x ∈ O, ∀ y ∈ O,
      ‖mfderiv I(n) I(n) g z (framePoint a z x - framePoint a z y)‖ ≤
        K * dist (g x) (g y) + ε * dist x y)
    (hF : ContMDiff I(n) I(n) 1 F) (hFi : ContMDiff I(n) I(n) 1 F.symm)
    (hproj : ContMDiff I(n) I(d) 1 proj)
    {l : ℕ} {z : Y} (p : TangentSpace I(n) z →L[ℝ] V(m)) (hC : 0 < C) (hr : 0 < r)
    (h : ∀ v, ‖v‖ ≤ C * (‖p v‖ + ‖mfderiv I(n) I(d) proj z v‖) +
      r * max (tangentNorm n F z v l) (tangentNorm n F.symm z v l)) :
    ∃ (O : Set Y) (f : Y → V(m)), IsOpen O ∧ z ∈ O ∧ ContinuousOn f O ∧
      (∀ x ∈ O, ‖f x‖ ≤ 4) ∧ ∀ x ∈ O, ∀ y ∈ O,
        dist x y ≤ (2*D*C*(B+1)) * (dist (f x) (f y) + dist (proj x) (proj y)) +
          (2*D*K) * r *
          max (dist (F^[l] x) (F^[l] y)) (dist (F.symm^[l] x) (F.symm^[l] y)) := by
  let ε := (2 * D * (C+r))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨U,hU,hcont,hu⟩ := h₀ z
  obtain ⟨W,hW,hw⟩ := h₁ proj hproj z ε hε
  obtain ⟨V,hV,hv⟩ := h₂ _ (hF.iterate l) z ε hε
  obtain ⟨V',hV',hv'⟩ := h₂ _ (hFi.iterate l) z ε hε
  let f := fun y => p (framePoint a z y)
  have hf : ContinuousOn f U := p.continuous.comp_continuousOn hcont
  have hfz : f z = 0 := by simp only [f,framePoint, sub_self, map_zero]
  have hsmall := (hf.continuousAt hU).norm.eventually_le_const
    (show ‖f z‖ < 4 by rw [hfz, norm_zero]; norm_num)
  obtain ⟨O,hO,ho,hz⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hU (inter_mem hW (inter_mem hV (inter_mem hV' hsmall))))
  refine ⟨O,f,ho,hz,hf.mono (hO.trans inter_subset_left),
    fun _ hx => (hO hx).2.2.2.2,?_⟩
  intro x hx y hy
  obtain ⟨hx₀,hx₁,hx₂,hx₃,_⟩ := hO hx
  obtain ⟨hy₀,hy₁,hy₂,hy₃,_⟩ := hO hy
  have he : ε * (2 * D * (C+r)) = 1 := inv_mul_cancel₀ (by positivity)
  refine absorb_chords dist_nonneg dist_nonneg hD hC hr hB hK he ?_
  refine (hu x hx₀ y hy₀).trans (mul_le_mul_of_nonneg_left ((h _).trans ?_) hD.le)
  rw [map_sub p,←dist_eq_norm]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hw x hx₁ y hy₁)) hC.le)
    (mul_le_mul_of_nonneg_left (max_le_max (hv x hx₂ y hy₂) (hv' x hx₃ y hy₃)) hr.le)

end
end LedrappierYoung
