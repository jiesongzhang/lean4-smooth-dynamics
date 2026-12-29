import TheoremBBridge.VerticalBundle

/-!
# Kernel of the projection to lines

A differentiable local choice of a representative has no prescribed
normalization. Differentiating collinearity recovers the radial direction
whenever the derivative of the projection vanishes.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

open scoped ContDiff

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : Type} [MetricSpace N] {d : ℕ} [ChartedSpace E(d) N]

private theorem radial_kernel {g : V → V} {v w : V}
    (hg : DifferentiableAt ℝ g v) (hn : g v ≠ 0)
    (hr : ∀ᶠ u in 𝓝 v, g u ∈ Submodule.span ℝ {u})
    (hw : fderiv ℝ g v w = 0) : ∃ t : ℝ, w = t • v := by
  obtain ⟨l, _, hl⟩ := exists_dual_vector ℝ (g v) (norm_ne_zero_iff.mpr hn)
  have hne : l (g v) ≠ 0 := by rw [hl]; exact norm_ne_zero_iff.mpr hn
  have he : (⇑l • g) =ᶠ[𝓝 v] ((⇑l ∘ g) • id) := by
    filter_upwards [hr] with u hu
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hu
    change l u • g u = l (g u) • u
    rw [← ht, map_smul, smul_eq_mul, smul_smul, mul_comm]
  have h1 := l.hasFDerivAt.smul hg.hasFDerivAt
  have h2 := (l.hasFDerivAt.comp v hg.hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) v)
  have h3 := congrArg (fun L : V →L[ℝ] V => L w)
    (h1.unique (h2.congr_of_eventuallyEq he))
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.id_apply, hw, map_zero, smul_zero, zero_smul, add_zero, zero_add] at h3
  obtain ⟨r, hr'⟩ := Submodule.mem_span_singleton.mp hr.self_of_nhds
  refine ⟨(l (g v))⁻¹ * (l w * r), ?_⟩
  rw [← smul_smul, ← smul_smul, hr', h3, inv_smul_smul₀ hne]

/-- A differentiable section of the line at one point suffices to identify
the kernel. There is no need for a section on the whole projective fiber. -/
theorem kernel_of_representative {J : V → N} {v w : V} {s : N → V}
    (hJ : MDifferentiableAt 𝓘(ℝ, V) I(d) J v)
    (hs : MDifferentiableAt I(d) 𝓘(ℝ, V) s (J v)) (hn : s (J v) ≠ 0)
    (hr : ∀ᶠ u in 𝓝 v, s (J u) ∈ Submodule.span ℝ {u})
    (hw : rayDerivative d J v w = 0) : ∃ t : ℝ, w = t • v := by
  apply radial_kernel (g := s ∘ J) (hs.comp v hJ).differentiableAt hn hr
  have he : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (s ∘ J) v
      ((NormedSpace.fromTangentSpace v).symm w) = 0 := by
    rw [mfderiv_comp v hs hJ, ContinuousLinearMap.comp_apply]
    change mfderiv I(d) 𝓘(ℝ, V) s (J v) (rayDerivative d J v w) = 0
    rw [hw, map_zero]
  rw [mfderiv_eq_fderiv] at he
  exact he

end
end LedrappierYoung.Vertical
