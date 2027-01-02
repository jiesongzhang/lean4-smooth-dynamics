/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module

public import SmoothDynamics.RankOne.SpanningGerms
public import SmoothDynamics.RankOne.SpanningQuotient
public import SmoothDynamics.RankOne.TranslatedFibers

/-!
# Extending a neutral chart over the whole fiber

Use the model translations transported to the total space. In the smooth
coordinates `w` of a reference plaque, `c w` is the corresponding element
of the neutral group. The comparison from the reference plaque to the one
through `y` thus has expression `w ↦ R.act (c w) y`. The map `c` itself
requires no differentiability.
-/

@[expose] public section

open Filter Function Manifold Metric Set
open scoped ContDiff Topology

namespace SmoothDynamics.RankOne

variable {G M E H Y P : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {I : ModelWithCorners ℝ E H} {q : M → Y} {R : RightTranslations G M}
    {n : ℕ} {a : TransverseChart P Y n} {x z : M} {c : P → G}

namespace TransverseChart

/-- Existence of smooth lifts needs just the comparison in the direction
from the reference plaque to each other plaque of the same fiber. -/
theorem lifts_of_translations (h : R.PreservesFibers q)
    (ha : ∀ w, a.projection w = q (R.act (c w) x))
    (hp : ∀ y, q y = q x → ∀ v ∈ a.chart.target,
      ContMDiffAt 𝓘(ℝ, P) I ∞ (fun w ↦ R.act (c w) y) (a.center + (v : P))) :
    a.Lifts I q := by
  intro z hz
  let v := a.chart (q z)
  have hv : v ∈ a.chart.target := a.chart.map_source hz
  have he : q z = q (R.act (c (a.center + (v : P))) x) :=
    ((a.chart.left_inv hz).symm.trans (a.inverse v hv)).trans (ha _)
  obtain ⟨y, hy, hyz⟩ := h.over_translate.mp he
  exact ⟨fun w ↦ R.act (c w) y, hyz, hp y hy v hv,
    Eventually.of_forall fun w ↦ (ha w).trans (h hy (c w)).symm⟩

/-- Smoothness of the reference pullback persists near the point of
the affine slice. This is the submersion condition obtained in
`neutral_quotient_chart`. -/
theorem smooth_near_slice {v : a.slice}
    (hs : IsSubmersionAt 𝓘(ℝ, P) 𝓘(ℝ, a.slice) ∞ (a.chart ∘ a.projection)
      (a.center + (v : P))) :
    ∀ᶠ w in 𝓝 (a.center + (v : P)), ContDiffAt ℝ ∞ (a.chart ∘ a.projection) w := by
  filter_upwards [isOpen_isSubmersionAt.mem_nhds hs] with w hw
  exact contMDiffAt_iff_contDiffAt.mp hw.contMDiffAt

/-- The extension formula reduces the spanning test to constant curves
and curves transferred to the reference plaque. -/
theorem test_of_translations [I.Boundaryless] [FiniteDimensional ℝ P]
    (h : R.PreservesFibers q) (hq : Continuous q) (hz : q z ∈ a.chart.source)
    (ha : ∀ w, a.projection w = q (R.act (c w) x))
    (hs : IsSubmersionAt 𝓘(ℝ, P) 𝓘(ℝ, a.slice) ∞ (a.chart ∘ a.projection)
      (a.center + (a.chart (q z) : P)))
    {U : Set E} (hU : U ∈ 𝓝 (extChartAt I z z)) {d : ℕ} (F : SpanningCurves U d)
    {g : E → Fin d → ℝ → P} (hg : UniformlySmooth fun b : U × Fin d ↦ g b.1 b.2)
    (hp : ∀ i, Tendsto (fun b ↦ g b i 0) (𝓝 (extChartAt I z z))
      (𝓝 (a.center + (a.chart (q z) : P))))
    {r : ℝ} (hr : 0 < r)
    (he : ∀ b ∈ U, ∀ i : Fin d,
      (∀ t ∈ ball (0 : ℝ) r, q ((extChartAt I z).symm (F.arc b i t)) =
        q ((extChartAt I z).symm b)) ∨
      (∃ y, q y = q x ∧ ∀ t ∈ ball (0 : ℝ) r,
        (extChartAt I z).symm (F.arc b i t) = R.act (c (g b i t)) y)) :
    SpanningTest I (a.chart ∘ q) z := by
  refine .of_comparison_germs ((a.chart.continuousAt hz).comp hq.continuousAt)
    hU F (smooth_near_slice hs) hg hp hr ?_
  intro b hb i
  rcases he b hb i with hconst | ⟨y, hy, heq⟩
  · exact Or.inl fun t ht ↦ congrArg a.chart (hconst t ht)
  right
  intro t ht
  exact congrArg a.chart ((congrArg q (heq t ht)).trans ((h hy _).trans (ha _).symm))

end TransverseChart

end SmoothDynamics.RankOne
