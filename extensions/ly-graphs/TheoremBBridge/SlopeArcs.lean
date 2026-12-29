import TheoremBBridge.SlopeInverse

/-!
# Geometric input for a family of strong arcs

Only backward containment of the embedded arcs is prescribed.
A continuous inverse parameter and its derivative are recovered
on the interior of the given interval.
-/

open Set Filter Metric Manifold Bundle RenormalisationCLT.Pesin
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))
local notation "TX(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)]
    {α : ℝ} {f : C1PlusHolderDiffeo I(d) M α} {arc : M → ℝ → M}
    {L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)}

/-- Unit-speed C¹ arcs in the given line, with one-step containment. -/
structure StrongArcs (d : ℕ) {M : Type} [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M] [RiemannianBundle TX(d,M)] {α : ℝ}
    (f : C1PlusHolderDiffeo I(d) M α) (arc : M → ℝ → M)
    (L : ∀ x : M, Submodule ℝ (TangentSpace I(d) x)) where
  r : ℝ
  hr : 0 < r
  origin : ∀ x, arc x 0 = x
  embedded : ∀ x, InjOn (arc x) (Icc (-r) r)
  smooth : ∀ x s, |s| ≤ r → ContMDiffAt 𝓘(ℝ, ℝ) I(d) 1 (arc x) s
  speed : ∀ x s, |s| ≤ r → ‖velocity d (arc x) s‖ = 1
  tangent : ∀ x s, |s| ≤ r → velocity d (arc x) s ∈ L (arc x s)
  included : ∀ x, f.toHomeomorph.symm '' (arc x '' Icc (-r) r) ⊆
      arc (f.toHomeomorph.symm x) '' Icc (-r) r

namespace StrongArcs

variable (D : StrongArcs d f arc L) {s : ℝ}

noncomputable def back (x : M) (s : ℝ) :=
  Function.invFunOn (arc (f.toHomeomorph.symm x)) (Icc (-D.r) D.r)
    (f.toHomeomorph.symm (arc x s))

theorem back_mem (x : M) (hs : |s| ≤ D.r) : |D.back x s| ≤ D.r :=
  abs_le.mpr (Function.invFunOn_mem (D.included x ⟨_,⟨s,abs_le.mp hs,rfl⟩,rfl⟩))

theorem back_eq (x : M) (hs : |s| ≤ D.r) :
    arc (f.toHomeomorph.symm x) (D.back x s) = f.toHomeomorph.symm (arc x s) :=
  Function.invFunOn_eq (D.included x ⟨_,⟨s,abs_le.mp hs,rfl⟩,rfl⟩)

theorem back_zero (x : M) : D.back x 0 = 0 := by
  have hz : |(0:ℝ)| ≤ D.r := by simpa using D.hr.le
  apply D.embedded _ (abs_le.mp (D.back_mem x hz)) (abs_le.mp hz)
  rw [D.back_eq x hz, D.origin, D.origin]

theorem back_diff (x : M) (hs : |s| < D.r) : DifferentiableAt ℝ (D.back x) s := by
  let y := f.toHomeomorph.symm x
  have he : arc y ∘ D.back x =ᶠ[𝓝 s] ⇑f.toHomeomorph.symm ∘ arc x := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with z hz
    exact D.back_eq x hz.le
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I(d) (arc y ∘ D.back x) s :=
    ((f.holder_symm.1.mdifferentiable one_ne_zero _).comp s
      ((D.smooth _ _ hs.le).mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq he
  have hc : ContinuousOn (arc y) (Icc (-D.r) D.r) :=
    fun _ hz => (D.smooth _ _ (abs_le.mpr hz)).continuousAt.continuousWithinAt
  have hback : ∀ᶠ z in 𝓝 s, |D.back x z| ≤ D.r := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hs)] with z hz
    exact D.back_mem x hz.le
  have hb := D.back_mem x hs.le
  exact differentiableAt_parameter
    (continuousAt_parameter hc (D.embedded _) hback hd.continuousAt)
    ((D.smooth _ _ hb).mdifferentiableAt one_ne_zero)
    (norm_ne_zero_iff.mp ((D.speed y _ hb).trans_ne one_ne_zero)) hd

end StrongArcs

end LedrappierYoung.StrongArc
