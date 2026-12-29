import TheoremBBridge.CJCover
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # First variation of a smooth column in a flat covering frame -/

open Manifold Bundle Filter Set
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

local notation "A" => 𝓘(ℝ,Coeff)

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)

set_option maxHeartbeats 700000 in
theorem column_along {pr : Coeff → M} {p u : M → Coeff}
    {e : ∀ x : M, TangentSpace I x}
    (he : Continuous (fun x => (⟨x,e x⟩ : TangentBundle I M)))
    (hpr : ContMDiff A I 1 pr)
    (hd : ∀ x, mfderiv A I pr x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
      (p (pr x))) = e (pr x))
    (hu : ContMDiff I A 1 u) :
    ∃ d : M → Coeff, Continuous d ∧ Along pr p u d := by
  let d (x : M) := mvfderiv I u x (e x)
  have hc : Continuous d := by
    have hs : Continuous (fun z : ModelProd Coeff Coeff => z.2) := continuous_snd
    exact hs.comp ((tangentBundleModelSpaceHomeomorph A).continuous.comp
      ((hu.continuous_tangentMap le_rfl).comp he))
  have h (x : Coeff) : fderiv ℝ (u ∘ pr) x (p (pr x)) = d (pr x) := by
    have hf := mvfderiv_comp x (hu.mdifferentiable one_ne_zero (pr x))
      (hpr.mdifferentiable one_ne_zero x)
    have hg := DFunLike.congr_fun hf ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (p (pr x)))
    rw [ContinuousLinearMap.comp_apply,hd,mvfderiv_eq_fderiv] at hg
    exact hg
  refine ⟨d,hc,?_⟩
  intro g t a hg
  have hf := (contMDiff_iff_contDiff.mp (hu.comp hpr)).differentiable one_ne_zero (g t)
  have h₁ := hf.hasFDerivAt.comp_hasDerivAt t hg
  rw [map_smul,h] at h₁
  exact h₁

end
end LedrappierYoung.StrongArc.Cone.CenterJet
