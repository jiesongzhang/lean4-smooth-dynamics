import TheoremBBridge.VerticalTypical
import TheoremBBridge.SlopeArcs

/-!
# Differential identities for planar disks and lifted curves

The chosen isometric frame compares velocities whose base points agree
by the germ identity in either of the two trace equations.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

namespace DiskContraction


def vel (Q : SmoothFrame 3 M V) (γ : ℝ → M) (s : ℝ) : V :=
  (Q.q (γ s)).symm (velocity 3 γ s)

theorem vel_congr {γ δ : ℝ → M} {s : ℝ} (h : γ =ᶠ[𝓝 s] δ) :
    vel Q γ s = vel Q δ s := by
  have hc (x y : M) (hy : x = y) (v : TangentSpace I(3) x) :
      (Q.q y).symm (tangentSpaceCast I(3) x y v) = (Q.q x).symm v := by subst y; rfl
  unfold vel velocity
  rw [h.mfderiv_eq]
  exact hc _ _ h.eq_of_nhds.symm _

theorem vel_comp {γ : ℝ → M} {s b : ℝ} {g : ℝ → ℝ}
    (hg : HasDerivAt g b s) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I(3) γ (g s)) :
    vel Q (γ ∘ g) s = b • vel Q γ (g s) := by
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g s ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
      b • ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g s)).symm 1) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ g s 1 = b * 1
    rw [mul_one, fderiv_apply_one_eq_deriv, hg.deriv]
  rw [vel,velocity, mfderiv_comp s hγ hg.differentiableAt.mdifferentiableAt,
      ContinuousLinearMap.comp_apply, he, map_smul, map_smul]
  rfl

theorem vel_proj (L : FlatLift Q f z) {γ : ℝ → V} {s : ℝ} (hg : DifferentiableAt ℝ γ s) :
    vel Q (L.proj ∘ γ) s = deriv γ s := by
  have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ,V) γ s ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ s)).symm (deriv γ s) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ s 1 = deriv γ s
    rw [fderiv_apply_one_eq_deriv]
  rw [vel, velocity, mfderiv_comp s (L.regular.mdifferentiable one_ne_zero _)
    hg.mdifferentiableAt, ContinuousLinearMap.comp_apply, he]
  change (Q.q (L.proj (γ s))).symm (mfderiv 𝓘(ℝ,V) I(3) L.proj (γ s) (deriv γ s)) = _
  erw [L.differential, LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem vel_disk {g : ℝ × ℝ → M} {p w : ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {s : ℝ}
    (hg : ContMDiffAt A I(3) 1 g p) (hγ : HasDerivAt γ w s) (hp : γ s = p) :
    (Q.q (g p)).symm (derivative g p w) = vel Q (g ∘ γ) s := by
  subst p
  have he : mfderiv 𝓘(ℝ, ℝ) A γ s ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s).symm 1) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (γ s)).symm w := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ γ s 1 = w
    rw [fderiv_apply_one_eq_deriv, hγ.deriv]
  rw [vel, velocity, mfderiv_comp s (hg.mdifferentiableAt one_ne_zero)
    hγ.differentiableAt.mdifferentiableAt, ContinuousLinearMap.comp_apply, he]
  rfl

end DiskContraction
end
end LedrappierYoung.Vertical
