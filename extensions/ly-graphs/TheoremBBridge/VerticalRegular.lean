import TheoremBBridge.VerticalGeometry
import TheoremBBridge.VerticalProjection

/-!
# Regularity in a Euclidean cover

Recover differentiability of a lifted arc from continuity of the lift
and differentiability of its projection. For a two-dimensional graph,
the coordinate identity implies immersion after projection.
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

namespace FlatLift


variable (L : FlatLift Q f z)

theorem proj_injective (p : V) :
    Function.Injective (mfderiv 𝓘(ℝ,V) I(3) L.proj p) := by
  intro v w he
  exact (Q.q _).injective ((L.differential p v).symm.trans (he.trans (L.differential p w)))

set_option maxHeartbeats 1000000 in
theorem lift_differentiable {γ : ℝ → V} {s : ℝ} (hc : ContinuousAt γ s)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I(3) (L.proj ∘ γ) s) :
    DifferentiableAt ℝ γ s := by
  let y := L.proj (γ s)
  let κ := extChartAt I(3) y
  have hy := mem_chart_source E(3) y
  have hκ : MDifferentiableAt I(3) I(3) κ y := mdifferentiableAt_extChartAt hy
  have hp := L.regular.mdifferentiable one_ne_zero (γ s)
  have ha := mdifferentiableAt_iff_differentiableAt.mp (hκ.comp (γ s) hp)
  have hb := mdifferentiableAt_iff_differentiableAt.mp
    (hκ.comp (f := L.proj ∘ γ) s hd)
  let D := fderiv ℝ (κ ∘ L.proj) (γ s)
  have hi : Function.Injective D.toLinearMap := by
    let e := trivializationAt E(3) (TangentSpace I(3)) y
    have h := mfderiv_comp (γ s) hκ hp
    rw [mfderiv_eq_fderiv, show κ = extChartAt I(3) y from rfl,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hy] at h
    intro a b he
    have hh : e.continuousLinearMapAt ℝ y (Q.q y a) = e.continuousLinearMapAt ℝ y (Q.q y b) := by
      change D a = D b at he
      have hv (w : V) : D w = e.continuousLinearMapAt ℝ y (Q.q y w) :=
        (DFunLike.congr_fun h w).trans (congrArg _ (L.differential _ w))
      exact (hv a).symm.trans (he.trans (hv b))
    apply (Q.q y).injective
    have hh' := congrArg (e.symmL ℝ y) hh
    rwa [e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' y),
      e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' y)] at hh'
  obtain ⟨B,hB⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact (ha.hasFDerivAt.of_comp_of_leftInverse hc hb.hasFDerivAt (.refl _ _)
    (f'symm := B.toContinuousLinearMap) (fun w => DFunLike.congr_fun hB w)).differentiableAt

variable {G : ℝ × ℝ → V} {u : V →L[ℝ] ℝ}

theorem graph_smooth (hg : ContDiffAt ℝ 1 G 0) :
    ContMDiffAt A I(3) 1 (L.proj ∘ G) 0 :=
  (L.regular (G 0)).comp _ (contMDiffAt_iff_contDiffAt.mpr hg)

theorem graph_injective (hg : ContDiffAt ℝ 1 G 0)
    (h : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (z (G p - G 0),u (G p - G 0)) = p) :
    Function.Injective (mfderiv A I(3) (L.proj ∘ G) 0) := by
  have hd := hg.differentiableAt one_ne_zero
  rw [mfderiv_comp _ (L.regular.mdifferentiable one_ne_zero _) hd.mdifferentiableAt]
  apply (L.proj_injective _).comp
  rw [mfderiv_eq_fderiv]
  let pr := z.prod u
  have h₁ := pr.hasFDerivAt.comp 0 (hd.hasFDerivAt.sub_const (G 0))
  have he : (pr ∘ fun p => G p - G 0) =ᶠ[𝓝 0] id := h
  have hh := (h₁.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id _)
  change Function.Injective (fderiv ℝ G 0)
  intro a b hab
  exact (DFunLike.congr_fun hh a).symm.trans
    ((congrArg pr hab).trans (DFunLike.congr_fun hh b))

end FlatLift
end
end LedrappierYoung.Vertical
