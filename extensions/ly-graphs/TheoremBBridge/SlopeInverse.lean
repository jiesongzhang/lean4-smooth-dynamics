import TheoremBBridge.SlopeUnitSpeed
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Recovering an inverse arc coordinate from its image

Injectivity on a compact interval gives continuity on the correct
branch. After taking a chart on the target, the nonzero velocity
gives a left inverse to the differential of the curve.
-/

open Set Filter Manifold Bundle
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc

variable {X : Type} [MetricSpace X] {r s : ℝ} {γ : ℝ → X} {g : ℝ → ℝ}

theorem continuousAt_parameter (hc : ContinuousOn γ (Icc (-r) r))
    (hi : InjOn γ (Icc (-r) r)) (hu : ∀ᶠ y in 𝓝 s, |g y| ≤ r)
    (hd : ContinuousAt (γ ∘ g) s) : ContinuousAt g s := by
  rw [ContinuousAt, tendsto_def]
  intro S hS
  obtain ⟨W,hW,ho,hs⟩ := mem_nhds_iff.mp hS
  let K := Icc (-r) r ∩ Wᶜ
  have hk : IsCompact K := isCompact_Icc.inter_right ho.isClosed_compl
  have hcl := (hk.image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  have hn : (γ ∘ g) s ∉ γ '' K := by
    rintro ⟨z,hz,he⟩
    have he' := hi hz.1 (abs_le.mp hu.self_of_nhds) he
    exact hz.2 (he'.symm ▸ hs)
  filter_upwards [hu, hd.eventually (hcl.isOpen_compl.mem_nhds hn)] with y hy hy'
  apply hW
  by_contra hny
  exact hy' ⟨g y,⟨abs_le.mp hy,hny⟩,rfl⟩

private theorem derivative_parameter {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ψ : ℝ → V} (hc : ContinuousAt g s)
    (hd : DifferentiableAt ℝ ψ (g s)) (hn : fderiv ℝ ψ (g s) 1 ≠ 0)
    (hh : DifferentiableAt ℝ (ψ ∘ g) s) : DifferentiableAt ℝ g s := by
  let A := fderiv ℝ ψ (g s)
  have hi : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    change A w = 0 at hw
    have he : A w = w • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [he] at hw
    exact (smul_eq_zero.mp hw).resolve_right hn
  obtain ⟨B, hB⟩ := A.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact (hd.hasFDerivAt.of_comp_of_leftInverse hc hh.hasFDerivAt (.refl _ _)
    (f'symm := B.toContinuousLinearMap) (fun w => DFunLike.congr_fun hB w)).differentiableAt

local notation "V(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, V(d))

variable {d : ℕ} {M : Type} [MetricSpace M] [ChartedSpace V(d) M]
    [IsManifold I(d) ∞ M]

set_option maxHeartbeats 600000 in
theorem differentiableAt_parameter {δ : ℝ → M} (hc : ContinuousAt g s)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I(d) δ (g s)) (hn : velocity d δ (g s) ≠ 0)
    (hh : MDifferentiableAt 𝓘(ℝ, ℝ) I(d) (δ ∘ g) s) :
    DifferentiableAt ℝ g s := by
  let y := δ (g s)
  let κ := extChartAt I(d) y
  have hy := mem_chart_source V(d) y
  have hκ : MDifferentiableAt I(d) I(d) κ y := mdifferentiableAt_extChartAt hy
  refine derivative_parameter (ψ := κ ∘ δ) hc
    (mdifferentiableAt_iff_differentiableAt.mp (hκ.comp (g s) hd)) ?_
    (mdifferentiableAt_iff_differentiableAt.mp (hκ.comp (f := δ ∘ g) s hh))
  let e := trivializationAt V(d) (TangentSpace I(d)) y
  have h := mfderiv_comp (g s) hκ hd
  rw [mfderiv_eq_fderiv, show κ = extChartAt I(d) y from rfl,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hy] at h
  intro hz
  apply hn
  have he : e.continuousLinearMapAt ℝ y (velocity d δ (g s)) = 0 := by
    exact (DFunLike.congr_fun h ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (g s)).symm 1)).symm.trans hz
  have he' := e.symmL_continuousLinearMapAt (R := ℝ)
    (FiberBundle.mem_baseSet_trivializationAt' y) (velocity d δ (g s))
  rw [he,map_zero] at he'
  exact he'.symm

end LedrappierYoung.StrongArc
