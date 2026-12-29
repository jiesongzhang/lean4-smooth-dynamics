import TheoremBBridge.ExamplePlane
import PesinBridge.ExampleProjective

/-!
# Smooth homogeneous dynamics at finite points and at infinity

The translation of a vector in the affine patch becomes a shear in
homogeneous coordinates. The proof works with local representatives
at every projective point, including those where the last coordinate
is zero.
-/

open Manifold Set Filter Topology
open scoped Topology Manifold ContDiff LinearAlgebra.Projectivization
open InvariantGraphs.ExampleProjective InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
open scoped LedrappierYoung.RealPlane
noncomputable section

local notation "U" => RealPlane.U

def point (v : H) : Plane := fiber.symm (RealPlane.line (basisMap v))

theorem point_mk {v : H} (hv : v ≠ 0) :
    point v = Projectivization.mk ℝ v hv := by
  apply fiber.injective
  rw [point, fiber.apply_symm_apply,
    RealPlane.line_mk (v := basisMap v) (basisMap.map_ne_zero_iff.mpr hv)]
  rfl

theorem point_smooth {v : H} (hv : v ≠ 0) :
    ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,U) ∞ point v := by
  have hg := RealPlane.smooth_line (v := basisMap v) (basisMap.map_ne_zero_iff.mpr hv)
  exact (smooth_fiber_symm _).comp v
    (hg.comp v (contMDiff_iff_contDiff.mpr basisMap.contDiff v))

theorem local_point (z : Plane) :
    ∃ s : Plane → H, ContMDiffAt 𝓘(ℝ,U) 𝓘(ℝ,H) ∞ s z ∧
      ∀ᶠ y in 𝓝 z, s y ≠ 0 ∧ point (s y) = y := by
  obtain ⟨u,hu,he⟩ := RealPlane.local_representative (fiber z)
  refine ⟨basisMap.symm ∘ u ∘ fiber, (contMDiff_iff_contDiff.mpr basisMap.symm.contDiff _).comp z
    (hu.comp z (smooth_fiber z)), ?_⟩
  filter_upwards [(smooth_fiber z).continuousAt.eventually he] with y hy
  refine ⟨basisMap.symm.map_ne_zero_iff.mpr hy.1, ?_⟩
  simp only [point, Function.comp_apply, basisMap.apply_symm_apply, hy.2, fiber.symm_apply_apply]

variable {E B Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [TopologicalSpace Y] [ChartedSpace B Y]
    {I : ModelWithCorners ℝ E B} {x : Y} {p : Y → V} {q : Y → Plane}

theorem smooth_action_at (L : V → H ≃ₗ[ℝ] H)
    (hL : ContDiff ℝ ∞ (fun z : V × H => L z.1 z.2))
    (hp : ContMDiffAt I 𝓘(ℝ,V) ∞ p x)
    (hq : ContMDiffAt I 𝓘(ℝ,U) ∞ q x) :
    ContMDiffAt I 𝓘(ℝ,U) ∞ (fun y =>
      Projectivization.map (L (p y)).toLinearMap (L (p y)).injective (q y)) x := by
  obtain ⟨u,hu,he⟩ := local_point (q x)
  have hy := hq.continuousAt.eventually he
  have hv := (contMDiff_iff_contDiff.mpr hL _).comp x (hp.prodMk_space (hu.comp x hq))
  have hn : L (p x) (u (q x)) ≠ 0 := (L _).map_ne_zero_iff.mpr hy.self_of_nhds.1
  apply ((point_smooth hn).comp x hv).congr_of_eventuallyEq
  filter_upwards [hy] with y h
  change Projectivization.map _ _ (q y) = point (L (p y) (u (q y)))
  refine (congrArg (Projectivization.map (L (p y)).toLinearMap (L (p y)).injective) h.2.symm).trans ?_
  rw [point_mk h.1, Projectivization.map_mk, point_mk ((L _).map_ne_zero_iff.mpr h.1)]
  rfl

variable {a b : ℝ}

theorem smooth_action (ha : 1 < a) (hb : 1 < b)
    (hp : ContMDiffAt I 𝓘(ℝ,V) ∞ p x)
    (hq : ContMDiffAt I 𝓘(ℝ,U) ∞ q x) :
    ContMDiffAt I 𝓘(ℝ,U) ∞ (fun y => action ha hb (p y) (q y)) x := by
  refine smooth_action_at (homogeneous ha hb) ?_ hp hq
  change ContDiff ℝ ∞ (fun z : V × H =>
    ((a * z.2.1.1 + z.1.1 * z.2.2, b * z.2.1.2 + z.1.2 * z.2.2), z.2.2))
  fun_prop

theorem smooth_action_symm (ha : 1 < a) (hb : 1 < b)
    (hp : ContMDiffAt I 𝓘(ℝ,V) ∞ p x)
    (hq : ContMDiffAt I 𝓘(ℝ,U) ∞ q x) :
    ContMDiffAt I 𝓘(ℝ,U) ∞ (fun y => (action ha hb (p y)).symm (q y)) x := by
  refine smooth_action_at (fun v => (homogeneous ha hb v).symm) ?_ hp hq
  change ContDiff ℝ ∞ (fun z : V × H =>
    (((z.2.1.1 - z.1.1 * z.2.2) / a, (z.2.1.2 - z.1.2 * z.2.2) / b), z.2.2))
  simp only [div_eq_mul_inv]
  fun_prop

end
end LedrappierYoung.CatModel
