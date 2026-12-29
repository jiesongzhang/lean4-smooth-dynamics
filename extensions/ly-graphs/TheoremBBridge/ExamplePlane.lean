import TheoremBBridge.RealProjectiveSmooth
import PesinBridge.ExampleProjectiveChart

/-!
# The smooth structure on the original projective fiber in §6

We identify the nested product of three real coordinates with the vector
space used to construct the projective plane. The homeomorphism is induced
by a single linear isomorphism, on the entire space of lines.
-/

open Manifold Set Filter Topology
open scoped Topology Manifold ContDiff LinearAlgebra.Projectivization
open InvariantGraphs.ExampleProjective

namespace LedrappierYoung.CatModel
noncomputable section
open RealPlane

def basisMap : H ≃L[ℝ] V :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [H, InvariantGraphs.ExampleVertical.V, V, Module.finrank_prod])

theorem proj_inverse {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B) :
    Function.LeftInverse (Projectivization.map e.symm.toLinearMap e.symm.injective)
      (Projectivization.map e.toLinearMap e.injective) := by
  intro z
  induction z using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
      ⟨1, (one_smul ℝ v).trans (e.symm_apply_apply v).symm⟩

def fiber : Plane ≃ₜ P where
  toFun := Projectivization.map basisMap.toLinearMap basisMap.injective
  invFun := Projectivization.map basisMap.symm.toLinearMap basisMap.symm.injective
  left_inv := proj_inverse basisMap.toLinearEquiv
  right_inv := proj_inverse basisMap.symm.toLinearEquiv
  continuous_toFun := Projectivization.continuous_map basisMap.injective basisMap.continuous
  continuous_invFun := Projectivization.continuous_map
    basisMap.symm.injective basisMap.symm.continuous

scoped instance : CompactSpace Plane := fiber.symm.compactSpace
scoped instance : T2Space Plane := fiber.symm.t2Space

def viaFiber (z : P) : OpenPartialHomeomorph Plane U :=
  fiber.toOpenPartialHomeomorph.trans (chartAt U z)

scoped instance : ChartedSpace U Plane where
  atlas := range viaFiber
  chartAt z := viaFiber (fiber z)
  mem_chart_source z := ⟨mem_univ _, mem_chart_source U (fiber z)⟩
  chart_mem_atlas z := ⟨fiber z, rfl⟩

set_option maxHeartbeats 700000 in
scoped instance : IsManifold 𝓘(ℝ,U) ∞ Plane := by
  apply isManifold_of_contDiffOn
  intro e g he hg v hv
  change e ∈ range viaFiber at he
  change g ∈ range viaFiber at hg
  obtain ⟨x,rfl⟩ := he
  obtain ⟨y,rfl⟩ := hg
  have h : fiber (fiber.symm ((chartAt U x).symm v)) ∈ (chartAt U y).source := hv.1.2.2
  rw [fiber.apply_symm_apply] at h
  have ht : v ∈ (extChartAt 𝓘(ℝ,U) x).target := ⟨mem_univ _, hv.1.1.1⟩
  have hs : (extChartAt 𝓘(ℝ,U) x).symm v ∈ (extChartAt 𝓘(ℝ,U) y).source := by
    rw [extChartAt_source]
    exact h
  have hc := contDiffWithinAt_ext_coord_change (I := 𝓘(ℝ,U)) (n := ∞) y x
    (y := v) ⟨ht, hs⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at hc
  apply ContDiffAt.contDiffWithinAt
  apply hc.congr_of_eventuallyEq
  refine Eventually.of_forall fun w => ?_
  exact congrArg (chartAt U y) (fiber.apply_symm_apply ((chartAt U x).symm w))

theorem smooth_fiber : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ fiber := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨fiber.continuous.continuousAt, ?_⟩
  exact contMDiffAt_extChartAt (I := 𝓘(ℝ,U)) (x := x)

theorem smooth_fiber_symm : ContMDiff 𝓘(ℝ,U) 𝓘(ℝ,U) ∞ fiber.symm := by
  intro x
  refine contMDiffAt_iff_target.mpr ⟨fiber.symm.continuous.continuousAt, ?_⟩
  apply (contMDiffAt_extChartAt (I := 𝓘(ℝ,U)) (x := x)).congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  change chartAt U (fiber (fiber.symm x)) (fiber (fiber.symm y)) = chartAt U x y
  rw [fiber.apply_symm_apply, fiber.apply_symm_apply]

end
end LedrappierYoung.CatModel
