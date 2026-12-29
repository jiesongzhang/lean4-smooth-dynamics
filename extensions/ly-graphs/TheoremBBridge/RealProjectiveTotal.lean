import TheoremBBridge.RealProjectiveSmooth
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A five-dimensional atlas for the product with the projective plane

The type tag leaves the choice of a compatible length metric open. The
topology is the product topology. The preferred charts use a fixed
linear identification of the product coordinates with Euclidean five-space.
-/

open Filter Set Topology Manifold
open scoped ContDiff Manifold

namespace LedrappierYoung.RealPlane
noncomputable section

scoped instance connected : ConnectedSpace P := by
  have hu : ⋃ i, domain i = univ := eq_univ_of_forall fun z =>
    mem_iUnion.mpr ⟨index z, index_nonzero z⟩
  have hc (i) : IsPreconnected (domain i) := by
    have he : (chart i).symm '' univ = domain i := (chart i).symm.image_source_eq_target
    rw [← he]
    exact isPreconnected_univ.image _ (chart i).continuousOn_invFun
  refine {isPreconnected_univ := ?_, toNonempty := ⟨line 0⟩}
  rw [← hu]
  exact isPreconnected_iUnion ⟨line (1 : V), mem_iInter.mpr fun i =>
    (line_mem_domain i one_ne_zero).mpr one_ne_zero⟩ hc

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "J" => (ModelWithCorners.prod I(3) 𝓘(ℝ,U))

def Total (M : Type) := M × P

variable {M : Type} [TopologicalSpace M]

instance : TopologicalSpace (Total M) := inferInstanceAs (TopologicalSpace (M × P))
instance [CompactSpace M] : CompactSpace (Total M) := inferInstanceAs (CompactSpace (M × P))
instance [ConnectedSpace M] : ConnectedSpace (Total M) := inferInstanceAs (ConnectedSpace (M × P))
instance [T2Space M] : T2Space (Total M) := inferInstanceAs (T2Space (M × P))

def pack : (M × P) ≃ₜ Total M := Homeomorph.refl (M × P)

def combine : (E(3) × U) ≃L[ℝ] E(5) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [U, Module.finrank_prod])

variable [ChartedSpace E(3) M]

def prodChart (x : M × P) : OpenPartialHomeomorph (Total M) E(5) :=
  (pack.symm.toOpenPartialHomeomorph.trans
    (chartAt (ModelProd E(3) U) x)).trans
    (((J).toHomeomorph.trans combine.toHomeomorph).toOpenPartialHomeomorph)

instance atlasTotal : ChartedSpace E(5) (Total M) where
  atlas := range prodChart
  chartAt z := prodChart (pack.symm z)
  mem_chart_source z := ⟨⟨mem_univ _, mem_chart_source (ModelProd E(3) U) (pack.symm z : M × P)⟩, mem_univ _⟩
  chart_mem_atlas z := ⟨pack.symm z, rfl⟩

set_option maxHeartbeats 900000 in
instance manifoldTotal [IsManifold I(3) ∞ M] : IsManifold I(5) ∞ (Total M) := by
  apply isManifold_of_contDiffOn
  intro e g he hg v hv
  change e ∈ range prodChart at he
  change g ∈ range prodChart at hg
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := hg
  have hx : combine.symm v ∈ (extChartAt J x).target := by
    refine ⟨?_, ?_⟩
    · rw [ModelWithCorners.target_eq, (J).range_eq_univ]; exact mem_univ _
    exact hv.1.1.2.1
  have hy : (extChartAt J x).symm (combine.symm v) ∈ (extChartAt J y).source := by
    rw [extChartAt_source]
    exact hv.1.2.1.2
  have ht := contDiffWithinAt_ext_coord_change (I := J) (n := ∞) y x
    (y := combine.symm v) ⟨hx, hy⟩
  rw [(J).range_eq_univ, contDiffWithinAt_univ] at ht
  exact (combine.contDiff.contDiffAt.comp _
    (ht.comp _ combine.symm.contDiff.contDiffAt)).contDiffWithinAt

end
end LedrappierYoung.RealPlane
