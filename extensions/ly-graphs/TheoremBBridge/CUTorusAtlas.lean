import TheoremBBridge.CUProduct
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The torus as a flat manifold

The type of the torus is kept separate from the product of three metric
circles. This retains the product topology but leaves the metric free for
the Riemannian distance. Charts are inverse branches of the single map
from Euclidean three-space obtained by reduction of coordinates modulo 1.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "I" => 𝓘(ℝ,E)
local notation "T" => Fin 3 → AddCircle (1 : ℝ)

/-- The product group with its product topology. The metric is constructed
from the smooth flat Riemannian structure later. -/
def Space := T

instance : AddCommGroup Space := inferInstanceAs (AddCommGroup T)
instance : TopologicalSpace Space := inferInstanceAs (TopologicalSpace T)
instance : IsTopologicalAddGroup Space := inferInstanceAs (IsTopologicalAddGroup T)
instance : ConnectedSpace Space := inferInstanceAs (ConnectedSpace T)
instance : CompactSpace Space := inferInstanceAs (CompactSpace T)
instance : T3Space Space := inferInstanceAs (T3Space T)
instance : MeasurableSpace Space := borel Space
instance : BorelSpace Space := ⟨rfl⟩

/-- Standard periods in the physical Euclidean space. -/
def periods : Coeff ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

def proj : E →+ Space where
  toFun v := fun i : Fin 3 => ((periods.symm v i : ℝ) : AddCircle (1:ℝ))
  map_zero' := by
    change (fun i : Fin 3 => ((periods.symm 0 i : ℝ) : AddCircle (1:ℝ))) = (0 : T)
    ext i
    simp
  map_add' := by
    intro x y
    apply funext
    intro i
    change ((periods.symm (x+y) i : ℝ) : AddCircle (1:ℝ)) =
      ((periods.symm x i : ℝ) : AddCircle (1:ℝ)) + ((periods.symm y i : ℝ) : AddCircle (1:ℝ))
    rw [map_add,Pi.add_apply,AddCircle.coe_add]

theorem continuous_proj : Continuous proj := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i).comp periods.symm.continuous)

theorem proj_period (v : Coeff) :
    proj (periods v) = 0 ↔ ∀ i, ∃ k : ℤ, v i = k := by
  change (fun i : Fin 3 => ((periods.symm (periods v) i : ℝ) : AddCircle (1:ℝ))) = (0 : T) ↔ _
  rw [funext_iff]
  simp only [periods.symm_apply_apply,Pi.zero_apply,AddCircle.coe_eq_zero_iff,zsmul_eq_mul,mul_one]
  simp only [eq_comm]

theorem surjective_proj : Function.Surjective proj := by
  intro x
  have h (i : Fin 3) : ∃ t : ℝ, (t : AddCircle (1:ℝ)) = (x : T) i :=
    QuotientAddGroup.mk_surjective ((x : T) i)
  choose v hv using h
  refine ⟨periods v,?_⟩
  apply funext
  intro i
  change ((periods.symm (periods v) i : ℝ) : AddCircle (1:ℝ)) = (x : T) i
  rw [periods.symm_apply_apply]
  exact hv i

/-- A chart at a specified lift. -/
def branch (v : E) : OpenPartialHomeomorph E Space :=
  periods.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (OpenPartialHomeomorph.pi fun i : Fin 3 =>
      AddCircle.openPartialHomeomorphCoe (1:ℝ) (periods.symm v i - 1/2))

theorem branch_eq (v : E) : ⇑(branch v) = proj := rfl

theorem mem_branch (v : E) : v ∈ (branch v).source := by
  refine ⟨mem_univ _,?_⟩
  intro i _
  change periods.symm v i ∈ Ioo (periods.symm v i - 1/2) (periods.symm v i - 1/2 + 1)
  constructor <;> linarith

/-- The atlas consists of charts whose inverses are the common covering map. -/
instance : ChartedSpace E Space where
  atlas := {e | ⇑e.symm = proj}
  chartAt x := (branch (surjective_proj x).choose).symm
  mem_chart_source x := by
    have h := (branch (surjective_proj x).choose).map_source (mem_branch _)
    rw [branch_eq,(surjective_proj x).choose_spec] at h
    exact h
  chart_mem_atlas _ := rfl

theorem chart_symm (x : Space) : ⇑(chartAt E x).symm = proj := rfl

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
