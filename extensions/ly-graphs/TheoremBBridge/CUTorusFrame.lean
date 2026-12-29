import TheoremBBridge.CUTorusSmooth
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Tangent coordinates on the product torus

All chart transitions are translations near each point of their domain.
Consequently tangent transitions are identity maps. This identifies
the smooth global frame and its inverse before any metric is chosen.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle TorusI Space

set_option maxHeartbeats 1000000

theorem coord_change {a b x : Space} (ha : x ∈ (chartAt E a).source)
    (hb : x ∈ (chartAt E b).source) :
    (tangentBundleCore TorusI Space).coordChange (achart E a) (achart E b) x =
      ContinuousLinearMap.id ℝ E := by
  change fderivWithin ℝ (chartAt E b ∘ proj) (range id) (chartAt E a x) = _
  rw [range_id,fderivWithin_univ]
  apply branch_deriv (chart_mem_atlas E _)
  rw [← chart_symm a,(chartAt E a).left_inv ha]
  exact hb

set_option backward.isDefEq.respectTransparency false in
theorem trivial_at (a : Space) (p : TM) (hp : p.1 ∈ (chartAt E a).source) :
    (trivializationAt E (TangentSpace TorusI) a p).2 = tangentSpaceCastModel TorusI p.1 p.2 := by
  rw [TangentBundle.trivializationAt_apply]
  change (tangentBundleCore TorusI Space).coordChange (achart E p.1) (achart E a) p.1 p.2 = _
  rw [coord_change (mem_chart_source E _) hp]
  rfl

/-- Expression of a fixed Euclidean vector in the translated charts. -/
theorem section_smooth (w : E) : ContMDiff TorusI (TorusI).tangent ∞
    (fun x : Space => (⟨x,(tangentSpaceCastModel TorusI x).symm w⟩ : TM)) := by
  intro x
  rw [contMDiffAt_section_iff]
  apply (contMDiffAt_const (c := w)).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  exact trivial_at x ⟨y,(tangentSpaceCastModel TorusI y).symm w⟩ hy

theorem inverse_smooth : ContMDiff (TorusI).tangent TorusI ∞
    (fun p : TM => tangentSpaceCastModel TorusI p.1 p.2) := by
  intro p
  have he := (contMDiffAt_totalSpace_iff.mp (contMDiffAt_id (I := (TorusI).tangent) (n := ∞) (x := p)))
  apply he.2.congr_of_eventuallyEq
  filter_upwards [he.1.continuousAt.preimage_mem_nhds
    ((chartAt E p.1).open_source.mem_nhds (mem_chart_source E p.1))] with q hq
  exact (trivial_at p.1 q hq).symm

/-- Smoothness in both the base and vector arguments. -/
theorem contMDiff_frame : ContMDiff ((TorusI).prod TorusI) (TorusI).tangent ∞
    (fun p : Space × E => (⟨p.1,(tangentSpaceCastModel TorusI p.1).symm p.2⟩ : TM)) := by
  intro p
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_fst,?_⟩
  have hs : ContMDiffAt ((TorusI).prod TorusI) TorusI ∞ Prod.snd p := contMDiffAt_snd
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((chartAt E p.1).open_source.mem_nhds (mem_chart_source E p.1))] with q hq
  exact trivial_at p.1 ⟨q.1,(tangentSpaceCastModel TorusI q.1).symm q.2⟩ hq

/-- Fiber component of the inverse frame. -/
theorem contMDiff_inv_frame : ContMDiff (TorusI).tangent TorusI ∞
    (fun p : TM => tangentSpaceCastModel TorusI p.1 p.2) :=
  inverse_smooth

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
