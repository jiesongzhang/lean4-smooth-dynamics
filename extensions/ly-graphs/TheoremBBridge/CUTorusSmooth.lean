import TheoremBBridge.CUTorusAtlas
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Smooth structure on the flat torus

A change of lift is locally translation by its value at a single
point. This gives the smooth atlas, the covering differential and the
smoothness of group subtraction.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle TorusI Space

variable {e e' : OpenPartialHomeomorph Space E} {x : E}

theorem branch_translation (he : e ∈ atlas E Space) (hx : proj x ∈ e.source) :
    (e ∘ proj) =ᶠ[𝓝 x] (fun v => v + (e (proj x) - x)) := by
  change ⇑e.symm = proj at he
  have ht : x + (e (proj x) - x) ∈ e.target := by
    rw [add_sub_cancel]
    exact e.map_source hx
  have hc : Continuous (fun v : E => v + (e (proj x) - x)) := continuous_id.add continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with v hv
  have hu : proj (e (proj x)) = proj x := by rw [← he] at hx ⊢; exact e.left_inv hx
  have h := e.right_inv hv
  rw [he,map_add,map_sub,hu,sub_self,add_zero] at h
  exact h

theorem branch_smooth (he : e ∈ atlas E Space) (hx : proj x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ proj) x :=
  (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (branch_translation he hx)

theorem branch_deriv (he : e ∈ atlas E Space) (hx : proj x ∈ e.source) :
    fderiv ℝ (e ∘ proj) x = ContinuousLinearMap.id ℝ E := by
  rw [(branch_translation he hx).fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).add_const _).fderiv

instance : IsManifold TorusI ∞ Space := by
  apply isManifold_of_contDiffOn
  intro f g hf hg v hv
  change ⇑f.symm = proj at hf
  change ContDiffWithinAt ℝ ∞ (g ∘ f.symm) _ v
  have h : f.symm v ∈ g.source := hv.1.2
  rw [hf] at h ⊢
  exact (branch_smooth hg h).contDiffWithinAt

theorem chart_inverse (y : Space) : proj (chartAt E y y) = y := by
  rw [← chart_symm y]
  exact (chartAt E y).left_inv (mem_chart_source E y)

theorem smooth_proj : ContMDiff TorusI TorusI ∞ proj := by
  intro v
  refine contMDiffAt_iff.mpr ⟨continuous_proj.continuousAt,?_⟩
  exact (branch_smooth (chart_mem_atlas E (proj v)) (mem_chart_source E (proj v))).contDiffWithinAt

theorem smooth_chart (he : e ∈ atlas E Space) : ContMDiffOn TorusI TorusI ∞ e e.source := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  refine contMDiffAt_iff.mpr ⟨e.continuousAt hy,?_⟩
  have hp : proj (chartAt E y y) ∈ e.source := by rw [chart_inverse]; exact hy
  exact (branch_smooth he hp).contDiffWithinAt

theorem proj_deriv (v w : E) : mfderiv TorusI TorusI proj v w = w := by
  rw [mfderiv,ite_eq_left (smooth_proj.mdifferentiable (by decide) v)]
  change fderivWithin ℝ (chartAt E (proj v) ∘ proj) (range id) v w = w
  rw [range_id,fderivWithin_univ,branch_deriv (chart_mem_atlas E _) (mem_chart_source E _)]
  rfl

theorem local_proj (v : E) : IsLocalDiffeomorphAt TorusI TorusI 1 proj v := by
  let e := branch v
  have he : e.symm ∈ atlas E Space := rfl
  let a : PartialDiffeomorph TorusI TorusI E Space 1 :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (smooth_proj.of_le (by decide)).contMDiffOn
      contMDiffOn_invFun := (smooth_chart he).of_le (by decide) }
  exact ⟨a,mem_branch v,fun _ _ => rfl⟩

theorem smooth_sub : ContMDiff ((TorusI).prod TorusI) TorusI ∞ (fun p : Space × Space => p.1 - p.2) := by
  intro p
  have hf := (contMDiffOn_chart (I := TorusI) (n := ∞) (x := p.1)).contMDiffAt
    ((chartAt E p.1).open_source.mem_nhds (mem_chart_source E p.1))
  have hg := (contMDiffOn_chart (I := TorusI) (n := ∞) (x := p.2)).contMDiffAt
    ((chartAt E p.2).open_source.mem_nhds (mem_chart_source E p.2))
  have h₁ : ContMDiffAt ((TorusI).prod TorusI) TorusI ∞ (chartAt E p.1 ∘ Prod.fst) p :=
    hf.comp p contMDiffAt_fst
  have h₂ : ContMDiffAt ((TorusI).prod TorusI) TorusI ∞ (chartAt E p.2 ∘ Prod.snd) p :=
    hg.comp p contMDiffAt_snd
  have h : ContMDiffAt ((TorusI).prod TorusI) TorusI ∞
      (fun q : Space × Space => chartAt E p.1 q.1 - chartAt E p.2 q.2) p :=
    h₁.sub h₂
  apply (smooth_proj.contMDiffAt.comp p h).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    ((chartAt E p.1).open_source.mem_nhds (mem_chart_source E p.1)),
    continuousAt_snd.preimage_mem_nhds
    ((chartAt E p.2).open_source.mem_nhds (mem_chart_source E p.2))] with q ha hb
  simp only [Function.comp_apply,map_sub]
  rw [← chart_symm p.1,(chartAt E p.1).left_inv ha,chart_symm,← chart_symm p.2,
    (chartAt E p.2).left_inv hb]

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
