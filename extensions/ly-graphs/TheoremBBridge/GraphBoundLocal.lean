import TheoremBBridge.CUTorusLipschitz
import TheoremDProduct
import LedrappierYoung.RiemannianChart

/-!
# A Lipschitz bound for projectivizing unit vectors over the flat torus

In a translated base chart and the usual vector coordinates, the source
has the product metric. A Riemannian chart gives local control of the
target distance. Compactness of the torus times the unit sphere makes
the resulting bound uniform.
-/

open Manifold Bundle Filter Set Metric
open scoped Topology Manifold ContDiff NNReal
open LedrappierYoung.StrongArc LedrappierYoung.StrongArc.Cone
open LedrappierYoung.RealPlane

namespace LedrappierYoung.Vertical
noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))

open FlatTorus

/-- Projectivize the vector given in the global flat frame. -/
def framedPoint (p : Space × E(3)) : Total Space :=
  RealPlane.direction p.1 (FlatTorus.frame.q p.1 p.2)

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

theorem smooth_framedPoint (p : Space × E(3)) (hp : p.2 ≠ 0) :
    ContMDiffAt ((I(3)).prod I(3)) I(5) 1 framedPoint p := by
  let z : TangentBundle I(3) Space := ⟨p.1,FlatTorus.frame.q p.1 p.2⟩
  have hn : z.2 ≠ 0 := (FlatTorus.frame.q p.1).map_ne_zero_iff.mpr hp
  exact ((RealPlane.smooth_project contMDiff_inv_frame z hn).comp p
    (contMDiff_frame p)).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)

/-- The product metric is the maximum of the original base distance
and the norm distance of the frame coordinates. -/
private theorem local_bound (p : Space × E(3)) (hp : p.2 ≠ 0) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 p, LipschitzOnWith K framedPoint s := by
  obtain ⟨r,hr,_,h₁⟩ := chart_lipschitz p.1
  obtain ⟨V,hV,_,B,hB,h₂⟩ := riemannian_chart (d := 5) (framedPoint p)
  let e := (chartAt (ModelProd E(3) E(3)) p).trans
    (((I(3)).prod I(3)).toHomeomorph.toOpenPartialHomeomorph)
  let g := chartAt E(5) (framedPoint p)
  have hmem : p ∈ e.source := ⟨mem_chart_source _ _,mem_univ _⟩
  have h := smooth_framedPoint p hp
  have hcoord := (contMDiffAt_iff.mp h).2
  change ContDiffWithinAt ℝ 1 (g ∘ framedPoint ∘ e.symm) (range id) (e p) at hcoord
  rw [range_id,contDiffWithinAt_univ] at hcoord
  obtain ⟨K,U,hU,hK⟩ := hcoord.exists_lipschitzOnWith
  refine ⟨⟨B * K,by positivity⟩,e.source ∩ (Prod.fst ⁻¹' ball p.1 r ∩
    (framedPoint ⁻¹' V ∩ e ⁻¹' U)),?_,LipschitzOnWith.of_dist_le_mul ?_⟩
  · exact inter_mem (e.open_source.mem_nhds hmem)
      (inter_mem (continuousAt_fst.preimage_mem_nhds (ball_mem_nhds _ hr))
        (inter_mem (h.continuousAt hV) (e.continuousAt hmem hU)))
  rintro x ⟨hx,hx₁,hx₂,hx₃⟩ y ⟨hy,hy₁,hy₂,hy₃⟩
  have ha : dist (e x) (e y) ≤ dist x y := by
    have hc := h₁.dist_le_mul x.1 hx₁ y.1 hy₁
    rw [NNReal.coe_one,one_mul] at hc
    exact max_le_max hc (le_refl (dist x.2 y.2))
  have hs := hK.dist_le_mul (e x) hx₃ (e y) hy₃
  simp only [Function.comp_apply,e.left_inv hx,e.left_inv hy] at hs
  refine (h₂ _ hx₂ _ hy₂).2.trans ((mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_left ha K.coe_nonneg)) hB.le).trans_eq ?_)
  exact (mul_assoc B (K : ℝ) (dist x y)).symm

theorem framedPoint_lipschitz :
    ∃ K : ℝ≥0, LipschitzOnWith K framedPoint
      ((univ : Set Space) ×ˢ sphere (0 : E(3)) 1) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_univ.prod (isCompact_sphere _ _))
  intro p hp
  have hu : ‖p.2‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hp.2
  obtain ⟨K,s,hs,h⟩ := local_bound p (norm_pos_iff.mp (hu.symm ▸ zero_lt_one))
  exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,h⟩

end
end LedrappierYoung.Vertical
