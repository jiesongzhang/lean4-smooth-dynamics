import TheoremBBridge.CUTorusSmooth

/-!
# The product map on the actual torus

A real linear equivalence which preserves the kernel in both directions
descends to a smooth diffeomorphism. In every pair of translated charts,
its derivative is exactly the original matrix. For an integral block the
map applies that integer matrix to the first and last circles while fixing
the middle one.
-/

open Manifold Set Filter Bundle
open scoped Topology Manifold ContDiff

namespace LedrappierYoung.StrongArc.Cone.FlatTorus

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TorusI" => 𝓘(ℝ,E)
local notation "T" => Fin 3 → AddCircle (1 : ℝ)

set_option maxHeartbeats 800000

variable (L : E ≃L[ℝ] E) (hL : ∀ p, proj p = 0 ↔ proj (L p) = 0)

/-- Definition by a chart lift. For lattice automorphisms the lift will
be shown immaterial. -/
def descend (L : E ≃L[ℝ] E) (x : Space) := proj (L (chartAt E x x))

section

include hL

theorem descend_proj (p : E) : descend L (proj p) = proj (L p) := by
  rw [descend,← sub_eq_zero,← map_sub,← map_sub,← hL,map_sub,chart_inverse,sub_self]

theorem inverse_kernel (p : E) : proj p = 0 ↔ proj (L.symm p) = 0 := by
  simpa only [L.apply_symm_apply] using (hL (L.symm p)).symm

theorem smooth_descend : ContMDiff TorusI TorusI ∞ (descend L) := by
  intro x
  have hc := (contMDiffOn_chart (I := TorusI) (n := ∞) (x := x)).contMDiffAt
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have hl : ContMDiff TorusI TorusI ∞ L := contMDiff_iff_contDiff.mpr L.contDiff
  apply (smooth_proj.contMDiffAt.comp x (hl.contMDiffAt.comp x hc)).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  have he : proj (chartAt E x y) = y := (congrFun (chart_symm x).symm _).trans
    ((chartAt E x).left_inv hy)
  exact (congrArg (descend L) he).symm.trans (descend_proj L hL _)

theorem descend_deriv (x : Space) :
    fderiv ℝ (chartAt E (descend L x) ∘ descend L ∘ proj) (chartAt E x x) =
      L.toContinuousLinearMap := by
  let e := chartAt E (descend L x)
  have hh : proj (L (chartAt E x x)) ∈ e.source := mem_chart_source E (descend L x)
  have he := chart_mem_atlas E (descend L x)
  have hd : DifferentiableAt ℝ (e ∘ proj) (L (chartAt E x x)) :=
    (branch_smooth he hh).differentiableAt (by decide)
  have hu : chartAt E (descend L x) ∘ descend L ∘ proj = (e ∘ proj) ∘ L := by
    funext y
    simp only [Function.comp_apply,descend_proj L hL]
    rfl
  rw [hu,fderiv_comp _ hd L.differentiableAt,branch_deriv he hh,L.hasFDerivAt.fderiv]
  rfl

theorem inverse_descend : Function.LeftInverse (descend L.symm) (descend L) := by
  intro x
  obtain ⟨p,rfl⟩ := surjective_proj x
  rw [descend_proj L hL,descend_proj L.symm (inverse_kernel L hL),L.symm_apply_apply]

end

def automorphism (L : E ≃L[ℝ] E) (hL : ∀ p, proj p = 0 ↔ proj (L p) = 0) :
    Space ≃ₘ^2⟮TorusI, TorusI⟯ Space where
  toEquiv := ⟨descend L,descend L.symm,inverse_descend L hL,
    inverse_descend L.symm (inverse_kernel L hL)⟩
  contMDiff_toFun := (smooth_descend L hL).of_le (by decide)
  contMDiff_invFun := (smooth_descend L.symm (inverse_kernel L hL)).of_le (by decide)

variable (A : HyperbolicBlock)

/-- The toral product in the smooth coordinates. -/
def product := automorphism (A.model periods) (A.kernel periods proj proj_period)

theorem product_proj (p : E) : product A (proj p) = proj (A.model periods p) :=
  descend_proj _ (A.kernel periods proj proj_period) p

theorem product_smooth : ContMDiff TorusI TorusI ∞ (product A) :=
  smooth_descend _ (A.kernel periods proj proj_period)

theorem product_deriv (x : Space) :
    fderiv ℝ (chartAt E (product A x) ∘ product A ∘ proj) (chartAt E x x) =
      (A.model periods).toContinuousLinearMap :=
  descend_deriv _ (A.kernel periods proj proj_period) x

/-- Coordinate description without an auxiliary lifting choice. -/
theorem product_coordinates (x : Space) :
    (product A x : T) 0 = A.a • (x : T) 0 + A.b • (x : T) 2 ∧
    (product A x : T) 1 = (x : T) 1 ∧
    (product A x : T) 2 = A.c • (x : T) 0 + A.d • (x : T) 2 := by
  obtain ⟨w,rfl⟩ := surjective_proj x
  obtain ⟨v,rfl⟩ := periods.surjective w
  rw [product_proj,A.model_apply]
  have hp (z : Coeff) (i : Fin 3) : (proj (periods z) : T) i = (z i : AddCircle (1:ℝ)) := by
    change ((periods.symm (periods z) i : ℝ) : AddCircle (1:ℝ)) = _
    rw [periods.symm_apply_apply]
  simp only [hp,HyperbolicBlock.product_apply,HyperbolicBlock.act,HyperbolicBlock.block,
    HyperbolicBlock.triple_zero,HyperbolicBlock.triple_one,HyperbolicBlock.triple_two,
    AddCircle.coe_add,← zsmul_eq_mul,AddCircle.coe_zsmul]
  repeat' constructor

end
end LedrappierYoung.StrongArc.Cone.FlatTorus
