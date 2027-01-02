module

public import Mathlib

/-!
# Scalar analytic implicit functions

A real analytic function of a parameter and a scalar displacement has an
analytic local zero whenever the displacement derivative is nonzero.
This is the inverse function theorem applied to the triangular map that
keeps the parameter fixed.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Filter
open scoped Topology

abbrev Pair := ℝ × ℝ

def chart (F : Pair → ℝ) (z : Pair) : Pair := (z.1, F z)

variable {F : Pair → ℝ} {z : Pair}

theorem regular_chart (h : AnalyticAt ℝ F z)
    (hn : deriv (fun r => F (z.1,r)) z.2 ≠ 0) :
    ∃ L : Pair ≃L[ℝ] Pair, HasFDerivAt (chart F) (L : Pair →L[ℝ] Pair) z := by
  have hd := h.differentiableAt.hasFDerivAt
  have hv : HasDerivAt (fun r => (z.1,r)) ((0,1) : Pair) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have ev : fderiv ℝ F z (0,1) = deriv (fun r => F (z.1,r)) z.2 :=
    (hd.comp_hasDerivAt _ hv).deriv.symm
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F z)
  have hA : HasFDerivAt (chart F) A z := hasFDerivAt_fst.prodMk hd
  have inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ he
    have ha : a = 0 := congrArg Prod.fst he
    subst a
    have hb : fderiv ℝ F z (0,b) = 0 := congrArg Prod.snd he
    rw [show ((0,b) : Pair) = b • ((0,1) : Pair) by simp, map_smul, smul_eq_mul, ev] at hb
    rw [(mul_eq_zero.mp hb).resolve_right hn]
    rfl
  let L := LinearEquiv.ofBijective A.toLinearMap
    ⟨inj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp inj⟩
  exact ⟨L.toContinuousLinearEquiv, hA⟩

theorem inverse_analytic {f : Pair → Pair} (h : AnalyticAt ℝ f z)
    {L : Pair ≃L[ℝ] Pair} (hd : HasFDerivAt f (L : Pair →L[ℝ] Pair) z) :
    ∃ W : OpenPartialHomeomorph Pair Pair, (W : Pair → Pair) = f ∧
      z ∈ W.source ∧ AnalyticAt ℝ W.symm (f z) := by
  have hs : HasStrictFDerivAt f (L : Pair →L[ℝ] Pair) z := by
    rw [← hd.fderiv]
    exact h.hasStrictFDerivAt
  let W := hs.toOpenPartialHomeomorph f
  have hz : z ∈ W.source := hs.mem_toOpenPartialHomeomorph_source
  obtain ⟨p, hp⟩ := h
  have he : p 1 = (continuousMultilinearCurryFin1 ℝ Pair Pair).symm L := by
    apply (continuousMultilinearCurryFin1 ℝ Pair Pair).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hp.hasFDerivAt.unique hd
  exact ⟨W, rfl, hz, (W.hasFPowerSeriesAt_symm hz hp (i := L) he).analyticAt⟩

theorem implicit_root {x t : ℝ} (h : AnalyticAt ℝ F (x,t)) (he : F (x,t) = 0)
    (hn : deriv (fun r => F (x,r)) t ≠ 0) :
    ∃ d : ℝ → ℝ, AnalyticAt ℝ d x ∧ d x = t ∧ ∀ᶠ y in 𝓝 x, F (y,d y) = 0 := by
  obtain ⟨L, hL⟩ := regular_chart h hn
  have hc : AnalyticAt ℝ (chart F) (x,t) := analyticAt_fst.prod h
  obtain ⟨W, hw, hs, hA⟩ := inverse_analytic hc hL
  have eq : chart F (x,t) = (x,0) := Prod.ext rfl he
  have hW : W (x,t) = (x,0) := by rw [hw, eq]
  have hm : (x, (0:ℝ)) ∈ W.target := hW ▸ W.map_source hs
  have hi : W.symm (x,0) = (x,t) := by rw [← hW, W.left_inv hs]
  rw [eq] at hA
  have line : AnalyticAt ℝ (fun y : ℝ => (y, (0:ℝ))) x := analyticAt_id.prod analyticAt_const
  refine ⟨fun y => (W.symm (y,0)).2, analyticAt_snd.comp (hA.comp line),
    congrArg Prod.snd hi, ?_⟩
  filter_upwards [line.continuousAt.eventually (W.open_target.mem_nhds hm)] with y hy
  have er : chart F (W.symm (y,0)) = (y,0) := by rw [← hw, W.right_inv hy]
  have er₁ : (W.symm (y,0)).1 = y := congrArg Prod.fst er
  have er₂ : F (W.symm (y,0)) = 0 := congrArg Prod.snd er
  exact (congrArg F (show (y,(W.symm (y,0)).2) = W.symm (y,0) from
    Prod.ext er₁.symm rfl)).trans er₂

end Billiards.AnalyticObstruction
