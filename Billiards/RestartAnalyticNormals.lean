module

public import Billiards.RestartAnalyticDefining
public import Billiards.RestartAnalyticImplicit

/-!
# Analytic outward normals from regular analytic level sets

The gradient of a signed analytic defining function represents a positive
multiple of the given supporting normal at every nearby boundary point.
Divide by its length to obtain a local analytic extension of the normal.
-/

@[expose] public section

noncomputable section
namespace Billiards.AnalyticObstruction

open Entropy Filter
open scoped InnerProductSpace Topology

theorem sqrt_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let F : Pair → ℝ := fun u => u.2^2 - u.1
  let t := Real.sqrt x
  have ht : 0 < t := Real.sqrt_pos.mpr hx
  have hh : AnalyticAt ℝ F (x,t) := (analyticAt_snd.pow 2).sub analyticAt_fst
  have he : F (x,t) = 0 := sub_eq_zero.mpr (Real.sq_sqrt hx.le)
  have hd : deriv (fun u => F (x,u)) t ≠ 0 := by
    change deriv (fun u : ℝ => u^2 - x) t ≠ 0
    have d : HasDerivAt (fun u : ℝ => u^2 - x) (2*t) t := by
      simpa [pow_two,two_mul] using
        (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).sub_const x)
    rw [d.deriv]
    exact (mul_pos (by norm_num) ht).ne'
  obtain ⟨r,hr,h₀,h⟩ := implicit_root hh he hd
  apply hr.congr
  have hp : 0 < r x := h₀.symm ▸ ht
  filter_upwards [h, hr.continuousAt.eventually (lt_mem_nhds hp)] with y hy hpos
  have e : r y ^ 2 = y := sub_eq_zero.mp hy
  exact ((congrArg Real.sqrt e.symm).trans (Real.sqrt_sq hpos.le)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {O : Oval E} {G : E → ℝ} {p : E}

def vector (G : E → ℝ) (p : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ G p)

def outward (G : E → ℝ) (p : E) : E := ‖vector G p‖⁻¹ • vector G p

theorem analytic_vector (hg : AnalyticAt ℝ G p) : AnalyticAt ℝ (vector G) p := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (L.analyticAt _).comp hg.fderiv

theorem analytic_outward (hg : AnalyticAt ℝ G p) (hne : vector G p ≠ 0) :
    AnalyticAt ℝ (outward G) p := by
  have ha := analytic_vector hg
  have hb : AnalyticAt ℝ (fun q => ⟪vector G q,vector G q⟫_ℝ) p :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear _).comp₂ ha ha
  have hp : 0 < ⟪vector G p, vector G p⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  have hc : AnalyticAt ℝ (fun q => ‖vector G q‖) p := by
    apply ((sqrt_analytic hp).comp (f := fun q => ⟪vector G q,vector G q⟫_ℝ) hb).congr
    exact Eventually.of_forall fun q => by
      simp [Function.comp_apply, real_inner_self_eq_norm_sq]
  exact (hc.inv (norm_ne_zero_iff.mpr hne)).smul ha

theorem vector_eq {c : ℝ} {n : E} (h : fderiv ℝ G p = c • innerSL ℝ n) :
    vector G p = c • n := by
  unfold vector
  rw [h]
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext w
  change c * ⟪n,w⟫_ℝ = ⟪c • n,w⟫_ℝ
  rw [real_inner_smul_left]

theorem unit_vector {c : ℝ} {n : E} (h : fderiv ℝ G p = c • innerSL ℝ n)
    (hc : 0 < c) (hn : ‖n‖ = 1) :
    ‖vector G p‖ = c ∧ outward G p = n := by
  have e : ‖vector G p‖ = c := by
    rw [vector_eq h, norm_smul, Real.norm_eq_abs, abs_of_pos hc, hn, mul_one]
  exact ⟨e, by rw [outward, e, vector_eq h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

theorem AnalyticBoundary.regular (h : AnalyticBoundary O) : Regular O := by
  intro q hq
  obtain ⟨G, law⟩ := h q hq
  have localSign : ∀ᶠ y in 𝓝 q, G y < 0 → y ∈ interior O.body := law.mono (fun _ h => h.2.2.2.mp)
  obtain ⟨hg, he, hb, _⟩ := law.self_of_nhds
  have hd := hg.differentiableAt.hasFDerivAt
  obtain ⟨c, hc, hc'⟩ := conormal hq (hb.mpr hq) hd localSign he
  have len := (unit_vector hc' hc (O.unit _ hq)).1
  have hn : vector G q ≠ 0 := norm_pos_iff.mp (by rw [len]; exact hc)
  refine ⟨fun p => c⁻¹ * G p, outward G, analyticAt_const.mul hg, analytic_outward hg hn,
    ?_, ?_⟩
  · have hd' := hd.const_mul c⁻¹
    rw [hc', smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at hd'
    exact hd'
  · filter_upwards [law, eventually_eventually_nhds.mpr localSign] with p hp hi
    obtain ⟨ha, hne, hb, hs⟩ := hp
    refine ⟨by simp [hc.ne', hb], fun hwall => ?_, fun hneg => hs.mp ?_⟩
    · obtain ⟨d, hpos, ed⟩ := conormal hwall (hb.mpr hwall)
        ha.differentiableAt.hasFDerivAt hi hne
      exact (unit_vector ed hpos (O.unit _ hwall)).2
    · by_contra! hge
      exact hneg.not_ge (mul_nonneg (inv_pos.mpr hc).le hge)

end Billiards.AnalyticObstruction
