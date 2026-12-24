import PesinBridge.LocalInverse

/-!
# A lower metric estimate and the regularity of inverse parametrizations

A bound on distances to one base point passes to the differential at
that point. For a bijection with everywhere invertible differential,
local inverse estimates apply directly to the global inverse.
-/

open Filter Topology SmoothDynamics.Pesin
open RenormalisationCLT.PesinUnstable.Charts

namespace InvariantGraphs

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A lower metric estimate at a point holds with the same constant on its tangent space. -/
theorem norm_le_mul_norm_fderiv_of_lower {g : U → V} {u : U} {C : ℝ}
    (hg : DifferentiableAt ℝ g u)
    (h : ∀ᶠ v in 𝓝 u, dist v u ≤ C * dist (g v) (g u)) (x : U) :
    ‖x‖ ≤ C * ‖fderiv ℝ g u x‖ := by
  let p := fun t : ℝ => u + t • x
  have hp : HasDerivAt p x 0 := by
    simpa [p] using ((hasDerivAt_id' (0 : ℝ)).smul_const x).const_add u
  have hp0 : p 0 = u := by simp [p]
  have hd : HasFDerivAt g (fderiv ℝ g u) (p 0) := hp0.symm ▸ hg.hasFDerivAt
  have ht := hasDerivAt_iff_tendsto_slope_zero.mp (hd.comp_hasDerivAt 0 hp)
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hp).norm
    (ht.norm.const_mul C) ?_
  have hlim : Tendsto p (𝓝[≠] 0) (𝓝 u) := hp0 ▸ hp.continuousAt.continuousWithinAt
  filter_upwards [hlim.eventually h] with t ht'
  simp only [zero_add, Function.comp_apply, hp0, norm_smul, mul_left_comm C ‖t⁻¹‖]
  simpa only [dist_eq_norm] using mul_le_mul_of_nonneg_left ht' (norm_nonneg t⁻¹)

/-- A pointwise lower Lipschitz bound rules out a kernel in the derivative. -/
theorem injective_deriv_of_lower {g : U → V} {u : U} {C : ℝ}
    (hg : DifferentiableAt ℝ g u) (hC : 0 ≤ C)
    (h : ∀ᶠ v in 𝓝 u, dist v u ≤ C * dist (g v) (g u)) :
    Function.Injective (fderiv ℝ g u) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  exact norm_le_zero_iff.mp ((norm_le_mul_norm_fderiv_of_lower hg h x).trans
    (mul_nonpos_of_nonneg_of_nonpos hC (by simp [hx])))

/-- An everywhere invertible differential gives the inverse bijection locally
Hölder differential with the same exponent. -/
theorem holder_symm_of_bijective [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    {β : ℝ} (g : U ≃ V) (hβ : 0 ≤ β) (hg : ∀ u, ContDiffAt ℝ 1 g u ∧
      LocHolderAt (fderiv ℝ g) β u ∧ Function.Bijective (fderiv ℝ g u)) :
    ∀ v, ContDiffAt ℝ 1 g.symm v ∧ LocHolderAt (fderiv ℝ g.symm) β v := by
  let := FiniteDimensional.completeSpace ℝ U
  intro v
  obtain ⟨hc, hh, hb⟩ := hg (g.symm v)
  let A := (LinearEquiv.ofBijective (fderiv ℝ g (g.symm v)).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt g (A : U →L[ℝ] V) (g.symm v) :=
    (hc.differentiableAt one_ne_zero).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph g hd one_ne_zero
  have hs : g.symm v ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hv : v ∈ e.target := (g.apply_symm_apply v) ▸ e.map_source hs
  have he : e.symm =ᶠ[𝓝 v] g.symm := by
    filter_upwards [e.open_target.mem_nhds hv] with y hy
    exact g.injective ((e.right_inv hy).trans (g.apply_symm_apply y).symm)
  have hd' : HasFDerivAt e (A : U →L[ℝ] V) (e.symm v) := by rw [he.eq_of_nhds]; exact hd
  have hc' : ContDiffAt ℝ 1 e (e.symm v) := by rw [he.eq_of_nhds]; exact hc
  refine ⟨(e.contDiffAt_symm hv hd' hc').congr_of_eventuallyEq he.symm, ?_⟩
  exact (holder_fderiv_symm hβ hv hd' hc' (by rw [he.eq_of_nhds]; exact hh)).congr he.fderiv

end InvariantGraphs
