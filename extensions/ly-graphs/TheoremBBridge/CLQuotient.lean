import TheoremBBridge.CLAxis

/-! # Openness and the injectivity threshold in eigenbasis coordinates -/

open Set Filter Topology

namespace LedrappierYoung.StrongArc.Cone.Center
noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : Type} [AddCommGroup M] [TopologicalSpace M] {π : W →+ M}

/-- An additive chart may admit only discontinuous global sections. A
local section through an arbitrary lift is obtained by translation. -/
theorem open_quotient (b : Coeff ≃L[ℝ] W) (hc : Continuous π)
    (hs : ∀ x, ∃ σ : M → W, ContinuousAt σ x ∧ ∀ᶠ y in 𝓝 x, π (σ y) = y) :
    IsOpenQuotientMap (projection π b) := by
  refine ⟨?_,hc.comp b.continuous,?_⟩
  · intro x
    obtain ⟨σ,_,h⟩ := hs x
    exact ⟨b.symm (σ x),by rw [projection_apply,b.apply_symm_apply,h.self_of_nhds]⟩
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨v,hv,rfl⟩
  let x := projection π b v
  obtain ⟨σ,hσ,he⟩ := hs x
  let g (y : M) := b.symm (σ y - σ x) + v
  have hg : ContinuousAt g x :=
    (b.symm.continuous.continuousAt.comp (hσ.sub continuousAt_const)).add continuousAt_const
  have hx : g x ∈ U := by simpa [g] using hv
  filter_upwards [hg.preimage_mem_nhds (hU.mem_nhds hx),he] with y hy hy'
  refine ⟨g y,hy,?_⟩
  rw [show g y = b.symm (σ y - σ x) + v from rfl,map_add,projection_apply,
    b.apply_symm_apply,map_sub,hy',he.self_of_nhds]
  exact sub_add_cancel _ x

omit [TopologicalSpace M] in
theorem kernel_threshold (b : Coeff ≃L[ℝ] W) {d : ℝ} (hd : 0 < d)
    (hinj : ∀ u v : W, ‖u-v‖ ≤ 2*d → π u = π v → u = v) :
    ∃ ε > (0:ℝ), ∀ v, projection π b v = 0 → ‖v‖ < ε → v = 0 := by
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp (b.continuous.continuousAt (x := 0)) d hd
  refine ⟨ε,hε,fun v hv h' => ?_⟩
  apply b.injective
  apply hinj
  · have hh := h (show dist v 0 < ε by rwa [dist_zero_right])
    rw [dist_eq_norm] at hh
    linarith
  rw [map_zero,map_zero]
  exact hv

end
end LedrappierYoung.StrongArc.Cone.Center
