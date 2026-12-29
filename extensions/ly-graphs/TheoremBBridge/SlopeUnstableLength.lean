import TheoremBBridge.SlopeUnstableSmooth

/-!
# Arclength of the backward graph in physical coordinates

A uniform positive lower bound on the speed makes each signed length
primitive onto. Its inverse is jointly continuous in the base point
and the length parameter by monotonicity. Translates use the same
parameter because their velocities coincide.
-/

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

private theorem length_onto {l : ℝ → ℝ} (hl : Differentiable ℝ l) (hz : l 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ t, δ ≤ deriv l t) :
    StrictMono l ∧ Function.Surjective l := by
  have he := @mul_sub_le_image_sub_of_le_deriv l hl δ hd
  constructor
  · intro x y hxy
    exact sub_pos.mp ((mul_pos hδ (sub_pos.mpr hxy)).trans_le (he hxy.le))
  intro y
  let z := |y| / δ
  have hz' : 0 ≤ z := div_nonneg (abs_nonneg _) hδ.le
  have heq : δ * z = |y| := mul_div_cancel₀ _ hδ.ne'
  have hm : y ∈ Icc (l (-z)) (l z) := by
    constructor
    · linarith only [he (neg_nonpos.mpr hz'), hz, heq, neg_le_abs y]
    · linarith only [he hz', hz, heq, le_abs_self y]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hz') hl.continuous.continuousOn hm
  exact ⟨x, hx⟩

private theorem inverse_family {X : Type} [TopologicalSpace X] (l : X → ℝ ≃o ℝ)
    (h : ∀ t, Continuous fun x => l x t) :
    Continuous fun p : X × ℝ => (l p.1).symm p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_order.mpr
  constructor
  · intro t ht
    have he : l p.1 t < p.2 := (l p.1).lt_symm_apply.mp ht
    filter_upwards [((h t).comp continuous_fst).continuousAt.eventually_lt
      continuousAt_snd he] with q hq
    exact (l q.1).lt_symm_apply.mpr hq
  · intro t ht
    have he : p.2 < l p.1 t := (l p.1).symm_apply_lt.mp ht
    filter_upwards [continuousAt_snd.eventually_lt
      ((h t).comp continuous_fst).continuousAt he] with q hq
    exact (l q.1).symm_apply_lt.mpr hq

private theorem inverse_speed {X : Type} [TopologicalSpace X] (v : X → ℝ → ℝ)
    (hv : Continuous (Function.uncurry v)) {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x t, δ ≤ v x t) :
    ∃ u : X → ℝ → ℝ, Continuous (fun p : X × ℝ => u p.1 p.2) ∧
      (∀ x, u x 0 = 0) ∧ (∀ x, StrictMono (u x)) ∧ (∀ x, ContDiff ℝ 1 (u x)) ∧
      (∀ x s, HasDerivAt (u x) (v x (u x s))⁻¹ s) ∧
      (∀ x y, v x = v y → u x = u y) := by
  let L (x : X) (s : ℝ) := ∫ t in (0:ℝ)..s, v x t
  have hc (x : X) : Continuous (v x) := hv.comp₂ continuous_const continuous_id
  have hn (x : X) (t : ℝ) : v x t ≠ 0 := (hδ.trans_le (hb x t)).ne'
  have hd (x : X) (s : ℝ) : HasDerivAt (L x) (v x s) s :=
    intervalIntegral.integral_hasDerivAt_right ((hc x).intervalIntegrable _ _)
      ((hc x).stronglyMeasurableAtFilter _ _) (hc x).continuousAt
  have hz (x : X) : L x 0 = 0 := intervalIntegral.integral_same
  have he (x : X) : StrictMono (L x) ∧ Function.Surjective (L x) :=
    length_onto (fun s => (hd x s).differentiableAt) (hz x) hδ (fun t =>
      (hb x t).trans_eq (hd x t).deriv.symm)
  let l := fun x => (he x).1.orderIsoOfSurjective (L x) (he x).2
  let u (x : X) : ℝ → ℝ := (l x).symm
  have hu (x : X) (s : ℝ) : L x (u x s) = s := (l x).apply_symm_apply s
  have huc (x : X) : Continuous (u x) := (l x).symm.continuous
  have hdu (x : X) (s : ℝ) : HasDerivAt (u x) (v x (u x s))⁻¹ s :=
    (hd x _).of_local_left_inverse (huc x).continuousAt (hn _ _) (.of_forall (hu x))
  refine ⟨u, inverse_family l (fun t =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hv 0 t),
    fun x => (he x).1.injective ((hu x 0).trans (hz x).symm),
    fun x => (l x).symm.strictMono, ?_, hdu, ?_⟩
  · intro x
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun s => (hdu x s).differentiableAt, ?_⟩
    rw [show deriv (u x) = (v x ∘ u x)⁻¹ from funext fun s => (hdu x s).deriv]
    exact ((hc x).comp (huc x)).inv₀ (fun _ => hn _ _)
  · intro x y hxy
    have hL : L x = L y := by unfold L; rw [hxy]
    funext s
    apply (he x).1.injective
    rw [hu, hL, hu]

/-- Signed arclength is unchanged by translation of the entire graph.
The scalar parameter is measured in the norm transported by `b`. -/
theorem length_arc {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Coeff ≃L[ℝ] W) {ρ a K : ℝ} {F : Coeff ≃ₜ Coeff}
    (H : Bounds (diff F) ρ a K) (hF : ContDiff ℝ 1 F) :
    ∃ u : Coeff → ℝ → ℝ, Continuous (fun p : Coeff × ℝ => u p.1 p.2) ∧
      (∀ x, u x 0 = 0) ∧ (∀ x, StrictMono (u x)) ∧ (∀ x, ContDiff ℝ 1 (u x)) ∧
      (∀ x s, ‖b (deriv (fun t => graph H x (u x t)) s)‖ = 1) ∧
      (∀ x y, (∀ t, graph H x t - x = graph H y t - y) → u x = u y) := by
  let v := fun x s => ‖b (field H hF (graph H x s))‖
  have hv : Continuous (Function.uncurry v) :=
    (b.continuous.comp ((cont_field H hF).comp (graph_continuous H))).norm
  let d := ‖b.symm.toContinuousLinearMap‖ + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hb (x : Coeff) (t : ℝ) : 1 / d ≤ v x t := by
    let w := field H hF (graph H x t)
    have he : ‖b.symm (b w)‖ ≤ ‖b.symm.toContinuousLinearMap‖ * ‖b w‖ :=
      b.symm.toContinuousLinearMap.le_opNorm (b w)
    rw [b.symm_apply_apply, show ‖w‖ = 1 from field_norm H hF _] at he
    apply (div_le_iff₀' hd).mpr
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hp (x : Coeff) (t : ℝ) : 0 < v x t := (one_div_pos.mpr hd).trans_le (hb x t)
  obtain ⟨u, hc, hz, hm, hs, hu, he⟩ := inverse_speed v hv (one_div_pos.mpr hd) hb
  refine ⟨u, hc, hz, hm, hs, ?_, ?_⟩
  · intro x s
    change ‖b (deriv (graph H x ∘ u x) s)‖ = 1
    rw [((graph_deriv H hF x _).scomp s (hu x s)).deriv, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp _ _))]
    exact inv_mul_cancel₀ (hp _ _).ne'
  · intro x y hxy
    apply he
    funext t
    have h := (graph_deriv H hF x t).sub_const x
    rw [show (fun s => graph H x s - x) = (fun s => graph H y s - y) from funext hxy] at h
    unfold v
    rw [h.unique ((graph_deriv H hF y t).sub_const y)]

end
end LedrappierYoung.StrongArc.Cone.Backward
