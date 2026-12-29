import TheoremBBridge.SlopeUnstableLength

/-!
# Backward containment for graphs in signed arclength

The speed normalization and the sup norm of the tangent field imply a
global positive lower bound on the derivative of the height parameter.
Thus the inverse height is differentiable everywhere. Differentiating the
reparametrization directly gives the nonexpansion of signed arclength.
-/

open Filter Set
open scoped Topology ContDiff

namespace LedrappierYoung.StrongArc.Cone.Backward

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ a K : ℝ} {F : Coeff ≃ₜ Coeff}

private theorem height_inverse {u : ℝ → ℝ} (hz : u 0 = 0) (hm : StrictMono u)
    (hs : ContDiff ℝ 1 u) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ t, δ ≤ deriv u t) :
    ∃ v : ℝ → ℝ, Differentiable ℝ v ∧ ∀ t, u (v t) = t := by
  have hu := hs.differentiable one_ne_zero
  have he := mul_sub_le_image_sub_of_le_deriv hu hd
  have hsurj : Function.Surjective u := by
    intro y
    let z := |y| / δ
    have hz' : 0 ≤ z := div_nonneg (abs_nonneg _) hδ.le
    have heq : δ * z = |y| := mul_div_cancel₀ _ hδ.ne'
    have hy : y ∈ Icc (u (-z)) (u z) := by
      constructor
      · linarith only [he (neg_nonpos.mpr hz'), hz, heq, neg_le_abs y]
      · linarith only [he hz', hz, heq, le_abs_self y]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (neg_le_self hz') hu.continuous.continuousOn hy
    exact ⟨x, hx⟩
  let e := hm.orderIsoOfSurjective u hsurj
  have hv (t : ℝ) : u (e.symm t) = t := e.apply_symm_apply t
  refine ⟨e.symm, fun s => ?_, hv⟩
  exact ((hu (e.symm s)).hasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (hδ.trans_le (hd _)).ne' (.of_forall hv)).differentiableAt

theorem length_back (b : Coeff ≃L[ℝ] W) (H : Bounds (diff F) ρ a K)
    (hF : ContDiff ℝ 1 F) (hi : ContDiff ℝ 1 F.symm) (u : Coeff → ℝ → ℝ)
    (h0 : ∀ x, u x 0 = 0) (hm : ∀ x, StrictMono (u x)) (hs : ∀ x, ContDiff ℝ 1 (u x))
    (hn : ∀ x s, ‖b (deriv (fun t => graph H x (u x t)) s)‖ = 1)
    (hD : ∀ x, ‖b (fderiv ℝ F.symm x (field H hF x))‖ ≤ ‖b (field H hF x)‖)
    (x : Coeff) (s : ℝ) :
    ∃ t, |t| ≤ |s| ∧ F.symm (graph H x (u x s)) = graph H (F.symm x) (u (F.symm x) t) := by
  let c := fun y => graph H y ∘ u y
  have hd (y : Coeff) (t : ℝ) :
      HasDerivAt (c y) (deriv (u y) t • field H hF (c y t)) t :=
    (graph_deriv H hF y _).scomp t ((hs y).differentiable one_ne_zero t).hasDerivAt
  have hs' (y : Coeff) (t : ℝ) : ‖b (deriv (c y) t)‖ = 1 := hn y t
  have hw (y : Coeff) (t : ℝ) : |deriv (u y) t| * ‖b (field H hF (c y t))‖ = 1 := by
    have h := hs' y t
    rw [(hd y t).deriv, map_smul, norm_smul, Real.norm_eq_abs] at h
    exact h
  let y := F.symm x
  have hl (t : ℝ) : 1 / ‖b.toContinuousLinearMap‖ ≤ deriv (u y) t := by
    have h := b.toContinuousLinearMap.le_opNorm (field H hF (c y t))
    rw [field_norm, mul_one] at h
    have hn' : 0 ≤ deriv (u y) t := (hm y).monotone.deriv_nonneg
    apply (div_le_iff₀ b.norm_pos).mpr
    rw [← hw y t, abs_of_nonneg hn']
    exact mul_le_mul_of_nonneg_left h hn'
  obtain ⟨v, hv, hev⟩ := height_inverse (h0 y) (hm y) (hs y) (one_div_pos.mpr b.norm_pos) hl
  let q : ℝ → Coeff := F.symm ∘ c x
  let p := fun t => v (q t 2 - y 2)
  have hq (t : ℝ) : HasDerivAt q
      (fderiv ℝ F.symm (c x t) (deriv (u x) t • field H hF (c x t))) t :=
    ((hi.differentiable one_ne_zero (c x t)).hasFDerivAt).comp_hasDerivAt t (hd x t)
  have hp : Differentiable ℝ p := by
    intro t
    exact (hv _).comp t ((differentiableAt_pi.mp (hq t).differentiableAt 2).sub_const (y 2))
  have hp0 : p 0 = 0 := by
    apply (hm y).injective
    change u y (v (q 0 2 - y 2)) = u y 0
    rw [hev, h0, show q 0 = y from by simp [q, c, y, h0, graph_zero], sub_self]
  have he : q = c y ∘ p := by
    funext t
    obtain ⟨a', _, ha'⟩ := graph_back H x (u x t)
    change q t = graph H y a' at ha'
    change q t = graph H y (u y (v (q t 2 - y 2)))
    rw [hev, ha', graph_height, add_sub_cancel_left]
  have hle (t : ℝ) : ‖deriv p t‖ ≤ 1 := by
    have hv' : ‖b (deriv q t)‖ ≤ 1 := by
      rw [(hq t).deriv, map_smul, map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)).trans_eq (hw x t)
    have hcy := (hd y (p t)).differentiableAt.hasDerivAt
    rw [he, (hcy.scomp t (hp t).hasDerivAt).deriv, map_smul, norm_smul, hs', mul_one] at hv'
    exact hv'
  refine ⟨p s, ?_, congrFun he s⟩
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hp t) (fun t _ => hle t) (mem_univ (0:ℝ)) (mem_univ s)
  simpa only [hp0, sub_zero, one_mul, Real.norm_eq_abs] using h

end
end LedrappierYoung.StrongArc.Cone.Backward
