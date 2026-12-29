import TheoremBBridge.CUPlane

/-!
# Global center-unstable foliation in the cover

A leaf is labelled by its intersection with the first coordinate axis.
The label together with the remaining two coordinates is a homeomorphism.
Its fibers are exactly the weighted backward classes, each parametrized
by an isometric C¹ embedding in the coefficient sup norm. The induced
action on the label is a homeomorphism of the real line.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (diff)

set_option maxHeartbeats 120000

variable {r : Fin 3 → ℝ} {ρ K : ℝ}
variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ r K)

def transversal (s : ℝ) : Coeff := Pi.single 0 s

theorem transversal_cont : Continuous transversal := by
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [transversal,Pi.single_eq_same]
    exact continuous_id
  simp only [transversal,Pi.single_eq_of_ne hi]
  exact continuous_const

theorem transverse_axes (s : ℝ) : axes (transversal s) = 0 := by
  simp [transversal,axes_apply]

theorem transverse_point (v : Coeff) (hv : axes v = 0) : transversal (v 0) = v := by
  apply funext
  intro i
  by_cases hi : i = 0
  · subst i
    simp [transversal]
  rw [transversal,Pi.single_eq_of_ne hi,axes_eq hv i hi]
  simp

theorem coords_ext {v w : Coeff} (h : axes v = axes w) (he : v 0 = w 0) : v = w := by
  apply funext
  intro i
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases i
  · exact he
  · exact h₁
  · exact h₂

theorem axes_norm (v : Coeff) : ‖axes v‖ ≤ ‖v‖ := by
  rw [axes_apply,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (coeff_le _ _) (coeff_le _ _)

theorem graph_isometry (x : Coeff) : Isometry (graph H x) := by
  apply Isometry.of_dist_eq
  intro s t
  rw [dist_eq_norm,dist_eq_norm]
  refine le_antisymm (graph_lip H x s t) ?_
  have h := axes_norm (graph H x s - graph H x t)
  rwa [map_sub,graph_axes,graph_axes,add_sub_add_left_eq_sub] at h

def label (x : Coeff) := graph H x (-axes x) 0

theorem label_cont : Continuous (label H) := by
  have hp : Continuous (fun x : Coeff => (x,-axes x)) := continuous_id.prodMk axes.continuous.neg
  have h := (graph_continuous H).comp hp
  simp only [Function.comp_def] at h
  unfold label
  exact continuous_pi_iff.mp h 0

theorem label_graph (x : Coeff) (s : ℝ × ℝ) : label H (graph H x s) = label H x := by
  rw [label,graph_axes,← graph_recenter,show s + -(axes x + s) = -axes x by abel]
  rfl

theorem label_transverse (u : ℝ) : label H (transversal u) = u := by
  rw [label,transverse_axes,neg_zero,graph_zero]
  simp [transversal]

theorem reconstruct (x : Coeff) : graph H (transversal (label H x)) (axes x) = x := by
  have h : axes (graph H x (-axes x)) = 0 := by rw [graph_axes,add_neg_cancel]
  rw [label,transverse_point _ h,← graph_recenter,neg_add_cancel,graph_zero]

def foliation : Coeff ≃ₜ ℝ × (ℝ × ℝ) where
  toFun x := (label H x, axes x)
  invFun p := graph H (transversal p.1) p.2
  left_inv x := reconstruct H x
  right_inv p := by
    simp only [label_graph,label_transverse,graph_axes,transverse_axes,zero_add]
  continuous_toFun := (label_cont H).prodMk axes.continuous
  continuous_invFun := by
    have hp : Continuous (fun p : ℝ × (ℝ × ℝ) => (transversal p.1,p.2)) :=
      (transversal_cont.comp continuous_fst).prodMk continuous_snd
    have h := (graph_continuous H).comp hp
    simp only [Function.comp_def] at h
    exact h

theorem label_iff_graph (x y : Coeff) : label H y = label H x ↔
    y = graph H x (axes y - axes x) := by
  constructor
  · intro h
    apply (foliation H).injective
    change (label H y, axes y) = (label H (graph H x _), axes (graph H x _))
    rw [label_graph,graph_axes,add_sub_cancel,h]
  intro h
  exact (congrArg (label H) h).trans (label_graph H _ _)

theorem label_iff (x y : Coeff) : label H y = label H x ↔
    ∃ C : ℝ, ∀ n : ℕ, ρ^n * ‖F.symm^[n] y - F.symm^[n] x‖ ≤ C := by
  rw [label_iff_graph]
  constructor
  · intro h
    refine ⟨‖axes y - axes x‖, fun n => ?_⟩
    have h₀ := graph_bound H x (axes y - axes x) n
    rwa [← h] at h₀
  rintro ⟨C,hC⟩
  exact graph_unique H hC

theorem label_map (x y : Coeff) :
    label H (F y) = label H (F x) ↔ label H y = label H x := by
  rw [label_iff,label_iff]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C/ρ,fun n => (le_div_iff₀ H.rate).mpr ?_⟩
    have hn := h (n+1)
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      F.symm_apply_apply,F.symm_apply_apply,pow_succ] at hn
    rw [mul_right_comm]
    exact hn
  rintro ⟨C,h⟩
  refine ⟨max ‖F y - F x‖ (ρ*C),?_⟩
  rintro (_|n)
  · simpa only [Function.iterate_zero_apply,pow_zero,one_mul] using
      (le_max_left ‖F y - F x‖ (ρ*C))
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
    F.symm_apply_apply,F.symm_apply_apply,pow_succ',mul_assoc]
  exact le_max_of_le_right (mul_le_mul_of_nonneg_left (h n) H.rate.le)

/-- The map induced by the lifted dynamics on center-unstable leaves. -/
def onLeaves : ℝ ≃ₜ ℝ where
  toFun a := label H (F (transversal a))
  invFun a := label H (F.symm (transversal a))
  left_inv a := by
    apply Eq.trans _ (label_transverse H a)
    apply (label_map H _ _).mp
    rw [F.apply_symm_apply,label_transverse]
  right_inv a := by
    calc
      _ = label H (F (F.symm (transversal a))) := (label_map H _ _).mpr (label_transverse H _)
      _ = _ := by rw [F.apply_symm_apply,label_transverse]
  continuous_toFun := (label_cont H).comp (F.continuous.comp transversal_cont)
  continuous_invFun := (label_cont H).comp (F.symm.continuous.comp transversal_cont)

theorem leaf_dynamics : Function.Semiconj (label H) F (onLeaves H) := by
  intro x
  exact (label_map H _ _).mpr (label_transverse H (label H x)).symm

end
end LedrappierYoung.StrongArc.Cone.CU
