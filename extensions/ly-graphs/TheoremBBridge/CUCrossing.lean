import TheoremBBridge.CUFoliation

/-!
# Intersection with the complementary strong graph

Projection of a center-unstable graph to the slow coordinate has
Lipschitz constant strictly below one. This yields a unique intersection
with any complete transverse graph of slope at most one. Applying this
to the strong graph in reverse coordinates gives a global product
property for the two weighted orbit relations on the covering space.
-/

open Filter Set
open scoped NNReal Topology BoundedContinuousFunction

namespace LedrappierYoung.StrongArc.Cone.CU

noncomputable section

open Backward (diff)

variable {r : Fin 3 → ℝ} {ρ K : ℝ}
variable {F : Coeff ≃ₜ Coeff} (H : Bounds (diff F) ρ r K)

theorem slow_lipschitz (x : Coeff) (s t : ℝ × ℝ) :
    |graph H x s 0 - graph H x t 0| ≤ K * ‖s - t‖ := by
  let B := expansion_bounds H x
  have hs := B.slow 0 (orbit B s 1) (orbit B t 1)
  rw [orbit_rec B s 0,orbit_rec B t 0,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_sub,abs_mul,abs_of_pos H.rate] at hs
  have hl : ‖orbit B s 1 - orbit B t 1‖ ≤ ‖s - t‖ :=
    ((orbit B s - orbit B t).norm_coe_le_norm 1).trans (orbit_lip _ _ _)
  rw [graph,graph,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  apply le_of_mul_le_mul_left _ H.rate
  exact hs.trans ((mul_le_mul_of_nonneg_left hl
    (mul_nonneg H.pos H.rate.le)).trans_eq (by ring))

theorem crosses (x : Coeff) (g : ℝ → Coeff) (he : ∀ t, g t 0 = t)
    (hg : ∀ s t, ‖g s - g t‖ ≤ |s-t|) :
    ∃! t, label H (g t) = label H x := by
  let φ (t : ℝ) := graph H x (axes (g t) - axes x) 0
  have hp : ContractingWith ⟨K,H.pos⟩ φ := by
    refine ⟨H.small,LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    rw [Real.dist_eq,Real.dist_eq]
    refine (slow_lipschitz H x _ _).trans (mul_le_mul_of_nonneg_left ?_ H.pos)
    rw [sub_sub_sub_cancel_right,← map_sub]
    exact (axes_norm _).trans (hg _ _)
  have iff_fixed (t : ℝ) : label H (g t) = label H x ↔ Function.IsFixedPt φ t := by
    rw [label_iff_graph]
    constructor
    · intro h
      exact (congrArg (fun v : Coeff => v 0) h.symm).trans (he t)
    intro h
    exact coords_ext (by rw [graph_axes,add_sub_cancel]) ((he t).trans h.symm)
  exact ⟨hp.fixedPoint φ,(iff_fixed _).mpr hp.fixedPoint_isFixedPt,
    fun t ht => hp.fixedPoint_unique ((iff_fixed t).mp ht)⟩

def flip (x : Coeff) : Coeff := fun i => x i.rev

theorem flip_flip (x : Coeff) : flip (flip x) = x :=
  funext fun i => congrArg x (Fin.rev_rev i)

theorem flip_sub (u v : Coeff) : flip u - flip v = flip (u - v) := rfl

theorem flip_norm (x : Coeff) : ‖flip x‖ = ‖x‖ := by
  have h (v : Coeff) : ‖flip v‖ ≤ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact coeff_le _ _
  exact le_antisymm (h _) ((congrArg norm (flip_flip x)).symm.trans_le (h _))

variable {G : Coeff ≃ₜ Coeff} {σ a L : ℝ} (P : Backward.Bounds (diff G) σ a L)

theorem reverse_weight (hG : ∀ x, G.symm (flip x) = flip (F x)) (x y : Coeff) (n : ℕ) :
    ‖G.symm^[n] (flip y) - G.symm^[n] (flip x)‖ = ‖F^[n] y - F^[n] x‖ := by
  have he := Function.Semiconj.iterate_right
    (show Function.Semiconj flip F G.symm from fun z => (hG z).symm) n
  rw [← he y,← he x,flip_sub,flip_norm]

include H P in
theorem global_product (hG : ∀ x, G.symm (flip x) = flip (F x)) (x y : Coeff) :
    ∃! z : Coeff, (∃ C : ℝ, ∀ n : ℕ, ρ^n * ‖F.symm^[n] z - F.symm^[n] x‖ ≤ C) ∧
      (∃ C : ℝ, ∀ n : ℕ, σ^n * ‖F^[n] z - F^[n] y‖ ≤ C) := by
  let g (t : ℝ) := flip (Backward.graph P (flip y) (t - y 0))
  have he (t : ℝ) : g t 0 = t := by
    change Backward.graph P (flip y) (t - y 0) 2 = t
    rw [Backward.graph_height]
    exact add_sub_cancel _ _
  have hg (s t : ℝ) : ‖g s - g t‖ ≤ |s-t| := by
    change ‖flip (Backward.graph P (flip y) (s - y 0) -
      Backward.graph P (flip y) (t - y 0))‖ ≤ _
    rw [flip_norm,Backward.graph_norm,sub_sub_sub_cancel_right]
  obtain ⟨t,ht,hu⟩ := crosses H x g he hg
  refine ⟨g t,⟨(label_iff H _ _).mp ht,⟨|t-y 0|,fun n => ?_⟩⟩,?_⟩
  · rw [← reverse_weight hG]
    change σ^n * ‖G.symm^[n] (flip (flip _)) - _‖ ≤ _
    rw [flip_flip]
    exact Backward.graph_bound _ _ _ _
  rintro z ⟨hz,C,hC⟩
  have hw (n : ℕ) : σ^n * ‖G.symm^[n] (flip z) - G.symm^[n] (flip y)‖ ≤ C := by
    rw [reverse_weight hG]
    exact hC n
  have hez : g (z 0) = z :=
    (congrArg flip (Backward.graph_unique P hw).symm).trans (flip_flip z)
  have hz' := (label_iff H x z).mpr hz
  exact hez.symm.trans (congrArg g (hu _ ((congrArg (label H) hez).trans hz')))

end
end LedrappierYoung.StrongArc.Cone.CU
