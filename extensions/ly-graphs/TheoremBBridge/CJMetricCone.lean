import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Tactic.Linarith

/-!
# Compatible positive definite forms as a convex set

All fibers retain their given topology. Besides positive definiteness
we track boundedness of the unit ellipsoid. A convex combination is
controlled by any summand of positive weight.
-/

open Set Bornology

namespace LedrappierYoung.SmoothMetric
noncomputable section

variable {V : Type} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousConstSMul ℝ V]

abbrev Form (V : Type) [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

structure Good (g : Form V) : Prop where
  symm : ∀ v w, g v w = g w v
  pos : ∀ v, v ≠ 0 → 0 < g v v
  bounded : IsVonNBounded ℝ {v | g v v < 1}

namespace Good
variable {g h : Form V}

omit [ContinuousConstSMul ℝ V] in
theorem nonneg (H : Good g) (v : V) : 0 ≤ g v v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (H.pos v hv).le

private theorem weighted (H : Good g) (K : Good h) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Good (a • g + b • h) := by
  refine ⟨fun v w => ?_,fun v hv => ?_,?_⟩
  · simp only [add_apply,smul_apply,
      H.symm v w,K.symm v w]
  · change 0 < a * g v v + b * h v v
    exact add_pos_of_pos_of_nonneg (mul_pos ha (H.pos v hv)) (mul_nonneg hb (K.nonneg v))
  let L := a⁻¹ • (ContinuousLinearMap.id ℝ V)
  refine (H.bounded.image L).subset ?_
  intro v hv
  change a * g v v + b * h v v < 1 at hv
  refine ⟨a • v,?_,inv_smul_smul₀ ha.ne' v⟩
  change g (a • v) (a • v) < 1
  rw [map_smul,map_smul]
  change a * (a * g v v) < 1
  exact (mul_le_of_le_one_left (mul_nonneg ha.le (H.nonneg v))
    (show a ≤ 1 by linarith)).trans_lt
    ((le_add_of_nonneg_right (mul_nonneg hb (K.nonneg v))).trans_lt hv)

theorem convex : Convex ℝ {g : Form V | Good g} := by
  intro g hg h hh a b ha hb hab
  rcases ha.eq_or_lt with e | ha'
  · rw [add_comm]
    exact weighted hh hg (by linarith) ha (by linarith)
  exact weighted hg hh ha' hb hab

end Good

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [ContinuousConstSMul ℝ V] in
theorem of_equiv {g : Form V} (e : V ≃L[ℝ] E)
    (hg : ∀ v w, g v w = inner ℝ (e v) (e w)) : Good g := by
  refine ⟨fun v w => ?_,fun v hv => ?_,?_⟩
  · rw [hg,hg,real_inner_comm]
  · rw [hg,real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (e.map_ne_zero_iff.mpr hv)) _
  refine ((NormedSpace.isVonNBounded_ball ℝ E 1).image e.symm.toContinuousLinearMap).subset ?_
  intro v hv
  refine ⟨e v,?_,e.symm_apply_apply _⟩
  change g v v < 1 at hv
  rw [hg,real_inner_self_eq_norm_sq] at hv
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith

end
end LedrappierYoung.SmoothMetric
