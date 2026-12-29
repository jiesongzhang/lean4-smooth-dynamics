import TheoremBBridge.SlopeWindowUpdate
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Continuous invariant graphs from the derivative neighbourhood

The fixed point lives in the closed unit ball of continuous sections
over the whole base. No measure or recurrence assumption enters here.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
variable {D : X → Coeff →L[ℝ] Coeff} {i j : Fin 3} {p q : X → Coeff}
open scoped NNReal
open Metric

variable [TopologicalSpace X]

theorem continuous_update (hf : Continuous f) (hi : Continuous f.symm)
    (hD : ∀ u : X → Coeff, Continuous u → Continuous fun x => D x (u x))
    (r : Fin 3 → ℝ) (j : Fin 3) (hp : Continuous p) :
    Continuous (update f D r j p) := by
  have he (i : Fin 3) : Continuous (fun x => rowError D r x (p x) i) :=
    ((continuous_apply i).comp (hD p hp)).sub
      (continuous_const.mul ((continuous_apply i).comp hp))
  have hc (i : Fin 3) : Continuous (fun x => correction f D r j p x i) :=
    (he i).sub ((he j).mul (((continuous_apply i).comp hp).comp hf))
  refine continuous_pi fun i => ?_
  by_cases h : i < j
  · simp only [update,ite_eq_left h]
    exact ((continuous_const.mul (((continuous_apply i).comp hp).comp hi)).add
      ((hc i).comp hi)).div_const _
  by_cases h' : j < i
  · simp only [update,ite_eq_right h,ite_eq_left h']
    exact ((continuous_const.mul (((continuous_apply i).comp hp).comp hf)).sub (hc i)).div_const _
  simp only [update,ite_eq_right h,ite_eq_right h']
  exact continuous_const

theorem Narrow.exists_line [CompactSpace X]
    (H : Narrow D r δ γ) (hf : Continuous f) (hi : Continuous f.symm)
    (hD : ∀ u : X → Coeff, Continuous u → Continuous fun x => D x (u x)) (j : Fin 3) :
    ∃ p : X → Coeff, Line f D j p := by
  obtain ⟨K,hk,hk',hK⟩ := H.factor
  let S := closedBall (0 : C(X,Coeff)) 1
  let F : C(X,Coeff) → C(X,Coeff) := fun p =>
    ⟨update f D r j p,continuous_update hf hi hD r j p.continuous⟩
  have hb (u : C(X,Coeff)) : u ∈ S ↔ ∀ x, ‖u x‖ ≤ 1 := by
    unfold S
    rw [mem_closedBall,dist_zero_right,u.norm_le zero_le_one]
  have hm : MapsTo F S S := by
    intro p hp
    exact (hb _).mpr (update_le H hK ((hb p).mp hp) hk hk' f j)
  have hc : ContractingWith (⟨K,hk⟩ : ℝ≥0) (hm.restrict F S S) := by
    refine ⟨hk',LipschitzWith.of_dist_le_mul ?_⟩
    intro p q
    change dist (F p.val) (F q.val) ≤ K * dist p.val q.val
    rw [dist_eq_norm,dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg hk (norm_nonneg _))).mpr fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg _))).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact update_lip H hK ((hb _).mp p.property) ((hb _).mp q.property)
      (fun y => (p.val - q.val).norm_coe_le_norm y) hk f j x i
  obtain ⟨u,hu,he,_⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hm hc (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  refine ⟨u,update_fixed H u.continuous ((hb u).mp hu) ?_⟩
  intro x i
  exact congrFun (congrArg (fun g : C(X,Coeff) => g x) he.eq) i

end LedrappierYoung.StrongArc.Cone
