import TheoremBBridge.CJTransform
import TheoremBBridge.CJLimit

/-! # A uniformly contracting family on continuous jet sections -/

open Set Filter Metric
open scoped Topology NNReal

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

variable {X : Type} [MetricSpace X] [CompactSpace X]
    {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ K : ℝ}
    {D : X → Coeff →L[ℝ] Coeff} {J : X → Coeff → Coeff}
    {m : X → ℝ} {p : X → Coeff}

structure ContinuousData (f : X ≃ X) (D : X → Coeff →L[ℝ] Coeff)
    (J : X → Coeff → Coeff) (m : X → ℝ) : Prop where
  forward : Continuous f
  backward : Continuous f.symm
  action : Continuous fun z : X × Coeff => D z.1 z.2
  variation : Continuous fun z : X × Coeff => J z.1 z.2
  pivot : Continuous m
  nz : ∀ x, m x ≠ 0

namespace ContinuousData

variable (H : ContinuousData f D J m)
include H

set_option maxHeartbeats 800000 in
theorem jet_cont {A : Type} [TopologicalSpace A]
    {q v : A → C(X,Coeff)} {x : A → X}
    (hq : Continuous q) (hv : Continuous v) (hx : Continuous x) :
    Continuous (fun a => jet f D J r m (q a) (v a) (x a)) := by
  have hr {u : A → C(X,Coeff)} {y : A → X} (hu : Continuous u)
      (hy : Continuous y) (i : Fin 3) :
      Continuous (fun a => rowError D r (y a) (u a (y a)) i) :=
    ((continuous_apply i).comp (H.action.comp (hy.prodMk (hu.eval hy)))).sub
      (continuous_const.mul ((continuous_apply i).comp (hu.eval hy)))
  have ht {y : A → X} (hy : Continuous y) (i : Fin 3) :
      Continuous (fun a => jetRow D J r (q a) (v a) (y a) i) :=
    ((continuous_apply i).comp (H.variation.comp (hy.prodMk (hq.eval hy)))).add
      (hr hv hy i)
  have hc {y : A → X} (hy : Continuous y) (i : Fin 3) :
      Continuous (fun a => jetCorr f D J r m (q a) (v a) (y a) i) :=
    (ht hy i).sub (((ht hy 1).mul ((continuous_apply i).comp
      (hq.eval (H.forward.comp hy)))).add ((hr hq hy 1).mul
      ((H.pivot.comp hy).mul ((continuous_apply i).comp
        (hv.eval (H.forward.comp hy))))))
  refine continuous_pi fun i => ?_
  by_cases hi : i < 1
  · simp only [jet,ite_eq_left hi]
    exact ((continuous_const.mul ((continuous_apply i).comp (hv.eval
      (H.backward.comp hx)))).add (hc (H.backward.comp hx) i)).div
      (H.pivot.comp (H.backward.comp hx)) (fun _ => H.nz _)
  by_cases hj : 1 < i
  · simp only [jet,ite_eq_right hi,ite_eq_left hj]
    exact (((H.pivot.comp hx).mul ((continuous_apply i).comp
      (hv.eval (H.forward.comp hx)))).sub (hc hx i)).div_const _
  simp only [jet,ite_eq_right hi,ite_eq_right hj]
  exact continuous_const

def lift (H : ContinuousData f D J m) (r : Fin 3 → ℝ) (q v : C(X,Coeff)) : C(X,Coeff) :=
  ⟨jet f D J r m q v,H.jet_cont (q := fun _ => q) (v := fun _ => v)
    continuous_const continuous_const continuous_id⟩

theorem continuous_lift (v : C(X,Coeff)) :
    Continuous (fun q => H.lift r q v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact H.jet_cont (v := fun _ => v) continuous_fst continuous_const continuous_snd

theorem contraction (h : Narrow D r δ γ) (W : Window r δ m K)
    {q : C(X,Coeff)} (hq : ∀ x, ‖q x‖ ≤ 1) :
    ContractingWith (⟨K,W.pos⟩ : ℝ≥0) (H.lift r q) := by
  refine ⟨W.lt,LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  change dist (H.lift r q v) (H.lift r q w) ≤ K * dist v w
  rw [dist_eq_norm,dist_eq_norm]
  exact (ContinuousMap.norm_le _ (mul_nonneg W.pos (norm_nonneg _))).mpr
    (fun x => jet_lip h W hq (v := v) (w := w)
      (fun y => (v-w).norm_coe_le_norm y) f J x)

/-- The base iterates stay in the unit ball and converge to the prescribed
line by uniqueness of normalized invariant representatives. -/
theorem iterates (h : Narrow D r δ γ) (P : Line f D 1 p) :
    ∃ u : ℕ → C(X,Coeff), u 0 = 0 ∧ (∀ n x, ‖u n x‖ ≤ 1) ∧
      (∀ n, ⇑(u (n+1)) = update f D r 1 (u n)) ∧
      Tendsto u atTop (𝓝 (⟨p,P.cont⟩ : C(X,Coeff))) := by
  obtain ⟨L,hl,hl',hL⟩ := h.factor
  let S := closedBall (0 : C(X,Coeff)) 1
  let F : C(X,Coeff) → C(X,Coeff) := fun q =>
    ⟨update f D r 1 q,continuous_update H.forward H.backward
      (fun _ hu => H.action.comp (continuous_id.prodMk hu)) r 1 q.continuous⟩
  have hb (u : C(X,Coeff)) : u ∈ S ↔ ∀ x, ‖u x‖ ≤ 1 := by
    unfold S
    rw [mem_closedBall,dist_zero_right,u.norm_le zero_le_one]
  have hm : MapsTo F S S := fun q hq =>
    (hb _).mpr (update_le h hL ((hb _).mp hq) hl hl' f 1)
  have hc : ContractingWith (⟨L,hl⟩ : ℝ≥0) (hm.restrict F S S) := by
    refine ⟨hl',LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (F u.val) (F v.val) ≤ L * dist u.val v.val
    rw [dist_eq_norm,dist_eq_norm]
    refine (ContinuousMap.norm_le _ (mul_nonneg hl (norm_nonneg _))).mpr fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hl (norm_nonneg _))).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact update_lip h hL ((hb _).mp u.property) ((hb _).mp v.property)
      (fun y => (u.val - v.val).norm_coe_le_norm y) hl f 1 x i
  have h₀ : (0 : C(X,Coeff)) ∈ S := mem_closedBall_self zero_le_one
  obtain ⟨u,hu,he,ht,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc h₀ (edist_ne_top _ _)
  have hu' : Line f D 1 u := update_fixed h u.continuous ((hb u).mp hu)
    (fun x i => congrFun (congrArg (fun g : C(X,Coeff) => g x) he.eq) i)
  have heq : (⟨p,P.cont⟩ : C(X,Coeff)) = u :=
    ContinuousMap.ext (fun x => congrFun (h.unique P hu') x)
  rw [heq]
  exact ⟨fun n => F^[n] 0,rfl,fun n => (hb _).mp (hm.iterate n h₀),
    fun n => congrArg (fun u : C(X,Coeff) => ⇑u) (Function.iterate_succ_apply' F n 0),ht⟩

end ContinuousData
end
end LedrappierYoung.StrongArc.Cone.CenterJet
