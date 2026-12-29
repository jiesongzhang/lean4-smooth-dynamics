import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith

/-!
# Limits for the derivative of the center graph transform

A triangular iteration needs contraction in the second variable alone,
once the first variable is known to converge. Its dependence on the
first variable only needs to be continuous at the limit.
-/

open Filter Set
open scoped Topology NNReal

namespace LedrappierYoung.StrongArc.Cone.CenterJet

/-- The moving contractions need only converge at one fixed point. -/
theorem converge {B : Type} [MetricSpace B] {K : ℝ≥0} {G : ℕ → B → B}
    {v : ℕ → B} {b : B} (hG : ∀ n, ContractingWith K (G n))
    (hv : ∀ n, v (n+1) = G n (v n)) (hb : Tendsto (fun n => G n b) atTop (𝓝 b)) :
    Tendsto v atTop (𝓝 b) := by
  have hk : (K : ℝ) < 1 := (hG 0).1
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hh : 0 < (1-(K : ℝ))*(ε/2) := mul_pos (sub_pos.mpr hk) (half_pos hε)
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp hb _ hh
  have hd (m : ℕ) : dist (v (n+m)) b ≤ (K : ℝ)^m * dist (v n) b + ε/2 := by
    induction m with
    | zero => simp [(half_pos hε).le]
    | succ m ih =>
      rw [← Nat.add_assoc,hv,pow_succ']
      refine (dist_triangle _ (G (n+m) b) _).trans ?_
      refine (add_le_add ((hG _).dist_le_mul _ _) (hn (n+m) (Nat.le_add_right _ _)).le).trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left ih K.coe_nonneg]
  have hp : Tendsto (fun m : ℕ => (K : ℝ)^m * dist (v n) b) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg hk).mul_const (dist (v n) b)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨n+m,fun j hj => ?_⟩
  have he : j = n + (j - n) := by omega
  exact (show dist (v j) b ≤ (K : ℝ)^(j-n) * dist (v n) b + ε/2 from
    (congrArg (fun k => dist (v k) b) he).trans_le (hd _)).trans_lt
    (by linarith only [hm (j-n) (by omega)])

/-- Iterate any relation preserved by a continuous family of contractions. -/
theorem iterate {A B : Type} [TopologicalSpace A] [MetricSpace B] [CompleteSpace B]
    {K : ℝ≥0} {G : A → B → B} {u : ℕ → A} {a : A}
    {R : A → B → Prop} {v₀ : B} (hu : Tendsto u atTop (𝓝 a))
    (hK : ContractingWith K (G a)) (hG : ∀ n, ContractingWith K (G (u n)))
    (hc : ∀ b, Continuous (fun x => G x b))
    (hs : ∀ n b, R (u n) b → R (u (n+1)) (G (u n) b)) (h₀ : R (u 0) v₀) :
    ∃ (v : ℕ → B) (b : B), (∀ n, R (u n) (v n)) ∧ Tendsto v atTop (𝓝 b) := by
  let v : ℕ → B := Nat.rec v₀ (fun n w => G (u n) w)
  obtain ⟨b,hb,_,_⟩ := hK.exists_fixedPoint v₀ (edist_ne_top _ _)
  refine ⟨v,b,?_,converge hG (fun _ => rfl) ?_⟩
  · intro n
    induction n with
    | zero => exact h₀
    | succ n ih => exact hs n _ ih
  · have he := ((hc b).tendsto a).comp hu
    simpa only [Function.comp_def,hb.eq] using he

/-- Uniform convergence on the compact base works for every parameter
curve, even when the source of that curve is not compact. -/
theorem along_limit {X V : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : ℕ → C(X,V)} {a b : C(X,V)}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (z : ℝ → X)
    (h : ∀ n t, HasDerivAt (fun s => u n (z s)) (v n (z t)) t) (t : ℝ) :
    HasDerivAt (fun s => a (z s)) (b (z t)) t := by
  have hv' : TendstoUniformly (fun n s => v n (z s)) (fun s => b (z s)) atTop :=
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp hv).comp z
  exact hasDerivAt_of_tendstoUniformly (f := fun n s => u n (z s)) hv'
    (Eventually.of_forall h)
    (fun s => (ContinuousMap.tendsto_iff_tendstoUniformly.mp hu).tendsto_at (z s)) t

end LedrappierYoung.StrongArc.Cone.CenterJet
