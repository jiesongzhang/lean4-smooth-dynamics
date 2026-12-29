import TheoremBBridge.VerticalDerivative

/-!
# The actual tangent map on rays

Only the forward action at time one is supplied. We obtain the inverse
action and the norm comparison for every iterate by the chain rule.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N]
    [MetricSpace M] [ChartedSpace E(k) M]
    {F : N ≃ N} {f : M ≃ M} {proj : N → M} {J : ∀ x : M, TangentSpace I(k) x → N}

/-- One step of the lifted action, tested on nonzero vectors. -/
def RayAction (k : ℕ) {N M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    (F : N ≃ N) (f : M ≃ M) (J : ∀ x : M, TangentSpace I(k) x → N) : Prop :=
  ∀ x, ∀ v : TangentSpace I(k) x, v ≠ 0 →
    F (J x v) = J (f x) (mfderiv I(k) I(k) f x v)

theorem tangent_injective (hf : ContMDiff I(k) I(k) 1 f)
    (hi : ContMDiff I(k) I(k) 1 f.symm) (x : M) :
    Function.Injective (mfderiv I(k) I(k) f x) := by
  have hinj : Function.Injective (mfderiv I(k) I(k) (f.symm ∘ f) x) := by
    rw [show f.symm ∘ f = id from funext f.symm_apply_apply, mfderiv_id]
    exact fun _ _ h => h
  rw [mfderiv_comp x (hi.mdifferentiable one_ne_zero _) (hf.mdifferentiable one_ne_zero _)]
    at hinj
  intro v w h
  exact hinj (congrArg (mfderiv I(k) I(k) f.symm (f x)) h)

omit [MetricSpace N] in
theorem RayAction.symm (h : RayAction k F f J) (hf : ContMDiff I(k) I(k) 1 f)
    (hi : ContMDiff I(k) I(k) 1 f.symm) : RayAction k F.symm f.symm J := by
  intro x v hv
  apply F.injective
  have hne := (map_ne_zero_iff _ (tangent_injective hi hf x)).mpr hv
  rw [F.apply_symm_apply, h _ _ hne, ← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp x (hf.mdifferentiable one_ne_zero _) (hi.mdifferentiable one_ne_zero _)]
  change J x v = J ((f ∘ f.symm) x) (mfderiv I(k) I(k) (f ∘ f.symm) x v)
  rw [show f ∘ f.symm = id from funext f.apply_symm_apply, mfderiv_id]
  rfl

omit [MetricSpace N] in
theorem RayAction.iterate (h : RayAction k F f J) (hf : ContMDiff I(k) I(k) 1 f)
    (hi : ContMDiff I(k) I(k) 1 f.symm) {x : M} {v : TangentSpace I(k) x} (hv : v ≠ 0)
    (n : ℕ) :
    mfderiv I(k) I(k) (f^[n]) x v ≠ 0 ∧
      F^[n] (J x v) = J (f^[n] x) (mfderiv I(k) I(k) (f^[n]) x v) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, Function.iterate_zero, mfderiv_id]
    exact ⟨hv, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ', Function.iterate_succ',
      mfderiv_comp x (hf.mdifferentiable one_ne_zero _)
        ((hf.iterate n).mdifferentiable one_ne_zero _),
      ContinuousLinearMap.comp_apply, Function.comp_apply, Function.comp_apply, ih.2, h _ _ ih.1]
    exact ⟨(map_ne_zero_iff _ (tangent_injective hf hi _)).mpr ih.1, rfl⟩

variable [RiemannianBundle TX(k,M)]

/-- Intrinsic infinitesimal hypotheses on the projection to rays. Only a
kernel inclusion is needed, with no quantitative inverse derivative bound. -/
structure RayProjection (d k : ℕ) {N M : Type} [MetricSpace N] [ChartedSpace E(d) N]
    [MetricSpace M] [ChartedSpace E(k) M] [RiemannianBundle TX(k,M)] (proj : N → M)
    (J : ∀ x : M, TangentSpace I(k) x → N) : Prop where
  diff : ∀ x v, v ≠ 0 → MDifferentiableAt 𝓘(ℝ, TangentSpace I(k) x) I(d) (J x) v
  radial : ∀ x v, v ≠ 0 → ∀ t : ℝ, 0 < t → J x (t • v) = J x v
  fiber : ∀ x v, v ≠ 0 → proj (J x v) = x
  kernel : ∀ x v, v ≠ 0 → ∀ w, rayDerivative d (J x) v w = 0 → ∃ t : ℝ, w = t • v

theorem RayProjection.vertical (P : RayProjection d k proj J)
    (hp : ContMDiff I(d) I(k) 1 proj) {x : M} {v : TangentSpace I(k) x}
    (hv : v ≠ 0) (w : TangentSpace I(k) x) :
    mfderiv I(d) I(k) proj (J x v) (rayDerivative d (J x) v w) = 0 := by
  refine ray_vertical (P.diff x _ hv) (hp.mdifferentiable one_ne_zero _) (x := x) ?_ w
  filter_upwards [eventually_ne_nhds hv] with u hu
  exact P.fiber x _ hu

variable [RiemannianBundle TX(d,N)]

/-- A bound only at the endpoint and on its unit sphere suffices. -/
theorem RayProjection.iterate_le (P : RayProjection d k proj J) (h : RayAction k F f J)
    (hf : ContMDiff I(k) I(k) 1 f) (hi : ContMDiff I(k) I(k) 1 f.symm)
    (hF : ContMDiff I(d) I(d) 1 F)
    {x : M} {v : TangentSpace I(k) x} (hv : v ≠ 0) (w : TangentSpace I(k) x)
    (n : ℕ) {K : ℝ} (hK : ∀ u, ‖u‖ = 1 → ‖rayDerivative d (J (f^[n] x)) u‖ ≤ K) :
    tangentNorm d F (J x v) (rayDerivative d (J x) v w) n ≤
      K * (tangentNorm k f x w n / tangentNorm k f x v n) := by
  have hne := (h.iterate hf hi hv n).1
  have he : F^[n] ∘ J x =ᶠ[𝓝 v] J (f^[n] x) ∘ mfderiv I(k) I(k) (f^[n]) x := by
    filter_upwards [eventually_ne_nhds hv] with u hu
    exact (h.iterate hf hi hu n).2
  unfold tangentNorm
  rw [norm_ray_action _ (P.diff _ _ hne) (P.diff x _ hv)
    ((hF.iterate n).mdifferentiable one_ne_zero _) he]
  exact norm_ray_le hne (P.diff _) (P.radial _) hK _

end
end LedrappierYoung.Vertical
