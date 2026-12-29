import TheoremBBridge.VerticalReturn

/-!
# Differentiating a projectivization in a single fiber

The base point of the derivative can be any nonzero vector. Positive
homogeneity reduces every estimate to the unit sphere. Equivariance on
a punctured fiber suffices for the derivative identity.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d k : ℕ} {N M : Type}
    [MetricSpace N] [ChartedSpace E(d) N] [RiemannianBundle TX(d,N)]
    [MetricSpace M] [ChartedSpace E(k) M]

/-- Derivative of the projection to directions, taken in the vector variable. -/
def rayDerivative (d : ℕ) {N : Type} [MetricSpace N] [ChartedSpace E(d) N]
    (J : V → N) (v : V) : V →L[ℝ] TangentSpace I(d) (J v) :=
  (mfderiv 𝓘(ℝ, V) I(d) J v).comp
    (NormedSpace.fromTangentSpace v).symm.toContinuousLinearMap

theorem norm_ray_germ {v : V} {f g : V → N} (h : f =ᶠ[𝓝 v] g) (w : V) :
    ‖rayDerivative d f v w‖ = ‖rayDerivative d g v w‖ := by
  have hc (x y : N) (hy : x = y) (u : TangentSpace I(d) x) :
      ‖tangentSpaceCast I(d) x y u‖ = ‖u‖ := by subst y; rfl
  unfold rayDerivative
  rw [h.mfderiv_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact hc _ _ h.eq_of_nhds.symm _

theorem norm_ray_linear {v : V} {g : W → N} (L : V →L[ℝ] W)
    (hg : MDifferentiableAt 𝓘(ℝ, W) I(d) g (L v)) (w : V) :
    ‖rayDerivative d (g ∘ L) v w‖ = ‖rayDerivative d g (L v) (L w)‖ := by
  unfold rayDerivative
  rw [mfderiv_comp v hg L.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
  rfl

theorem norm_ray_action {v : V} {g : W → N} {J : V → N} {F : N → N}
    (L : V →L[ℝ] W) (hg : MDifferentiableAt 𝓘(ℝ, W) I(d) g (L v))
    (hJ : MDifferentiableAt 𝓘(ℝ, V) I(d) J v) (hF : MDifferentiableAt I(d) I(d) F (J v))
    (he : F ∘ J =ᶠ[𝓝 v] g ∘ L) (w : V) :
    ‖mfderiv I(d) I(d) F (J v) (rayDerivative d J v w)‖ =
      ‖rayDerivative d g (L v) (L w)‖ := by
  rw [← norm_ray_linear L hg, ← norm_ray_germ he]
  unfold rayDerivative
  rw [mfderiv_comp v hF hJ]
  rfl

omit [RiemannianBundle TX(d,N)] in
theorem ray_vertical {v : V} {J : V → N} {proj : N → M} {x : M}
    (hJ : MDifferentiableAt 𝓘(ℝ, V) I(d) J v)
    (hp : MDifferentiableAt I(d) I(k) proj (J v)) (he : proj ∘ J =ᶠ[𝓝 v] fun _ => x) (w : V) :
    mfderiv I(d) I(k) proj (J v) (rayDerivative d J v w) = 0 := by
  unfold rayDerivative
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp v hp hJ,
    he.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_apply]
  simp

theorem norm_ray_le {v : V} (hv : v ≠ 0) {J : V → N}
    (hJ : ∀ u, u ≠ 0 → MDifferentiableAt 𝓘(ℝ, V) I(d) J u)
    (hr : ∀ u, u ≠ 0 → ∀ t : ℝ, 0 < t → J (t • u) = J u)
    {K : ℝ} (hK : ∀ u, ‖u‖ = 1 → ‖rayDerivative d J u‖ ≤ K) (w : V) :
    ‖rayDerivative d J v w‖ ≤ K * (‖w‖ / ‖v‖) := by
  let L := ‖v‖⁻¹ • ContinuousLinearMap.id ℝ V
  have hpos := norm_pos_iff.mpr hv
  have hnorm (u : V) : ‖L u‖ = ‖u‖ / ‖v‖ := by
    change ‖‖v‖⁻¹ • u‖ = _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  have hunit : ‖L v‖ = 1 := by rw [hnorm, div_self hpos.ne']
  have hne : L v ≠ 0 := norm_pos_iff.mp (hunit.symm ▸ zero_lt_one)
  have he : J ∘ L =ᶠ[𝓝 v] J := by
    filter_upwards [eventually_ne_nhds hv] with u hu
    exact hr u hu _ (inv_pos.mpr hpos)
  rw [← norm_ray_germ he, norm_ray_linear L (hJ _ hne), ← hnorm]
  exact ((rayDerivative d J (L v)).le_opNorm (L w)).trans
    (mul_le_mul_of_nonneg_right (hK _ hunit) (norm_nonneg _))

end
end LedrappierYoung.Vertical
