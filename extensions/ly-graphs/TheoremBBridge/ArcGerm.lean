import TheoremBBridge.VerticalVelocity
import TheoremBBridge.SlopeArcSpeed

/-!
# Local integrability of strong lines

A regular integral curve through a point of the chosen arc has the
same germ, up to a continuous change of parameter. The parameter is
automatically differentiable. For the image of a unit speed arc its
inverse derivative has norm strictly below one under expansion.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs
open LedrappierYoung.StrongArc

variable {M V : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : ℝ} {f : C1PlusHolderDiffeo I(3) M α}
    {C : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {Q : SmoothFrame 3 M V} {z : V →L[ℝ] ℝ}
    {U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
    {arc : M → ℝ → M}


open DiskContraction

/-- Only local integral curves and uniqueness of their germs are required.
There is no dynamical assumption in these data. -/
structure IntegralArcs (arc : M → ℝ → M) (U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)) where
  r : ℝ
  hr : 0 < r
  origin : ∀ x, arc x 0 = x
  embedded : ∀ x, InjOn (arc x) (Icc (-r) r)
  smooth : ∀ x s, |s| ≤ r → ContMDiffAt 𝓘(ℝ, ℝ) I(3) 1 (arc x) s
  speed : ∀ x s, |s| ≤ r → ‖velocity 3 (arc x) s‖ = 1
  tangent : ∀ x s, |s| ≤ r → velocity 3 (arc x) s ∈ U (arc x s)
  unique : ∀ (x : M) (s : ℝ), |s| < r → ∀ (γ : ℝ → M) (t : ℝ),
    arc x s = γ t → ContMDiffAt 𝓘(ℝ, ℝ) I(3) 1 γ t → velocity 3 γ t ≠ 0 →
    (∀ᶠ u in 𝓝 t, velocity 3 γ u ∈ U (γ u)) →
    ∃ p : ℝ → ℝ, p s = t ∧ ContinuousAt p s ∧ arc x =ᶠ[𝓝 s] γ ∘ p

namespace IntegralArcs

variable (D : IntegralArcs arc U)

theorem image (hU : InvariantTangentLine 3 f U) (hu : ∀ z, 1 < lineExpansion 3 f U z)
    (x : M) {t : ℝ} (ht : |t| < D.r) :
    velocity 3 (⇑f ∘ arc x) t ∈ U (f (arc x t)) ∧
    1 < ‖velocity 3 (⇑f ∘ arc x) t‖ := by
  have h₁ := (D.smooth x t ht.le).mdifferentiableAt one_ne_zero
  have h₂ := f.holder.1.mdifferentiable one_ne_zero (arc x t)
  have hv : velocity 3 (⇑f ∘ arc x) t =
      mfderiv I(3) I(3) f (arc x t) (velocity 3 (arc x) t) := by
    rw [velocity,mfderiv_comp t h₂ h₁]
    rfl
  rw [hv]
  refine ⟨hU.invariant _ _ (D.tangent _ _ ht.le),?_⟩
  rw [hU.norm_eq _ (D.tangent _ _ ht.le),D.speed _ _ ht.le,mul_one]
  exact hu _

include Q in
theorem inverse_germ (hU : InvariantTangentLine 3 f U) (hu : ∀ z, 1 < lineExpansion 3 f U z)
    (x y : M) (s t : ℝ) (hs : |s| < D.r) (ht : |t| < D.r)
    (he : arc x s = (⇑f ∘ arc y) t) :
    ∃ p : ℝ → ℝ, p s = t ∧ DifferentiableAt ℝ p s ∧ ‖deriv p s‖ < 1 ∧
      arc x =ᶠ[𝓝 s] (⇑f ∘ arc y) ∘ p := by
  let γ := ⇑f ∘ arc y
  have hγ : ContMDiffAt 𝓘(ℝ,ℝ) I(3) 1 γ t := f.holder.1.contMDiffAt.comp t (D.smooth y t ht.le)
  have hnt : 1 < ‖velocity 3 γ t‖ := (D.image hU hu y ht).2
  have hn : velocity 3 γ t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hnt)
  have hua : ∀ᶠ u in 𝓝 t, velocity 3 γ u ∈ U (γ u) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with u hu'
    exact (D.image hU hu y hu').1
  obtain ⟨p,hp,hcp,hap⟩ := D.unique x s hs γ t he hγ hn hua
  have hdγ : MDifferentiableAt 𝓘(ℝ,ℝ) I(3) γ (p s) := hp.symm ▸ hγ.mdifferentiableAt one_ne_zero
  have hdp := differentiableAt_parameter hcp hdγ (by rwa [hp])
    (((D.smooth x s hs.le).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq hap.symm)
  refine ⟨p,hp,hdp,?_,hap⟩
  have hv := congrArg norm ((vel_congr (Q := Q) hap).trans
    (vel_comp hdp.hasDerivAt hdγ))
  rw [norm_smul,hp,vel,vel,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    D.speed x s hs.le] at hv
  by_contra! hh
  exact (one_lt_mul_of_le_of_lt hh hnt).ne hv

end IntegralArcs
end
end LedrappierYoung.Vertical
