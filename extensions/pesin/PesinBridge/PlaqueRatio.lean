import PesinBridge.FastArea

/-!
# Local area ratios along immersed plaques

The two area formulae use the same parameter measure. On each small
measurable neighborhood, the quotient of the integrals is bounded by
the oscillation of the ratio of the continuous area factors.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Metric
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace InvariantGraphs

/-- A ratio of integrals over arbitrary sufficiently small measurable
neighborhoods approximates the pointwise ratio. -/
theorem exists_integral_ratio {P : Type*} [MetricSpace P] [ProperSpace P]
    [MeasurableSpace P] [BorelSpace P] (ν : Measure P)
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    {g h : P → ℝ} (hg : Continuous g) (hh : Continuous h) (hp : ∀ v, 0 < g v)
    (u : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 u, ∀ Z : Set P, MeasurableSet Z → Z ∈ 𝓝 u → Z ⊆ W →
      |(∫ v in Z, h v ∂ν) / (∫ v in Z, g v ∂ν) - h u / g u| < ε := by
  let a := h u / g u
  have hc : ContinuousAt (fun v => h v / g v) u :=
    hh.continuousAt.div hg.continuousAt (hp u).ne'
  have hW : ∀ᶠ v in 𝓝 u, h v / g v ∈ ball a (ε / 2) :=
    hc (ball_mem_nhds a (half_pos hε))
  refine ⟨closedBall u 1 ∩ {v | h v / g v ∈ ball a (ε / 2)},
    inter_mem (closedBall_mem_nhds u zero_lt_one) hW, ?_⟩
  intro Z hm hZ hsub
  have hB : Z ⊆ closedBall u 1 := fun v hv => (hsub hv).1
  have ig : IntegrableOn g Z ν :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hB
  have ih : IntegrableOn h Z ν :=
    (hh.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hB
  have hden : 0 < ∫ v in Z, g v ∂ν := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun v => (hp v).le) ig]
    exact (ν.measure_pos_of_mem_nhds hZ).trans_le (measure_mono fun v hv => ⟨(hp v).ne', hv⟩)
  have hosc (v : P) (hv : v ∈ Z) : -(ε / 2) < h v / g v - a ∧ h v / g v - a < ε / 2 := by
    have ht : dist (h v / g v) a < ε / 2 := (hsub hv).2
    rw [Real.dist_eq, abs_lt] at ht
    exact ht
  have hlo : a - ε / 2 ≤ (∫ v in Z, h v ∂ν) / (∫ v in Z, g v ∂ν) := by
    rw [le_div_iff₀ hden, ← integral_const_mul]
    apply setIntegral_mono_on (ig.const_mul _) ih hm
    intro v hv
    exact (le_div_iff₀ (hp v)).mp (by linarith [(hosc v hv).1])
  have hhi : (∫ v in Z, h v ∂ν) / (∫ v in Z, g v ∂ν) ≤ a + ε / 2 := by
    rw [div_le_iff₀ hden, ← integral_const_mul]
    apply setIntegral_mono_on ih (ig.const_mul _) hm
    intro v hv
    exact (div_le_iff₀ (hp v)).mp (by linarith [(hosc v hv).2])
  change |(∫ v in Z, h v ∂ν) / (∫ v in Z, g v ∂ν) - a| < ε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    [IsContinuousRiemannianBundle E(k) R(k,M)] {α : ℝ}

/-- Real-valued version of the area formula for an injective immersion.
The integral and the left-hand side both take value zero at infinite mass. -/
theorem real_hausdorff_image_plaque {d : ℕ} {p : E(d) → M}
    (hc : ContMDiff I(d) I(k) 1 p) (hi : Function.Injective p)
    (hd : ∀ v, Function.Injective (plaqueTangentMap I(k) p v))
    {Z : Set E(d)} (hm : MeasurableSet Z) :
    ((μH[(d : ℝ)] : Measure M) (p '' Z)).toReal =
      ∫ v in Z, plaqueAreaJacobian I(k) p v ∂(μH[(d : ℝ)] : Measure E(d)) := by
  have he := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I(k)
    isOpen_univ hc.contMDiffOn hi.injOn (fun v _ => hd v) Z (subset_univ Z) hm
  rw [finrank_euclideanSpace_fin] at he
  have hJ := continuousOn_univ.mp (continuousOn_plaqueAreaJacobian I(k) isOpen_univ hc.contMDiffOn)
  rw [he]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun v => (plaqueAreaJacobian_pos I(k) (hd v)).le)
    hJ.aestronglyMeasurable).symm

set_option maxHeartbeats 1200000 in
/-- At every plaque point the transport Jacobian is the local area ratio,
uniformly over the shapes of measurable parameter neighborhoods. -/
theorem exists_plaque_ratio (f : C1PlusHolderDiffeo I(k) M α) (L : ImmersedLeaf I(k) M α)
    (u : E(L.dim)) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 u, ∀ Z : Set E(L.dim), MeasurableSet Z → Z ∈ 𝓝 u → Z ⊆ W →
      |((μH[(L.dim : ℝ)] : Measure M) (f '' (L.param '' Z))).toReal /
        ((μH[(L.dim : ℝ)] : Measure M) (L.param '' Z)).toReal -
        plaqueTransportJacobian I(k) I(k) L.param f u| < ε := by
  have hD (v : E(L.dim)) : Function.Injective (plaqueTangentMap I(k) L.param v) :=
    (L.immersion v).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.injective
  have hT (v : E(L.dim)) : Function.Injective (plaqueTangentMap I(k) (f ∘ L.param) v) := by
    rw [plaqueTangentMap_comp I(k) I(k) (L.holder.1.mdifferentiableAt one_ne_zero)
      (f.holder.1.mdifferentiableAt one_ne_zero)]
    exact (f.toDiffeomorph.mfderivToContinuousLinearEquiv one_ne_zero (L.param v)).injective.comp
      (hD v)
  have hsrc := continuousOn_univ.mp
    (continuousOn_plaqueAreaJacobian I(k) isOpen_univ L.holder.1.contMDiffOn)
  have hc := f.holder.1.comp L.holder.1
  have hdst := continuousOn_univ.mp
    (continuousOn_plaqueAreaJacobian I(k) isOpen_univ hc.contMDiffOn)
  obtain ⟨W, hW, hratio⟩ := exists_integral_ratio (μH[(L.dim : ℝ)] : Measure E(L.dim))
    hsrc hdst (fun v => plaqueAreaJacobian_pos I(k) (hD v)) u hε
  refine ⟨W, hW, fun Z hm hZ hsub => ?_⟩
  rw [← image_comp, real_hausdorff_image_plaque hc (f.toHomeomorph.injective.comp L.injective) hT hm,
    real_hausdorff_image_plaque L.holder.1 L.injective hD hm,
    plaqueTransportJacobian_eq_div I(k) I(k) (L.holder.1.mdifferentiableAt one_ne_zero)
      (f.holder.1.mdifferentiableAt one_ne_zero) (hD u)]
  exact hratio Z hm hZ hsub

end InvariantGraphs
