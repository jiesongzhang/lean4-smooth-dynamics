import PesinBridge.PlaqueRatio
import PesinBridge.TubeTopology
import PesinBridge.TubeRatio

/-!
# Shrinking tube tests for a tangential Jacobian

Any neighborhood of the parameter contains all sufficiently small
tube preimages. The test uses the same sets for the source and
transported plaque volumes. Their shape need not be round.
-/

open Filter MeasureTheory Set Bundle Manifold Topology
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin
open RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    {α t : ℝ}

omit [IsManifold I(k) ∞ M] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M] in
theorem transportJacobian_pos (f : C1PlusHolderDiffeo I(k) M α)
    (L : ImmersedLeaf I(k) M α) (u : E(L.dim)) :
    0 < plaqueTransportJacobian I(k) I(k) L.param f u := by
  have hD : Function.Injective (plaqueTangentMap I(k) L.param u) :=
    (L.immersion u).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.injective
  have hp := (L.holder.1 u).mdifferentiableAt one_ne_zero
  have hf := (f.holder.1 (L.param u)).mdifferentiableAt one_ne_zero
  rw [plaqueTransportJacobian_eq_div I(k) I(k) hp hf hD]
  refine div_pos (plaqueAreaJacobian_pos _ ?_) (plaqueAreaJacobian_pos _ hD)
  rw [plaqueTangentMap_comp I(k) I(k) hp hf]
  exact (f.toDiffeomorph.mfderivToContinuousLinearEquiv one_ne_zero (L.param u)).injective.comp hD

omit [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)] [IsRiemannianManifold I(k) M] in
theorem TubeTopology.ratio_limit {F : M ≃ M} {P : E(du) → M} {u : E(du)} {J : ℝ}
    (h : TubeTopology F t P) (hi : Continuous F.symm) (hp : Continuous P)
    (hinj : Function.Injective P)
    (hr : ∀ ε > (0 : ℝ), ∃ W ∈ 𝓝 u, ∀ Z : Set E(du), MeasurableSet Z → Z ∈ 𝓝 u →
      Z ⊆ W → |((μH[(du : ℝ)] : Measure M) (F '' (P '' Z))).toReal /
        ((μH[(du : ℝ)] : Measure M) (P '' Z)).toReal - J| < ε) :
    Tendsto (fun n => tubeRatio F t du n (P u)) atTop (𝓝 J) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨W, hw, ht⟩ := hr ε hε
  obtain ⟨R, hR, hsub⟩ := (h u).1 W hw
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hR] with n hn
  let r := 1 / ((n : ℝ) + 1)
  let Y := Tube F t r (P u)
  have hY : Y ⊆ P '' W := fun _ hy => hsub fun i =>
    (hy i).trans (mul_le_mul_of_nonneg_right hn.le (Real.exp_pos _).le)
  have hc : IsClosed Y := (isClosed_tube hi t r).preimage
    (show Continuous (fun y : M => (P u, y)) from continuous_const.prodMk continuous_id)
  have hm := (hc.preimage hp).measurableSet
  have hlim := ht _ hm ((h u).2 r (by dsimp [r]; positivity))
    ((preimage_mono hY).trans_eq (preimage_image_eq _ hinj))
  rw [image_preimage_eq_of_subset (hY.trans (image_subset_range _ _))] at hlim
  rw [Real.dist_eq]
  exact hlim

theorem TubeTopology.transportJacobian [IsContinuousRiemannianBundle E(k) R(k,M)]
    (f : C1PlusHolderDiffeo I(k) M α) (L : ImmersedLeaf I(k) M α)
    (h : TubeTopology f.toHomeomorph.toEquiv t L.param) (u : E(L.dim)) :
    Real.exp (tubeLogJacobian f.toHomeomorph.toEquiv t L.dim (L.param u)) =
      plaqueTransportJacobian I(k) I(k) L.param f u := by
  refine exp_tubeLogJacobian_of_tendsto ?_ (transportJacobian_pos f L u)
  exact h.ratio_limit f.toHomeomorph.symm.continuous L.holder.1.continuous L.injective
    (fun _ hε => exists_plaque_ratio f L u hε)

end InvariantGraphs
