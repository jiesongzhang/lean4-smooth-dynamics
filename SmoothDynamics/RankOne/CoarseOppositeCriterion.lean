/-
Copyright (c) 2027 Smooth Dynamics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smooth Dynamics contributors
-/
module


public import SmoothDynamics.RankOne.CoarseLocalCriterion
public import SmoothDynamics.RankOne.CoarseOpposite
public import SmoothDynamics.RankOne.CoarseOpenProduct
public import SmoothDynamics.RankOne.CoarseDiskPair
import SmoothDynamics.RankOne.DensePlaques
import Mathlib.Tactic.Choose

/-!
# The two signs of one Anosov element

The two parameter dimensions are determined by the local product.
Only the stable and unstable disks of one starting element are needed.
-/

@[expose] public section

open Bundle Manifold Function Multiplicative Set Metric
open scoped Bundle ContDiff Manifold

namespace SmoothDynamics.RankOne.Coarse.Realization

open HomogeneousSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

universe u

variable {k : ℕ} {M E H : Type*} {W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [IsManifold I ∞ M] {e : M → W} [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [AddAction (Fin k → ℤ) M] {J : Bool → Type u}
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, FiniteDimensional ℝ (J i)] {p : ∀ i, M → J i → M}
    [PreconnectedSpace M] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Λ : Subgroup G} [DiscreteTopology Λ]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [T2Space L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [FiniteDimensional ℝ L]
    [LieModule.IsNilpotent L L]

/-- The spectral test on the entire original lattice, given two local
families of smoothly parametrized stable plaques for opposite signs. -/
theorem anosov_iff_of_opposite_disks (R : Realization I M k Λ U) (l : L ≃ₜ G)
    (D : RightTranslations.ExponentialLaws l) (P : RightTranslations.ProductCongruence l)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hj : Injective e)
    (hi : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) e x)) (a : Fin k → ℤ)
    (ha : IsAnosov I (R.α a)) {c : ∀ i, M → J i → J i} {r : Bool → ℝ}
    (S : ∀ i : Bool, SmoothLocalStable I e (R.α (if i then a else -a)).toHomeomorph
      (p i) (c i) (r i))
    (b : Fin k → ℤ) :
    IsAnosov I (R.α b) ↔ ModelHyperbolic (realAction R.A (ofAdd b)) := by
  let := ha.1
  let : ∀ i, ProperSpace (J i) := fun i ↦ FiniteDimensional.proper ℝ (J i)
  have hneg : R.α (-a) = (R.α a).symm := by
    apply Diffeomorph.ext
    intro x
    apply (R.α a).toEquiv.injective
    change (R.α a).toEquiv (R.α (-a) x) = (R.α a).toEquiv ((R.α a).toEquiv.symm x)
    rw [(R.α a).toEquiv.apply_symm_apply]
    change R.α a (R.α (-a) x) = x
    rw [R.act, R.act, ← add_vadd, add_neg_cancel, zero_vadd]
  let f : Bool → Fin k → ℤ := fun i ↦ if i then a else -a
  have hf (i) : IsAnosov I (R.α (f i)) := by
    cases i with
    | true => exact ha
    | false => change IsAnosov I (R.α (-a)); rw [hneg]; exact ha.inverse
  refine R.anosov_iff_of_local_disks l D P he hj hi f hf S ?_ b
  choose q hq using fun i ↦ (S i).toLocalStable.exists_extension
  have T (i) : StableAtlas (R.α (f i)).toEquiv (q i) :=
    (S i).toLocalStable.global_atlas (hq i)
  have hQ : StableAtlas (R.α a).toEquiv.symm (q false) := by
    have hh : StableAtlas (R.α (-a)).toEquiv (q false) := T false
    rw [hneg] at hh
    exact hh
  have hd : Module.finrank ℝ (∀ i, J i) = Module.finrank ℝ E := by
    let y := R.m (QuotientGroup.mk (1 : G))
    refine opposite_dimension (J := J) (p := q) ha he hi (T true) hQ
      (fun i ↦ (S i).smooth_extension (hq i))
      (fun i z ↦ (S i).immersion_extension (hq i) he hi z 0)
      (fun i ↦ (T i).zero) ?_ y (R.open_product ha (hf false) (T true) (T false) y)
    let := FiniteDimensional.completeSpace ℝ W
    have hs (x) : ContDiff ℝ ∞ (e ∘ q false x) :=
      contMDiff_iff_contDiff.mp (he.comp ((S false).smooth_extension (hq false) x))
    have hc := he.continuous.comp (T false).joint
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, z⟩
    let R' := ‖z‖ + 1
    choose C hC using fun k ↦ (isCompact_univ.prod (isCompact_closedBall (0 : J false) R'))
      |>.exists_bound_of_continuousOn
        ((S false).derivatives (hq false) he k).continuousOn
    have hD : DensePlaques (fun x ↦ e ∘ q false x) univ (ball 0 R') C :=
      DensePlaques.of_continuousAt dense_univ isOpen_ball (fun _ _ _ ↦ hc.continuousAt)
        (fun z _ _ _ ↦ (hs z).contDiffAt)
        (fun k _ z _ v hv ↦ hC k (z, v) ⟨mem_univ _, ball_subset_closedBall hv⟩)
    exact hD.continuousAt_fderiv x (by rw [mem_ball, dist_zero_right]; exact lt_add_one _)
  intro x
  have ht : (fun i ↦ centerTangent I (q i x) ((T i).zero x)) =
      (fun i ↦ centerTangent I (p i x) ((S i).zero x)) :=
    funext fun i ↦ (S i).tangent (hq i) he hi x ((T i).zero x)
  rw [← ht]
  exact opposite_frame (J := J) (p := q) ha he hi (T true) hQ
    (fun i ↦ (S i).smooth_extension (hq i))
    (fun i y ↦ (S i).immersion_extension (hq i) he hi y 0) (fun i ↦ (T i).zero) hd x

end SmoothDynamics.RankOne.Coarse.Realization
