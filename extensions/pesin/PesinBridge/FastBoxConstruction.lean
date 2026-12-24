import PesinBridge.FastBox
import PesinBridge.ChartPatch
import PesinBridge.DiskProjectionPatch
import PesinBridge.ProjectionBlock

/-!
# Constructing a compact box of intermediate fast plaques

Choose a positive chart with bounded distortion and a common projection
to the plaque parameters. The transverse coordinate is supplied by the
kernel of this projection. The selected plaques are continuous in both
the center and the parameter, without a measurable family of immersions.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Module
open scoped ContDiff Manifold NNReal
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
    {α : ℝ}

set_option maxHeartbeats 1300000 in
/-- Almost sure fast disks and the closed-tube criterion suffice to
construct a positive compact plaque box with product coordinates. -/
theorem exists_fast_box (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] {t : ℝ} {du : ℕ}
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    (hcut : ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f.toHomeomorph.toEquiv t R x ⊆
      FastLeaf f.toHomeomorph.toEquiv t x) :
    Nonempty (FastBox μ f.toHomeomorph.toEquiv t k du) := by
  let T := f.toHomeomorph.toEquiv
  have hi : Continuous T.symm := f.toHomeomorph.symm.continuous
  obtain ⟨D, c, K, J, hD, hp, hn, hK, hJ, hc⟩ := exists_controlled_chart k μ
  obtain ⟨P, hP⟩ := exists_dense_projection k du
  let p := fun i : ℕ => P i ∘ c
  have hcont (i : ℕ) : ContinuousOn (p i) D :=
    (P i).continuous.comp_continuousOn hK.continuousOn
  have hgood : ∀ᵐ x ∂μ, x ∈ D → ∃ i : ℕ, ∃ R : ℚ, 0 < (R : ℝ) ∧
      InjOn (p i) (D ∩ Tube T t (4 * R) x) ∧
      p i x ∈ interior (p i '' (D ∩ Tube T t R x)) := by
    filter_upwards [hg, hn] with x hx hnx hxd
    obtain ⟨L, hdim, hL⟩ := hx
    exact hL.exists_projection_patch hdim (hnx hxd) (hc x hxd).1 (hc x hxd).2 hP
  obtain ⟨i, R, S, B, hR, hSD, hS, hpos, hB, hblock⟩ :=
    exists_projection_block hi hD hp hcont hgood
  obtain ⟨N, hN, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hcut)
  obtain ⟨A, hA, hAc, hAp⟩ := (hS.measurableSet.diff hm).exists_lt_isCompact
    (show 0 < μ (S \ N) by rwa [measure_sdiff_null hz])
  have hAS : A ⊆ S := hA.trans sdiff_subset
  have hAD := hAS.trans hSD
  obtain ⟨q, hq, hmaps, hcenter, hcoh⟩ :=
    exists_tube_partner hi hD hAc hAD hB (hcont i) hR
      (fun x hx => hblock x (hAS hx))
  have ho : (interior (range (P i))).Nonempty := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hpos.ne'
    have hsub : B ⊆ range (P i) := (hblock x hx).2.2.trans
      (fun _ ⟨y, _, hy⟩ => ⟨c y, hy⟩)
    exact ⟨p i x, interior_mono hsub (hblock x hx).2.1⟩
  obtain ⟨e, he⟩ := exists_complement_projection (P i) ho
  let r := fun x => (e (c x)).2
  have hcoord (x) : (p i x, r x) = e (c x) := Prod.ext (he _).symm rfl
  refine ⟨⟨D, A, B, p i, r, q, R, ?_, hD, hAc, hB, hAD, hAp, hR, ?_, ?_,
    (fun x hx => (hblock x (hAS hx)).2.1), hq, hmaps, hcenter, hcoh, ?_⟩⟩
  · rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  · simp_rw [hcoord]
    exact ⟨_, e.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith hK⟩
  · refine ⟨J * ‖e.symm.toContinuousLinearMap‖₊, ?_⟩
    intro x hx y hy
    have hl := e.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (e (c x)) (e (c y))
    simp only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at hl
    rw [hcoord, hcoord, NNReal.coe_mul, mul_assoc]
    exact (hJ x hx y hy).trans (mul_le_mul_of_nonneg_left hl J.coe_nonneg)
  · intro x hx u hu
    have hs : ∀ s : ℝ, Tube T t s x ⊆ FastLeaf T t x := by
      by_contra hn'
      exact (hA hx).2 (hN hn')
    exact hs R (hmaps x hx u hu).1.2

end InvariantGraphs
