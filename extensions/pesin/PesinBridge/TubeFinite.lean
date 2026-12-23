import PesinBridge.CompactHausdorff
import PesinBridge.TubeClearance
import PesinBridge.TubeLocal
import RenormalisationCLT.Pesin.Unstable.LeafMetricBlocks
import RenormalisationCLT.Manifold.RiemannianDistance
import PesinBridge.TubeMeasurable

/-!
# Finite Hausdorff volume of bounded backward tubes

A small tube at a regular point lies in the Lipschitz image of a bounded
parameter disk. Apply recurrence simultaneously to the sets of centers
with finite volume at each rational radius. At a sufficiently late visit,
the tail of any prescribed tube fits inside the returning tube. A finite
forward iterate preserves finiteness of Hausdorff volume.
-/

open Filter Topology MeasureTheory Metric Set Bundle Manifold
open scoped ContDiff Manifold NNReal ENNReal MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

section Recurrence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X ≃ X} {K : ℝ≥0} {t d : ℝ}

/-- The radius where finiteness is known may vary with the center.
Returning to a rational radius of finite volume suffices for all larger
radii, without ergodicity. -/
theorem ae_finite_tube_volume_of_local (hi : MeasurePreserving f.symm μ μ)
    (hK : LipschitzWith K f) (ht : 0 < t) (hd : 0 ≤ d)
    (hm : ∀ r : ℝ, MeasurableSet {x | (μH[d] : Measure X) (Tube f t r x) ≠ ⊤})
    (hloc : ∀ᵐ x ∂μ, ∃ r : ℝ, 0 < r ∧ (μH[d] : Measure X) (Tube f t r x) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, (μH[d] : Measure X) (Tube f t R x) ≠ ⊤ := by
  let D (q : ℚ) := {x | (μH[d] : Measure X) (Tube f t q x) ≠ ⊤}
  have hret : ∀ᵐ x ∂μ, ∀ q : ℚ, x ∈ D q → ∃ᶠ n : ℕ in atTop, f.symm^[n] x ∈ D q :=
    ae_all_iff.mpr fun q =>
      hi.conservative.ae_mem_imp_frequently_image_mem (hm q).nullMeasurableSet
  have hw : Tendsto (fun n : ℕ => Real.exp (-t * n)) atTop (𝓝 0) :=
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ht) (fun _ => le_rfl)).tendsto_atTop_zero
  filter_upwards [hloc, hret] with x hx hrec R
  obtain ⟨r, hr, hfin⟩ := hx
  obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hr
  have hmem : x ∈ D q := ne_top_of_le_ne_top hfin (measure_mono (tube_mono hqr.le))
  have hsmall : ∀ᶠ n : ℕ in atTop, R * Real.exp (-t * n) < q :=
    (hw.const_mul R).eventually_lt_const (by simpa using hq)
  obtain ⟨n, hn, hs⟩ := ((hrec q hmem).and_eventually hsmall).exists
  have hsub : Tube f t R x ⊆ f^[n] '' Tube f t q (f.symm^[n] x) := by
    have hleft : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
    exact fun y hy => ⟨f.symm^[n] y, tube_mono hs.le (tube_tail hy n), hleft.iterate n y⟩
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top).ne hn)
    ((measure_mono hsub).trans ((hK.iterate n).hausdorffMeasure_image_le hd _))

end Recurrence

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M]
    {α t : ℝ} {x : M} {T : M ≃ M} {L : ImmersedLeaf I(k) M α}

/-- A bounded parameter disk has finite Hausdorff volume in the ambient
space. This estimate uses the intrinsic path bound along a segment. -/
theorem finite_param_ball_volume [IsContinuousRiemannianBundle E(k) R(k,M)]
    (L : ImmersedLeaf I(k) M α) (R : ℝ) :
    (μH[(L.dim : ℝ)] : Measure M) (L.param '' closedBall 0 R) ≠ ⊤ := by
  obtain ⟨J, hJ⟩ := L.exists_norm_mfderiv_bound_on_closedBall R
  have hLip : LipschitzOnWith J.toNNReal L.param (closedBall 0 R) := by
    intro u hu v hv
    have h := (L.edist_param_le u v).trans
      (L.edist_le_of_convex (convex_closedBall _ _) hJ hu hv)
    rw [edist_dist u v, dist_comm u v, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul' (norm_nonneg _)]
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.le_coe_toNNReal _) (norm_nonneg _)))
  have hb : (μH[(L.dim : ℝ)] : Measure E(L.dim)) (closedBall 0 R) ≠ ⊤ := by
    simpa only [finrank_euclideanSpace_fin] using
      ((isCompact_closedBall (0 : E(L.dim)) R).measure_lt_top
        (μ := μH[Module.finrank ℝ E(L.dim)])).ne
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg L.dim) ENNReal.coe_ne_top).ne hb)
    (hLip.hausdorffMeasure_image_le (Nat.cast_nonneg L.dim))

/-- The distinguished inverse coordinate covers a small tube by a
bounded parameter disk, so the tube has finite Hausdorff volume. -/
theorem FastDisk.exists_finite_tube_volume [IsContinuousRiemannianBundle E(k) R(k,M)]
    (hL : FastDisk I(k) T t x L) :
    ∃ r : ℝ, 0 < r ∧ (μH[(L.dim : ℝ)] : Measure M) (Tube T t r x) ≠ ⊤ := by
  obtain ⟨_, hctrl, _⟩ := hL.control
  obtain ⟨D, hD, hcover⟩ :=
    tube_subset_image_of_leafControl hctrl (closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨r, hr, hrD⟩ := exists_between hD
  have he : L.param 0 = x := hL.center
  rw [← he]
  exact ⟨r, hr, ne_top_of_le_ne_top (finite_param_ball_volume L 1)
    (measure_mono (hcover r hr hrD))⟩

variable [CompactSpace M] [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)]

theorem ae_finite_tube_volume_of_measurable (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ) (ht : 0 < t)
    (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    (hm : ∀ r : ℝ, MeasurableSet {x | (μH[(du : ℝ)] : Measure M)
      (Tube f.toHomeomorph.toEquiv t r x) ≠ ⊤}) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, (μH[(du : ℝ)] : Measure M)
      (Tube f.toHomeomorph.toEquiv t R x) ≠ ⊤ := by
  obtain ⟨g, hg', hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
  let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg'.continuous, hmetric⟩
  have hi : MeasurePreserving f.toHomeomorph.toEquiv.symm μ μ :=
    MeasurePreserving.symm f.toHomeomorph.toMeasurableEquiv he.toMeasurePreserving
  obtain ⟨K, hK⟩ := RenormalisationCLT.Manifold.exists_lipschitzWith_of_contMDiff
    f.toHomeomorph.toEquiv f.holder.1
  apply ae_finite_tube_volume_of_local hi hK ht (Nat.cast_nonneg du) hm
  filter_upwards [hg] with x hx
  obtain ⟨L, hdim, hL⟩ := hx
  rw [← hdim]
  exact hL.exists_finite_tube_volume

/-- For almost every regular center, every backward tube has finite
Hausdorff volume in the dimension of the fast disk. -/
theorem ae_finite_tube_volume (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ) (ht : 0 < t)
    (hd : 0 < du) (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, (μH[(du : ℝ)] : Measure M)
      (Tube f.toHomeomorph.toEquiv t R x) ≠ ⊤ := by
  refine ae_finite_tube_volume_of_measurable f μ he ht hg fun r => ?_
  have hi : Continuous f.toHomeomorph.toEquiv.symm := f.toHomeomorph.symm.continuous
  have hm := measurable_hausdorff_fiber (isClosed_tube hi t r) (Nat.cast_pos.mpr hd)
  exact (hm (measurableSet_singleton ⊤)).compl

end InvariantGraphs
