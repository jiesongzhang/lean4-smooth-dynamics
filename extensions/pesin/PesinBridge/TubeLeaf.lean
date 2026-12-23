import PesinBridge.Uniform
import PesinBridge.Tube

/-!
# Closed tubes at a regular spectral cut

A tube of rate t immediately gives strict contraction at every smaller
cut. Finiteness of the almost sure spectrum provides a smaller positive
cut with the same fast leaves. Thus even a non-strict bound at t is
enough for membership in the fast leaf at t.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] {α t a : ℝ}

omit [I.Boundaryless] [ConnectedSpace M] [IsRiemannianManifold I M] in
/-- The least exponent in the closed upper interval still gives the
least exponent above a slightly lower common cut. -/
theorem exists_gap_below_cut (f : C1PlusHolderDiffeo I M α) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic f μ) (ht : 0 < t) (hta : t < a)
    (ha : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ici t) a) :
    ∃ σ : ℝ, σ < t ∧ ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ioi σ) a := by
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨k, rates, _, hr⟩ := exists_ae_lyapunov_spectrum f.toDiffeomorph μ he
  change ∀ᵐ x ∂μ, exponentsAt I f x = range rates at hr
  obtain ⟨σ, hσ, hmax⟩ := (((finite_range rates).inter_of_left (Iio t)).insert 0).exists_maximal
    ⟨0, mem_insert _ _⟩
  have hs : σ < t := by
    rcases mem_insert_iff.mp hσ with rfl | h
    · exact ht
    · exact h.2
  refine ⟨σ, hs, ?_⟩
  filter_upwards [hr, ha] with x hx hleast
  refine ⟨⟨hleast.1.1, hs.trans hta⟩, ?_⟩
  rintro b ⟨hb, hsb⟩
  refine hleast.2 ⟨hb, mem_Ici.mpr (le_of_not_gt fun hbt => ?_)⟩
  rw [hx] at hb
  exact (not_le_of_gt hsb) (hmax (mem_insert_of_mem _ ⟨hb, hbt⟩) (le_of_lt hsb))

/-- The non-strict backward contraction bound on a closed tube gives
strict fast-leaf membership at the same cut, simultaneously for every
radius and every point of the tube. -/
theorem ae_tube_subset_fastLeaf (f : C1PlusHolderDiffeo I M α) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic f μ) (ht : 0 < t) (hta : t < a)
    (ha : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ici t) a) :
    ∀ᵐ x ∂μ, ∀ R : ℝ, Tube f.toHomeomorph.toEquiv t R x ⊆
      FastLeaf f.toHomeomorph.toEquiv t x := by
  obtain ⟨σ, hσ, hgap⟩ := exists_gap_below_cut f μ he ht hta ha
  obtain ⟨u, hu, hut⟩ := exists_between (max_lt ht hσ)
  filter_upwards [ae_fastLeaf_gap_constant f μ he hgap] with x hx R y hy
  rw [hx t ⟨max_lt ht hσ, hta⟩ u ⟨hu, hut.trans hta⟩]
  have hd : dist x y ≤ R := by simpa using hy 0
  exact ⟨t, hut, R, dist_nonneg.trans hd, .of_forall hy⟩

end InvariantGraphs
