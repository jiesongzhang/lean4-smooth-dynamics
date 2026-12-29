import PesinBridge.TubeLocal
import PesinBridge.CLengthMeas

/-!
# Connected disks inside an arbitrary small tube
-/

open Set Metric Bundle MeasureTheory Filter Topology
open scoped ContDiff Manifold
open RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : M ≃ M} {x : M} {β t R : ℝ} {L : ImmersedLeaf I M β}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem FastDisk.preconnected_tube (h : FastDisk I F t x L) (hR : 0 < R) :
    ∃ r > (0 : ℝ), ∃ D : Set M, IsPreconnected D ∧ Tube F t r x ⊆ D ∧ D ⊆ Tube F t R x := by
  obtain ⟨e,he,_⟩ := h.control
  have hx : L.param 0 = x := h.center
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (tube_preimage_mem_of_leafControl he hR)
  obtain ⟨r₀,h₀,hr⟩ := tube_subset_image_of_leafControl he (ball_mem_nhds _ hδ)
  rw [← hx]
  refine ⟨r₀/2, half_pos h₀, L.param '' ball 0 δ, ?_, hr _ (half_pos h₀) (half_lt_self h₀),
    image_subset_iff.mpr hsub⟩
  exact (convex_ball _ _).isPreconnected.image _ L.holder.1.continuous.continuousOn

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

theorem ae_preconnected_tube {σ a : ℝ} (f : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (he : Ergodic f μ)
    (ht : 0 < t) (hs : σ < t) (ha : t < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ioi σ) a) :
    ∀ᵐ x ∂μ, ∀ R > (0 : ℝ), ∃ r > (0 : ℝ), ∃ D : Set M, IsPreconnected D ∧
      Tube f.toHomeomorph.toEquiv t r x ⊆ D ∧ D ⊆ Tube f.toHomeomorph.toEquiv t R x := by
  obtain ⟨d,_,hd⟩ := fastLeaf_gap_control f μ he ht hs ha hgap
  filter_upwards [hd] with x hx
  obtain ⟨L,_,hL⟩ := hx
  exact fun _ hR => hL.preconnected_tube hR

end InvariantGraphs
