import PesinBridge.CGaps
import PesinBridge.CGapsReturn
import PesinBridge.CLengthLocal

/-!
# Failure of a section bound produces intrinsic path witnesses

A local connected disk inside a uniform base tube maps to a connected
subset of the total space. If it fails all tube tests at rate s, the
ambient separation theorem applies at every requested rate above s.
-/

open Filter Topology MeasureTheory Set Bundle Manifold Metric
open scoped ContDiff Manifold
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {P : Type*} [TopologicalSpace P] {J : ModelWithCorners ℝ D P} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace P N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ D (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]
  {α β s c t a σ u : ℝ} {φ : M → N}

set_option maxHeartbeats 1800000 in
/-- The graph measure need not have a density. Only its exponent a
and the rate gap of the base are used. -/
theorem backward_paths_of_no_tube (f : C1PlusHolderDiffeo I M α)
    (F : C1PlusHolderDiffeo J N β) (μ : Measure M) [IsProbabilityMeasure μ]
    (he : Ergodic f μ) (hm : Continuous φ) (hφ : Function.Semiconj φ f F)
    (ht : 0 < t) (hs : σ < t) (ha : t < a)
    (hgap : ∀ᵐ x ∂μ, IsLeast (exponentsAt I f x ∩ Ioi σ) a)
    (htop : ∀ᵐ x ∂μ, a ∈ exponentsAt J F (φ x))
    (hpos : 0 < s) (hsa : s < a) (hsc : s < c)
    (hfail : ¬ ∀ᵐ x ∂μ, ∃ r > (0 : ℝ), ∃ R > (0 : ℝ),
      MapsTo φ (Tube f.toHomeomorph.toEquiv t r x) (Tube F.toHomeomorph.toEquiv s R (φ x)))
    (hpath : ∀ᵐ x ∂μ, ∃ R > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ y ∈ Tube f.toHomeomorph.toEquiv t R x,
       TubePath f.toHomeomorph.toEquiv t (Real.exp (-u * n))
         (f.toHomeomorph.toEquiv.symm^[n] x) (f.toHomeomorph.toEquiv.symm^[n] y)) :
    ∃ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∃ y,
      Real.exp (-c * n) ≤ dist (φ (f.toHomeomorph.toEquiv.symm^[n] x)) (φ y) ∧
        TubePath f.toHomeomorph.toEquiv t (Real.exp (-u * n)) (f.toHomeomorph.toEquiv.symm^[n] x) y := by
  let : IsProbabilityMeasure (μ.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  have hmp : MeasurePreserving φ μ (μ.map φ) := ⟨hm.measurable, rfl⟩
  have he' : Ergodic F (μ.map φ) :=
    hmp.ergodic_of_ergodic_semiconj he F.toHomeomorph.continuous.measurable hφ
  obtain ⟨g, hg, hmetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle J ∞ D (fun y : N ↦ TangentSpace J y)).exists_contMDiff
  let : IsContinuousRiemannianBundle D (fun y : N ↦ TangentSpace J y) :=
    ⟨g, hg.continuous, hmetric⟩
  obtain ⟨k, rates, _, hr⟩ := exists_ae_lyapunov_spectrum F.toDiffeomorph (μ.map φ) he'
  change ∀ᵐ z ∂μ.map φ, exponentsAt J F z = range rates at hr
  obtain ⟨x₀, h₀, h₁⟩ := (htop.and (ae_of_ae_map hm.measurable.aemeasurable hr)).exists
  rw [h₁] at h₀
  have hcut : ∀ᵐ z ∂μ.map φ, (exponentsAt J F z ∩ Ioi s).Nonempty := by
    filter_upwards [hr] with z hz
    rw [hz]
    exact ⟨a, h₀, hsa⟩
  have hsep := ae_of_ae_map hm.measurable.aemeasurable
    (ae_separation_above_rate F (μ.map φ) he' hpos hsc hcut)
  have hi : Function.Semiconj φ f.toHomeomorph.toEquiv.symm F.toHomeomorph.toEquiv.symm :=
    hφ.inverses_right f.toHomeomorph.toEquiv.apply_symm_apply F.toHomeomorph.toEquiv.left_inv
  intro hno
  apply hfail
  filter_upwards [ae_preconnected_tube f μ he ht hs ha hgap, hsep, hpath, hno]
    with x hx hx' hpaths hbad
  obtain ⟨R, hR, hpaths⟩ := hpaths
  obtain ⟨r, hr, hsep⟩ := hx'
  obtain ⟨δ, hδ, hmap⟩ :=
    Metric.mem_nhds_iff.mp (hm.continuousAt.preimage_mem_nhds (ball_mem_nhds (φ x) hr))
  obtain ⟨d, hd, V, hc, hin, hout⟩ := hx (min R (δ/2)) (lt_min hR (half_pos hδ))
  have hcenter : φ x ∈ φ '' V := mem_image_of_mem _ (hin (by
    intro i
    rw [dist_self]
    positivity))
  have hsub : φ '' V ⊆ ball (φ x) r := by
    rintro _ ⟨y, hy, rfl⟩
    apply hmap
    rw [mem_ball, dist_comm]
    have hle : dist x y ≤ min R (δ/2) := by simpa using hout hy 0
    exact hle.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  refine ⟨d, hd, ?_⟩
  by_contra h
  have hnone : ¬ ∃ L > (0 : ℝ), φ '' V ⊆ Tube F.toHomeomorph.toEquiv s L (φ x) := by
    rintro ⟨L, hL, hinc⟩
    exact h ⟨L, hL, fun _ hy => hinc (mem_image_of_mem _ (hin hy))⟩
  apply hbad
  filter_upwards [hpaths, hsep _ (hc.image _ hm.continuousOn) hcenter hsub hnone] with n hn hfar
  obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hfar
  refine ⟨f.toHomeomorph.toEquiv.symm^[n] y, ?_, hn y ?_⟩
  · rw [hi.iterate_right n x, hi.iterate_right n y]
    exact hy'
  · exact fun i => (hout hy i).trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (Real.exp_pos _).le)

end InvariantGraphs
