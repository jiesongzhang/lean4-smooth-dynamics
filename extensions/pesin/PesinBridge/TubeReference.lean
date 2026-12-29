import PesinBridge.TubeFinite
import PesinBridge.TubeKernel
import PesinBridge.LeafVolumeSupport
import PesinBridge.FastAtoms

/-!
# The reference kernel on fast atoms

The outer tube bound gives finite Hausdorff volume. The inner tube
bound transfers local support from leaf volume to the restricted
Hausdorff measure, without needing measurable choices of fast disks.
-/

open Filter MeasureTheory ProbabilityTheory Set Bundle Manifold
open scoped ContDiff Manifold MeasureTheory
open SmoothDynamics.Pesin RenormalisationCLT.Pesin

namespace InvariantGraphs

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "R(" d "," M ")" => (fun x : M => TangentSpace I(d) x)

variable {k du : ℕ} {M : Type} [MetricSpace M] [ChartedSpace E(k) M]
    [IsManifold I(k) ∞ M] [RiemannianBundle R(k,M)]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)] [IsRiemannianManifold I(k) M]
    {α t : ℝ}

/-- Almost every atom carries the finite restriction of Hausdorff volume
given by one s-finite kernel on the label space. These measures are
concentrated on the corresponding atoms and have full local tube support. -/
theorem FastAtoms.reference (f : C1PlusHolderDiffeo I(k) M α)
    (μ : Measure M) [IsProbabilityMeasure μ] (he : Ergodic f μ) (ht : 0 < t)
    (hd : 0 < du) (hg : ∀ᵐ x ∂μ, ∃ L : ImmersedLeaf I(k) M α, L.dim = du ∧
      FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    {P : MeasurablePartition M} (p : FastAtoms μ f.toHomeomorph.toEquiv t P) :
    ∃ K : Kernel (ℕ → Bool) M, IsSFiniteKernel K ∧
      (∀ᵐ x ∂μ, K (P.index x) = (μH[(du : ℝ)] : Measure M).restrict (P.atom x)) ∧
      (∀ᵐ x ∂μ, K (P.index x) univ ≠ ⊤) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂K (P.index x), P.index y = P.index x) ∧
      ∀ᵐ x ∂μ, TubeSupport f.toHomeomorph.toEquiv t x (K (P.index x)) := by
  have hf := ae_finite_tube_volume f μ he ht hd hg
  have hi : Continuous f.toHomeomorph.toEquiv.symm := f.toHomeomorph.symm.continuous
  obtain ⟨K, hK, heq⟩ :=
    exists_hausdorff_kernel hi μ P t (Nat.cast_pos.mpr hd) p.outer hf
  refine ⟨K, hK, heq, ?_, ?_, ?_⟩
  · filter_upwards [heq, hf, p.outer] with x hx hfin hout
    obtain ⟨R, hR⟩ := hout
    rw [hx, Measure.restrict_apply_univ]
    exact ne_top_of_le_ne_top (hfin R) (measure_mono hR)
  · filter_upwards [heq] with x hx
    rw [hx]
    have hm : MeasurableSet (P.atom x) := P.measurable_index (measurableSet_singleton _)
    exact ae_restrict_mem hm
  · obtain ⟨g, hg', hmetric⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I(k) ∞ E(k) R(k,M)).exists_contMDiff
    let : IsContinuousRiemannianBundle E(k) R(k,M) := ⟨g, hg'.continuous, hmetric⟩
    filter_upwards [heq, hg, p.inner] with x hx hreg hinner
    obtain ⟨L, hdim, hL⟩ := hreg
    rw [hx, ← hdim]
    exact hL.tubeSupport_of_volume hinner
      (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono_measure Measure.restrict_le_self _))

end InvariantGraphs
