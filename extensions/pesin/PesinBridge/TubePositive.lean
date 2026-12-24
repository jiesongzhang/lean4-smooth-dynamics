import PesinBridge.TubeRatioLimit
import PesinBridge.TubeIterate

/-!
# Positive tube measure near the logarithmic Jacobian graph

A forward iterate is continuous between the intrinsic leaf topologies.
The transported Jacobian is continuous there as a quotient of positive
area factors. Every neighborhood of the graph therefore contains the
image of an open parameter patch with positive Hausdorff measure.
-/

open Filter Topology MeasureTheory Set Bundle Manifold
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
    [IsContinuousRiemannianBundle E(k) R(k,M)] {α t : ℝ}

omit [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I(k) M] in
/-- An immersed plaque has a continuous transport Jacobian. -/
theorem continuous_transportJacobian (f : C1PlusHolderDiffeo I(k) M α)
    (L : ImmersedLeaf I(k) M α) :
    Continuous (plaqueTransportJacobian I(k) I(k) L.param f) := by
  have hD (v : E(L.dim)) : Function.Injective (plaqueTangentMap I(k) L.param v) :=
    (L.immersion v).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.injective
  have hsrc := continuousOn_univ.mp
    (continuousOn_plaqueAreaJacobian I(k) isOpen_univ L.holder.1.contMDiffOn)
  have hdst := continuousOn_univ.mp
    (continuousOn_plaqueAreaJacobian I(k) isOpen_univ (f.holder.1.comp L.holder.1).contMDiffOn)
  refine (hdst.div hsrc (fun v => (plaqueAreaJacobian_pos I(k) (hD v)).ne')).congr ?_
  intro v
  exact (plaqueTransportJacobian_eq_div I(k) I(k) (L.holder.1.mdifferentiableAt one_ne_zero)
    (f.holder.1.mdifferentiableAt one_ne_zero) (hD v)).symm

theorem TubeTopology.continuous_tubeLogJacobian (f : C1PlusHolderDiffeo I(k) M α)
    (L : ImmersedLeaf I(k) M α) (h : TubeTopology f.toHomeomorph.toEquiv t L.param) :
    Continuous (tubeLogJacobian f.toHomeomorph.toEquiv t L.dim ∘ L.param) := by
  refine ((continuous_transportJacobian f L).log (fun v => (transportJacobian_pos f L v).ne')).congr ?_
  intro v
  rw [← h.transportJacobian f L v, Real.log_exp]
  rfl

/-- Any set whose preimage contains a parameter neighborhood has positive
Hausdorff measure in the dimension of the immersion. -/
theorem positive_of_plaque_nhds (L : ImmersedLeaf I(k) M α)
    {u : E(L.dim)} {A : Set M} (hA : L.param ⁻¹' A ∈ 𝓝 u) :
    0 < (μH[(L.dim : ℝ)] : Measure M) A := by
  obtain ⟨V, hsub, hV, hu⟩ := _root_.mem_nhds_iff.mp hA
  refine lt_of_lt_of_le ?_ (measure_mono (image_subset_iff.mpr hsub))
  have hD (v : E(L.dim)) : Function.Injective (plaqueTangentMap I(k) L.param v) :=
    (L.immersion v).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) v).symm.injective
  have he := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I(k) isOpen_univ
    L.holder.1.contMDiffOn L.injective.injOn (fun v _ => hD v) V (subset_univ V) hV.measurableSet
  have hJ := continuousOn_univ.mp
    (continuousOn_plaqueAreaJacobian I(k) isOpen_univ L.holder.1.contMDiffOn)
  rw [finrank_euclideanSpace_fin] at he
  rw [he, lintegral_pos_iff_support hJ.measurable.ennreal_ofReal]
  refine lt_of_lt_of_le ?_ (measure_mono (s := univ) fun v _ =>
    (ENNReal.ofReal_pos.mpr (plaqueAreaJacobian_pos I(k) (hD v))).ne')
  rw [Measure.restrict_apply_univ]
  simpa only [finrank_euclideanSpace_fin] using
    hV.measure_pos (μH[Module.finrank ℝ E(L.dim)]) ⟨u, hu⟩

theorem iterate_mem_fastLeaf {X : Type*} [MetricSpace X] {T : X ≃ X} {x w : X}
    (hw : w ∈ FastLeaf T t x) (j : ℕ) : T^[j] w ∈ FastLeaf T t (T^[j] x) := by
  rw [fastLeaf_eq] at hw ⊢
  induction j with
  | zero => exact hw
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← SmoothDynamics.FastLeaves.image_leaf]
    exact mem_image_of_mem T ih

set_option maxHeartbeats 1600000 in
/-- The graph of the logarithmic Jacobian at any fixed forward time has
positive leaf volume near each of its points, even inside any prescribed
tube about that point. -/
theorem positive_tube_graph (f : C1PlusHolderDiffeo I(k) M α) {x : M} (j : ℕ)
    (L P : ImmersedLeaf I(k) M α) (hdL : L.dim = du) (hdP : P.dim = du)
    (hL : FastDisk I(k) f.toHomeomorph.toEquiv t x L)
    (hP : FastDisk I(k) f.toHomeomorph.toEquiv t (f^[j] x) P)
    (hTL : TubeTopology f.toHomeomorph.toEquiv t L.param)
    (hTP : TubeTopology f.toHomeomorph.toEquiv t P.param)
    {w : M} (hw : w ∈ FastLeaf f.toHomeomorph.toEquiv t x)
    (U : Set (M × ℝ))
    (hU : U ∈ 𝓝 (w, tubeLogJacobian f.toHomeomorph.toEquiv t du (f^[j] w)))
    {R : ℝ} (hR : 0 < R) :
    0 < (μH[(du : ℝ)] : Measure M)
      (Tube f.toHomeomorph.toEquiv t R w ∩
        {y | (y, tubeLogJacobian f.toHomeomorph.toEquiv t du (f^[j] y)) ∈ U}) := by
  have hw' := iterate_mem_fastLeaf hw j
  rw [hL.leaf] at hw
  obtain ⟨u, rfl⟩ := hw
  have hv : f.toHomeomorph.toEquiv^[j] (L.param u) ∈ range P.param := by
    rw [← hP.leaf]
    exact hw'
  obtain ⟨v, hv⟩ := hv
  have hc : Continuous (tubeLogJacobian f.toHomeomorph.toEquiv t du ∘ P.param) := by
    rw [← hdP]
    exact hTP.continuous_tubeLogJacobian f P
  have hj := hTL.continuousAt_comp_iterate hTP f.toHomeomorph.continuous hv hc.continuousAt
  have hpair := L.holder.1.continuous.continuousAt.prodMk hj
  have hset := inter_mem ((hTL u).2 R hR) (hpair hU)
  have hpos := positive_of_plaque_nhds L (A :=
    Tube f.toHomeomorph.toEquiv t R (L.param u) ∩
      {y | (y, tubeLogJacobian f.toHomeomorph.toEquiv t du (f^[j] y)) ∈ U}) (u := u) hset
  rw [hdL] at hpos
  exact hpos

end InvariantGraphs
