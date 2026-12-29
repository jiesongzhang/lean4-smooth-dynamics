import TheoremBBridge.ExampleHaarEntropy

/-!
# Full local conditional support on expanding segments

The length formula gives positive conditional mass to each relative
neighborhood in a sufficiently small tube. This supplies all base
partition hypotheses for the entropy comparison with a graph.
-/

open Filter Set MeasureTheory Real Metric
open scoped ENNReal Topology
open SmoothDynamics.ConditionalPlaques RenormalisationCLT.Pesin

namespace InvariantGraphs.ExampleCat
noncomputable section

open LeafLength
variable {t : ℝ} {P : MeasurablePartition X}

theorem atom_support (ht : 0 < t) (hl : t < log lam) (p : FastAtoms haar T t P) :
    ∀ᵐ x ∂haar, TubeSupport T t x (law haar P.index x) := by
  filter_upwards [p.inner,atom_law ht hl p,atom_length ht hl p] with x hx he hz
  obtain ⟨r,hr,hin⟩ := hx
  intro R hR
  let d := min (1/10 : ℝ) (min (R/4) (r/4))
  have hd : 0 < d := by unfold d; positivity
  have hd₀ : d ≤ 1/10 := min_le_left _ _
  have hd₁ : d ≤ R/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ r/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,hd,fun y hy ε hε => ?_⟩
  obtain ⟨u,hu,hu'⟩ := segment_of_tube ht hd₀ hy
  have hxy : dist x y ≤ d := by simpa using hy 0
  have hm : MeasurableSet (Tube T t R x) :=
    ((isClosed_tube continuous_T_symm t R).preimage
      (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)).measurableSet
  rw [he,normalized_apply,slice_apply x (measurableSet_ball.inter hm)]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hz.2) ?_
  refine ((volume : Measure ℝ).measure_pos_of_mem_nhds (x := u) ?_).ne'
  have hu₁ : ∀ᶠ v : ℝ in 𝓝 u, |v| < min 1 (min R r) :=
    (continuous_abs.tendsto u).eventually (gt_mem_nhds (by
      change |u| < _
      rw [lt_min_iff,lt_min_iff]
      exact ⟨by linarith,by linarith,by linarith⟩))
  have hu₂ : ∀ᶠ v in 𝓝 u, E v x ∈ ball y ε :=
    (continuous_orbit x).continuousAt.preimage_mem_nhds (by rw [← hu]; exact ball_mem_nhds _ hε)
  filter_upwards [hu₁,hu₂] with v hv hnear
  obtain ⟨hv₁,hv₂,hv₃⟩ := (by simpa only [lt_min_iff] using hv :
    |v| < 1 ∧ |v| < R ∧ |v| < r)
  exact ⟨⟨hnear,line_tube hl hv₁.le (by linarith) x⟩,
    hin (line_tube hl hv₁.le (by linarith) x)⟩

/-- Base partition data for the entropy comparison, with the exact step rate. -/
theorem haar_base_partition (ht : 0 < t) (hl : t < log lam) :
    ∃ P : MeasurablePartition X,
      BasePartition haar T t P.index ∧ stepRate haar T P.index = log lam := by
  obtain ⟨P,hP⟩ := cat_partition ht hl
  obtain ⟨hfin,hrate⟩ := entropy_of_partition ht hl hP
  exact ⟨P,⟨P.measurable_index,hP.increasing,hP.leaf (ae_of_all _ (tube_fast ht hl)),
    hP.inner,(finiteStep_iff_bddAbove ergodic_T.measurable P.measurable_index).mp hfin,
    atom_support ht hl hP⟩,hrate⟩

end
end InvariantGraphs.ExampleCat
