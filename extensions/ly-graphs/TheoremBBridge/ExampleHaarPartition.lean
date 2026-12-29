import TheoremBBridge.ExampleHaarLaw
import PesinBridge.FastPartition
import PesinBridge.FastAtoms

/-!
# Increasing partitions for the cat map

A small closed ball gives the radius gap needed by the tube coding
construction. Typical atoms have positive, finite length and the Haar
conditional measures are normalized length on these atoms.
-/

open Filter Set MeasureTheory Real Metric
open scoped ENNReal Topology
open SmoothDynamics.ConditionalPlaques RenormalisationCLT.Pesin

namespace InvariantGraphs.ExampleCat
noncomputable section

open LeafLength
variable {t : ℝ} {P : MeasurablePartition X}

theorem segment_of_tube (ht : 0 < t) {R : ℝ} (hR : R ≤ 1/10) {x y : X}
    (hy : y ∈ Tube T t R x) :
    ∃ u : ℝ, E u x = y ∧ |u| = 2 * dist x y := by
  apply segment_of_past
  intro n
  exact (hy n).trans ((mul_le_mul_of_nonneg_right hR (exp_pos _).le).trans
    (mul_le_of_le_one_right (by norm_num)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (Nat.cast_nonneg _)))))

theorem cat_partition (ht : 0 < t) (hl : t < log lam) :
    ∃ P : MeasurablePartition X, FastAtoms haar T t P := by
  let A := closedBall (0 : X) (1/200)
  have hA : IsCompact A := isCompact_closedBall _ _
  have hpos : 0 < haar A := haar.measure_pos_of_mem_nhds
    (closedBall_mem_nhds (0:X) (by norm_num : (0:ℝ) < 1/200))
  have hblock : ∀ x ∈ A, ∀ y ∈ A, y ∈ Tube T t (10 * (1 / 100)) x →
      y ∈ Tube T t (1 / 100) x := by
    intro x hx y hy h
    obtain ⟨u,hu,hd⟩ := segment_of_tube ht (by norm_num) h
    have hxy : dist x y ≤ 1/100 := by
      linarith [dist_triangle_right x y (0:X), mem_closedBall.mp hx, mem_closedBall.mp hy]
    rw [← hu]
    exact line_tube hl (by linarith) (by linarith) x
  have hi : MeasurePreserving T.symm haar haar :=
    MeasurePreserving.symm (⟨T,continuous_T.measurable,continuous_T_symm.measurable⟩ : X ≃ᵐ X)
      ergodic_T.toMeasurePreserving
  obtain ⟨c,hc,hin,hout⟩ := exists_tube_label hi continuous_T_symm hA ht (by norm_num) hblock
  obtain ⟨Q,hQ,h₁,h₂,h₃⟩ := exists_fast_partition_of_label ergodic_T continuous_T_symm ht hc
    hA.measurableSet hpos hin hout
  exact ⟨Q,hQ,h₁,h₂,_,A,hA.measurableSet,hpos,h₃⟩

theorem atom_length (ht : 0 < t) (hl : t < log lam) (p : FastAtoms haar T t P) :
    ∀ᵐ x ∂haar, 0 < len P.index x ∧ len P.index x ≠ ∞ := by
  filter_upwards [p.inner,p.outer] with x hx hy
  obtain ⟨r,hr,hsub⟩ := hx
  obtain ⟨R,hR⟩ := hy
  obtain ⟨B,hB⟩ := tube_parameters ht R
  rw [len_eq]
  constructor
  · apply Measure.measure_pos_of_mem_nhds
    have hh : ∀ᶠ u : ℝ in 𝓝 0, |u| < min 1 r :=
      (continuous_abs.tendsto 0).eventually
        (gt_mem_nhds (by simpa using (lt_min one_pos hr)))
    filter_upwards [hh] with u hu
    exact hsub (line_tube hl (lt_min_iff.mp hu).1.le
      (by linarith [(lt_min_iff.mp hu).2]) x)
  · refine ne_top_of_le_ne_top (show volume (Icc (-B) B) < ∞ from isCompact_Icc.measure_lt_top).ne ?_
    apply measure_mono
    intro u hu
    obtain ⟨v,hv,hb⟩ := hB x (E u x) (hR hu)
    rw [← injective_E x hv]
    exact abs_le.mp hb

theorem atom_law (ht : 0 < t) (hl : t < log lam) (p : FastAtoms haar T t P) :
    ∀ᵐ x ∂haar, law haar P.index x = normalized P.measurable_index x := by
  refine conditional_length P.measurable_index (atom_length ht hl p) ?_
  filter_upwards [p.outer] with x hx
  obtain ⟨R,hR⟩ := hx
  obtain ⟨B,hB⟩ := tube_parameters ht R
  intro y hy
  obtain ⟨u,hu,_⟩ := hB x y (hR hy)
  exact ⟨u,hu⟩

end
end InvariantGraphs.ExampleCat
