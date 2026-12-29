import TheoremBBridge.DiagonalDimension
import LedrappierYoung.FastPartitionTest
import LedrappierYoung.ZeroPast
import PesinBridge.TubeCountable

/-!
# Conditional dimension and the leafwise Fubini property

A fast partition may be subordinate only after a null set is discarded.
On that relative set a countable family of tubes still covers each
individual fast leaf by pieces on which the label is constant. If the
conditional dimension were too small, one ambient conull Borel set
would have zero leaf volume on every leaf.
-/

open MeasureTheory Filter Metric Set ErgodicTheory.Entropy ErgodicTheory.Multifractal
open InvariantGraphs InvariantGraphs.LedrappierYoung
open SmoothDynamics.LocalDimension SmoothDynamics.FastLeaves
open scoped Topology NNReal ENNReal MeasureTheory

namespace LedrappierYoung

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} {T : X ≃ X}
    {δ b t : ℝ} {du : ℕ}

/-- A pointwise upper dimension bound for an arbitrary set. No
positivity or measurability of this set is needed. -/
private theorem hausdorff_null_of_local [IsFiniteMeasure μ] {S : Set X}
    (h : ∀ x ∈ S, HasLocalDimension μ x δ) (hdu : 0 < du) (hd : δ < du) :
    (μH[(du : ℝ)] : Measure X) S = 0 := by
  obtain ⟨q, hq, hqu⟩ := exists_between (max_lt hd (Nat.cast_pos.mpr hdu))
  obtain ⟨hl, hq'⟩ := max_lt_iff.mp hq
  have hdim : dimH S ≤ ENNReal.ofReal q := by
    refine dimH_le_of_fine_cover_mass_lower (μ := μ) hq'.le fun x hx => ?_
    have hh := hasLocalDimension_iff_closedBall.mp (h x hx)
    apply exists_fine_ball_lower_of_tendsto hl _ hh.2
    intro r hr
    obtain ⟨s, hs, hsr⟩ := (hh.1.and (Ioc_mem_nhdsGT hr)).exists
    exact (ENNReal.toReal_pos_iff.mp hs).1.trans_le
      (measure_mono (closedBall_subset_closedBall hsr.2))
  suffices hdim' : dimH S < ↑(du : ℝ≥0) by
    simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt hdim'
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_natCast]
  exact hdim.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq'.le).mpr hqu)

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] {L : Label X} {W : Set X}

/-- Subordination in a regular set is enough. Each fiber piece on a
fixed fast leaf has its own conditional law, constant along that piece. -/
theorem fast_null_of_dimension_lt (hw : ∀ᵐ x ∂μ, x ∈ W)
    (hs : Recurrent.SubordinateAt μ T W L b) (ht : b < t)
    (hex : ∀ᵐ x ∂μ, Exact (L.law μ x) δ) (hdu : 0 < du) (hd : δ < du) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧
      ∀ x, (μH[(du : ℝ)] : Measure X) (D ∩ FastLeaf T t x) = 0 := by
  have hc := TwoSided.at_center (A := L) (hex.mono fun _ hx => hx.1)
  let p := fun z => z ∈ W ∧ HasLocalDimension (L.law μ z) z δ ∧
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ W, y ∈ leaf T t z → y ∈ Tube T t r z → L.l z = L.l y
  have hp : ∀ᵐ z ∂μ, p z := by
    filter_upwards [hw, hc, hs] with z hz hdim hz'
    obtain ⟨r, hr, hi, _⟩ := hz'
    refine ⟨hz, hdim, r, hr, fun y hy hl hu => hi y hy (leaf_antitone ht.le hl) ?_⟩
    intro n
    refine (hu n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr.le)
    rw [mul_comm (-t)]
    exact mul_le_mul_of_nonneg_left (neg_le_neg ht.le) (Nat.cast_nonneg n)
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let D := Nᶜ
  have hD (z) (hz : z ∈ D) : p z := of_not_not fun h => hz (hN h)
  refine ⟨D, hm.compl, measure_eq_zero_iff_ae_notMem.mp hn, fun x => ?_⟩
  obtain ⟨B, hB, hbase⟩ := exists_countable_tube_basis T t x
  let A := D ∩ FastLeaf T t x
  let C := {U ∈ B | ∃ z ∈ A, ∀ y ∈ A ∩ U, L.l z = L.l y}
  have hcount : C.Countable := hB.mono fun _ hu => hu.1
  have hcover : A ⊆ ⋃ U ∈ C, A ∩ U := by
    intro z hz
    obtain ⟨r, hr, hinner⟩ := (hD z hz.1).2.2
    obtain ⟨U, hu, hzu, hut⟩ := hbase z hz.2 r hr
    refine mem_iUnion₂.mpr ⟨U, ⟨hu, z, hz, ?_⟩, hz, hzu⟩
    rintro y ⟨⟨hy, hxy⟩, hyu⟩
    exact hinner y (hD y hy).1 (mem_trans (mem_symm (mem_iff_exp_bound.mpr hz.2))
      (mem_iff_exp_bound.mpr hxy)) (hut hyu)
  refine measure_mono_null hcover ((measure_biUnion_null_iff hcount).mpr fun U hu => ?_)
  obtain ⟨z, _, hconst⟩ := hu.2
  let : IsProbabilityMeasure (L.law μ z) := by unfold Label.law; infer_instance
  refine hausdorff_null_of_local (μ := L.law μ z) (fun y hy => ?_) hdu hd
  rw [L.constant μ z y (hconst y hy)]
  exact (hD y hy.1.1).2.1

omit [SecondCountableTopology X] [StandardBorelSpace X] in
/-- Entropy zero would make every fast leaf intersect a common conull
Borel set in at most one point. -/
theorem fast_null_of_zero_entropy [CompactSpace X] (ht : 0 < t) (hdu : 0 < du)
    (hT : MeasurePreserving T μ μ) (hi : MeasurePreserving T.symm μ μ)
    (hz : ksEntropy μ T = 0) :
    ∃ D : Set X, MeasurableSet D ∧ (∀ᵐ x ∂μ, x ∈ D) ∧
      ∀ x, (μH[(du : ℝ)] : Measure X) (D ∩ FastLeaf T t x) = 0 := by
  obtain ⟨D, hm, hd, _, h⟩ := zero_entropy_fast_singletons hT hi hz
  refine ⟨D, hm, hd, fun x => ?_⟩
  have hs : (D ∩ FastLeaf T t x).Subsingleton := fun _ hy _ hz' =>
    h _ hy.1 _ hz'.1 t ht (mem_trans (mem_symm (mem_iff_exp_bound.mpr hy.2))
      (mem_iff_exp_bound.mpr hz'.2))
  suffices hdim' : dimH (D ∩ FastLeaf T t x) < ↑(du : ℝ≥0) by
    simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt hdim'
  rw [hs.dimH_zero, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_natCast]
  exact ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hdu)

end LedrappierYoung
