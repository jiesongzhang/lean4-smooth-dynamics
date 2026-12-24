import PesinBridge.BoxCoordinates
import PesinBridge.FastFubini
import PesinBridge.TubeSlicing
import PesinBridge.BallDomination

/-!
# A transverse tube bound implies the fast Fubini property

Sweep the centers in a fast box over the common window, using Euclidean
Hausdorff measure as the parameter law. The inverse projection gives the
Fubini property for this auxiliary measure. Its mass is positive, and
a transverse counting bound suffices for absolute continuity with
respect to ambient volume. Ergodicity then transfers the Fubini property
to the original probability.
-/

open Filter MeasureTheory Metric Set
open scoped NNReal ENNReal MeasureTheory

namespace InvariantGraphs.FastBox

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {f : X ≃ X} {t : ℝ} {k du : ℕ}
    (b : FastBox μ f t k du) {Q : X × E(du) → X}

/-- A Borel extension of the plaque map sends almost every parameter
slice to a measure absolutely continuous for Hausdorff measure in the
plaque dimension. -/
theorem plaque_map_ac (hm : Measurable Q) (heq : EqOn Q b.q (b.A ×ˢ b.B))
    {x : X} (hx : x ∈ b.A) :
    ((μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B).map (fun u => Q (x,u))
      ≪ (μH[(du : ℝ)] : Measure X) := by
  obtain ⟨L, hL⟩ := b.lip_π
  have hc : Measurable (fun u => Q (x,u)) := hm.comp measurable_prodMk_left
  refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
  rw [Measure.map_apply hc hS, Measure.restrict_apply (hc hS), finrank_euclideanSpace_fin]
  have hsub : (fun u => Q (x,u)) ⁻¹' S ∩ b.B ⊆ b.π '' (S ∩ b.D) := by
    rintro u ⟨hu, hb⟩
    have hu' : Q (x,u) ∈ S := hu
    rw [heq (show (x,u) ∈ b.A ×ˢ b.B from ⟨hx, hb⟩)] at hu'
    have h := b.maps x hx u hb
    exact ⟨b.q (x,u), ⟨hu', h.1.1⟩, h.2⟩
  have hbound := (hL.mono (inter_subset_right (s := S))).hausdorffMeasure_image_le
    (Nat.cast_nonneg du)
  rw [measure_mono_null inter_subset_left hzero, mul_zero] at hbound
  exact measure_mono_null hsub (nonpos_iff_eq_zero.mp hbound)

/-- The swept measure has the Fubini property, independently of any
transverse estimate. -/
theorem fastFubini_sweep (hm : Measurable Q) (heq : EqOn Q b.q (b.A ×ˢ b.B)) :
    FastFubini (((μ.restrict b.A).prod
      ((μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B)).map Q) f t du := by
  refine fastFubini_of_map_prod _ _ hm ?_ ?_
  · filter_upwards [ae_restrict_mem b.compactA.measurableSet] with x hx
    refine ⟨x, ?_⟩
    filter_upwards [ae_restrict_mem b.compactB.measurableSet] with u hu
    rw [heq (show (x,u) ∈ b.A ×ˢ b.B from ⟨hx, hu⟩)]
    exact b.leaf x hx u hu
  · filter_upwards [ae_restrict_mem b.compactA.measurableSet] with x hx
    exact b.plaque_map_ac hm heq hx

omit [BorelSpace X] in
/-- The box has positive mass in both the center and the parameter
variables. Thus any measurable sweep has positive total mass. -/
theorem sweep_pos (hm : Measurable Q) :
    0 < (((μ.restrict b.A).prod
      ((μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B)).map Q) univ := by
  let : IsFiniteMeasure ((μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B) :=
    isFiniteMeasure_restrict.mpr b.compactB.measure_lt_top.ne
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  exact ENNReal.mul_pos b.pos.ne' b.window_pos.ne'

variable [CompactSpace X] [IsFiniteMeasure μ]

/-- A ball of radius r meeting only order r^(k-du) of the centers,
in measure, yields order r^k of the swept measure. An ergodic measure
dominating the k-dimensional volume therefore has the Fubini property. -/
theorem fastFubini_of_tube_bound (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f) (hvol : (μH[(k : ℝ)] : Measure X) ≪ μ)
    {C : ℝ} (hh : ∀ z r, 0 < r →
      μ.real {x | x ∈ b.A ∧ ∃ y ∈ Tube f t b.R x, dist y z < r} ≤
        C * r ^ ((k : ℝ) - (du : ℝ))) :
    FastFubini μ f t du := by
  let ν := (μH[Module.finrank ℝ E(du)] : Measure E(du)).restrict b.B
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr b.compactB.measure_lt_top.ne
  have hν : ∀ᵐ u ∂ν, u ∈ b.B := ae_restrict_mem b.compactB.measurableSet
  obtain ⟨K, hπ⟩ := b.lip_π
  obtain ⟨C₁, hv⟩ := exists_restrict_ball_bound b.B
  have hv' : ∀ z r, 0 < r → ν.real (ball z r) ≤ C₁ * r ^ (du : ℝ) := by
    intro z r hr
    simpa only [ν, finrank_euclideanSpace_fin] using hv z r hr
  obtain ⟨Q, hm, heq, C', hC', hb⟩ :=
    exists_measurable_tube_slicing (k := (k : ℝ)) b.compactA b.compactB hπ b.cont
      hν b.maps hv' hh
  have hac : ((μ.restrict b.A).prod ν).map Q ≪ μ :=
    (ac_hausdorff_of_ball_bound hC' hb).trans hvol
  apply (b.fastFubini_sweep hm heq).of_overlap he hi hl
  rintro ⟨S, _, hS, hSc⟩
  have hz := measure_union_null hS (hac hSc)
  rw [union_compl_self] at hz
  exact (b.sweep_pos hm).ne' hz

include b in
/-- Full-dimensional plaques need only the trivial total mass bound. -/
theorem fastFubini_of_full_dimension (he : Ergodic f μ) (hi : Measurable f.symm)
    {L : ℝ≥0} (hl : LipschitzWith L f) (hvol : (μH[(k : ℝ)] : Measure X) ≪ μ)
    (hdim : du = k) : FastFubini μ f t du := by
  refine b.fastFubini_of_tube_bound he hi hl hvol (C := μ.real univ) ?_
  intro z r _
  rw [show (k : ℝ) - (du : ℝ) = 0 by rw [hdim, sub_self], Real.rpow_zero, mul_one]
  exact measureReal_mono (subset_univ _)

end InvariantGraphs.FastBox
