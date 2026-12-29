import PesinBridge.TubeKernel

/-!
# Borel tests on finite backward tubes

On a set of centers with finite tube mass, push each restricted measure
forward by the map sending a point to the pair of its center and itself.
Closed subsets of the product then give measurable evaluations by the
compact fiber theorem. Finiteness extends this to all Borel tests.
-/

open MeasureTheory Set
open scoped MeasureTheory

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {f : X ≃ X} {t : ℝ} {du : ℕ} {A : Set X}

/-- On the subtype of centers, even the mass of a varying Borel test is
measurable. Only the tube at the radius under consideration must be finite. -/
theorem measurable_tube_mass (hi : Continuous f.symm) (hd : 0 < du) {r : ℝ}
    (hf : ∀ x ∈ A, (μH[(du : ℝ)] : Measure X) (Tube f t r x) ≠ ⊤)
    {Z : Set (X × X)} (hZ : MeasurableSet Z) :
    Measurable fun x : A =>
      (μH[(du : ℝ)] : Measure X) (Tube f t r x ∩ {y | (x.val, y) ∈ Z}) := by
  let H : Measure X := μH[(du : ℝ)]
  let M (x : A) := (H.restrict (Tube f t r x)).map (Prod.mk x.val)
  have hM (x : A) (S : Set (X × X)) (hS : MeasurableSet S) :
      M x S = H (Tube f t r x ∩ {y | (x.val, y) ∈ S}) := by
    unfold M
    rw [Measure.map_apply measurable_prodMk_left hS,
      Measure.restrict_apply (measurable_prodMk_left hS), inter_comm]
    rfl
  have hfin : ∀ x, IsFiniteMeasure (M x) := by
    intro x
    refine ⟨?_⟩
    rw [hM x _ MeasurableSet.univ]
    exact (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr (hf x x.property))
  have hclosed (S : Set (X × X)) (hS : IsClosed S) : Measurable fun x => M x S := by
    simp_rw [fun x => hM x S hS.measurableSet]
    exact (measurable_hausdorff_fiber ((isClosed_tube hi t r).inter hS)
      (Nat.cast_pos.mpr hd)).comp measurable_subtype_coe
  have hm : Measurable M := Measurable.measure_of_isPiSystem
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed hclosed (hclosed _ isClosed_univ)
  simpa only [Function.comp_def, fun x => hM x Z hZ] using
    (Measure.measurable_coe hZ).comp hm

theorem measurable_tube_test_le (hi : Continuous f.symm) (hd : 0 < du)
    (hA : MeasurableSet A)
    (hf : ∀ x ∈ A, (μH[(du : ℝ)] : Measure X) (Tube f t 1 x) ≠ ⊤)
    {r : ℝ} (hr : r ≤ 1) {Z : Set (X × X)} (hZ : MeasurableSet Z) :
    MeasurableSet {x | x ∈ A ∧
      (μH[(du : ℝ)] : Measure X) (Tube f t r x ∩ {y | (x, y) ∈ Z}) = 0} := by
  have hf' (x) (hx : x ∈ A) : (μH[(du : ℝ)] : Measure X) (Tube f t r x) ≠ ⊤ :=
    ne_top_of_le_ne_top (hf x hx) (measure_mono (tube_mono hr))
  let E := {x | (μH[(du : ℝ)] : Measure X) (Tube f t r x ∩ {y | (x, y) ∈ Z}) = 0}
  change MeasurableSet (A ∩ E)
  rw [← Subtype.image_preimage_coe, (MeasurableEmbedding.subtype_coe hA).measurableSet_image]
  exact measurableSet_eq_fun (measurable_tube_mass hi hd hf' hZ) measurable_const

theorem measurable_tube_test (hi : Continuous f.symm) (hd : 0 < du)
    (hA : MeasurableSet A)
    (hf : ∀ x ∈ A, (μH[(du : ℝ)] : Measure X) (Tube f t 1 x) ≠ ⊤)
    {Z : Set (X × X)} (hZ : MeasurableSet Z) :
    MeasurableSet {x | x ∈ A ∧
      (μH[(du : ℝ)] : Measure X) (Tube f t 1 x ∩ {y | (x, y) ∈ Z}) = 0} :=
  measurable_tube_test_le hi hd hA hf le_rfl hZ

end InvariantGraphs
