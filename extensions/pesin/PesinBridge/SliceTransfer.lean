module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Comparing transverse null sets on compact slices

Use two coordinate systems on a compact block. They share the horizontal
coordinate. In the first system the second coordinate is constant along
plaques. In the second it is an ambient coordinate. It suffices to
transfer nullity on compact subsets of almost every horizontal level.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped MeasureTheory NNReal

namespace InvariantGraphs

variable {X U V : Type*} [MetricSpace X] [MetricSpace U] [MetricSpace V]
  [MeasurableSpace U] [BorelSpace U]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {π : X → U} {ρ w : X → V} {A : Set X} {ν : Measure U} {κ : Measure V}

/-- Null sets for the reference transverse coordinate transfer back to
the ambient slice. Each compact test set lies on a single level. -/
def SliceTransfer (ν : Measure U) (κ : Measure V) (A : Set X)
    (π : X → U) (ρ w : X → V) : Prop :=
  ∀ᵐ u ∂ν, ∀ C : Set X, IsCompact C → C ⊆ A → (∀ x ∈ C, π x = u) →
    κ (w '' C) = 0 → κ (ρ '' C) = 0

/-- Fubini with one coordinate replaced by a transverse label.
No measurability of a family of leaf charts or their inverses is needed. -/
theorem SliceTransfer.prod_null [SFinite ν] [SFinite κ]
    (h : SliceTransfer ν κ A π ρ w) (hπ : ContinuousOn π A)
    (hρ : ContinuousOn ρ A) (hw : ContinuousOn w A)
    {C : Set X} (hC : IsCompact C) (hCA : C ⊆ A)
    (hnull : ∀ v, ν (π '' (C ∩ w ⁻¹' {v})) = 0) :
    (ν.prod κ) ((fun x => (π x, ρ x)) '' C) = 0 := by
  let S := (fun x => (π x, w x)) '' C
  have hm : MeasurableSet S :=
    (hC.image_of_continuousOn ((hπ.mono hCA).prodMk (hw.mono hCA))).measurableSet
  have hz : (ν.prod κ) S = 0 := by
    rw [Measure.prod_apply_symm hm]
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)).2
    refine .of_forall fun v => measure_mono_null ?_ (hnull v)
    rintro u ⟨x, hx, he⟩
    exact ⟨x, ⟨hx, congrArg Prod.snd he⟩, congrArg Prod.fst he⟩
  apply Measure.measure_prod_null_of_ae_null
    (hC.image_of_continuousOn ((hπ.mono hCA).prodMk (hρ.mono hCA))).measurableSet
  filter_upwards [h, Measure.measure_ae_null_of_prod_null hz] with u hu hzero
  let F := C ∩ π ⁻¹' {u}
  have hF : IsCompact F := hC.of_isClosed_subset
    ((hπ.mono hCA).preimage_isClosed_of_isClosed hC.isClosed isClosed_singleton)
    inter_subset_left
  have hzero' : κ (w '' F) = 0 := by
    refine measure_mono_null ?_ hzero
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨x, hx, Prod.ext hx' rfl⟩
  refine measure_mono_null ?_ (hu F hF (inter_subset_left.trans hCA)
    (fun _ hx => hx.2) hzero')
  rintro v ⟨x, hx, he⟩
  exact ⟨x, ⟨hx, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩

end InvariantGraphs
