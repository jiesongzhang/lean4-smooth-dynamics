module

public import PesinBridge.Tube
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Measurable transverse codes for backward tubes

For each point record which closures of basic open sets meet its set
of centers. Every such test defines a closed set by compactness of the
center space. Regularity lets the tests distinguish any two different
closed sets of centers.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace InvariantGraphs

/-- A closed relation with a compact, second countable regular parameter
space admits a Borel code for equality of its sections. -/
theorem exists_closed_relation_code {U X : Type*}
    [TopologicalSpace U] [CompactSpace U] [RegularSpace U] [SecondCountableTopology U]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {D : Set (U × X)} (hD : IsClosed D) :
    ∃ c : X → (ℕ → Bool), Measurable c ∧
      ∀ x y, c x = c y ↔ ∀ u, (u, x) ∈ D ↔ (u, y) ∈ D := by
  classical
  obtain ⟨B, hB⟩ := exists_seq_basis U
  let H (n : ℕ) := Prod.snd '' (D ∩ Prod.fst ⁻¹' closure (B n))
  have hH (n : ℕ) : IsClosed (H n) :=
    isClosedMap_snd_of_compactSpace _ (hD.inter (isClosed_closure.preimage continuous_fst))
  have hsub {x y : X} (h : ∀ n, x ∈ H n → y ∈ H n) (u : U) (hu : (u, x) ∈ D) :
      (u, y) ∈ D := by
    by_contra hn
    have hc : IsClosed {v : U | (v, y) ∈ D} :=
      hD.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨_, ⟨n, rfl⟩, hv, hs⟩ :=
      hB.exists_closure_subset (hc.isOpen_compl.mem_nhds (show u ∈ _ from hn))
    obtain ⟨⟨v, w⟩, ⟨hvd, hvb⟩, he⟩ :=
      h n ⟨(u, x), ⟨hu, subset_closure hv⟩, rfl⟩
    change w = y at he
    subst w
    exact hs hvb hvd
  refine ⟨fun x n => decide (x ∈ H n), measurable_pi_iff.mpr ?_, ?_⟩
  · intro n
    apply measurable_to_bool
    simpa only [preimage, mem_singleton_iff, Bool.decide_iff, ofPred_mem_eq] using
      (hH n).measurableSet
  intro x y
  constructor
  · intro he u
    have hh (n : ℕ) : x ∈ H n ↔ y ∈ H n := decide_eq_decide.mp (congrFun he n)
    exact ⟨hsub (fun n => (hh n).mp) u, hsub (fun n => (hh n).mpr) u⟩
  · intro he
    funext n
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨⟨u, z⟩, ⟨hu, hB'⟩, rfl⟩
      exact ⟨(u, y), ⟨(he u).mp hu, hB'⟩, rfl⟩
    · rintro ⟨⟨u, z⟩, ⟨hu, hB'⟩, rfl⟩
      exact ⟨(u, x), ⟨(he u).mpr hu, hB'⟩, rfl⟩

/-- Two points have the same code precisely when they belong to the same
backward tubes among all centers in `A`. Compactness is needed only for `A`. -/
theorem exists_tube_code {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X ≃ X} {A : Set X} (hi : Continuous f.symm) (hA : IsCompact A) (t R : ℝ) :
    ∃ c : X → (ℕ → Bool), Measurable c ∧
      ∀ x y, c x = c y ↔ ∀ u ∈ A, x ∈ Tube f t R u ↔ y ∈ Tube f t R u := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have hc : IsClosed {p : A × X | p.2 ∈ Tube f t R p.1} :=
    (isClosed_tube hi t R).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨c, hm, he⟩ := exists_closed_relation_code hc
  refine ⟨c, hm, fun x y => (he x y).trans ?_⟩
  exact ⟨fun h u hu => h ⟨u, hu⟩, fun h u => h u u.property⟩

end InvariantGraphs
