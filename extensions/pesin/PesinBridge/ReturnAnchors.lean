module

public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Return pairs approximated by compatible anchors

A set of anchors need only meet every positive measurable subset of
a compact block. For each return time, the return set outside the
closure of its anchors is a measurable null set.
-/

@[expose] public section

open Set MeasureTheory

namespace InvariantGraphs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A G : Set X} {f : X ≃ X}

/-- After a common compact restriction, every returning point can be
approximated by anchors that return at the same time to the original
block. The anchors themselves need not be a measurable set. -/
theorem exists_return_anchors (hi : Continuous f.symm) (hAc : IsCompact A)
    (hAp : 0 < μ A)
    (h : ∀ C ⊆ A, MeasurableSet C → 0 < μ C → ∃ x ∈ C, x ∈ G) :
    ∃ V ⊆ A, IsCompact V ∧ 0 < μ V ∧ ∀ x ∈ V, ∀ n : ℕ, f.symm^[n] x ∈ V →
      x ∈ closure ((A ∩ f.symm^[n] ⁻¹' A) ∩ G) := by
  let R (n : ℕ) := A ∩ f.symm^[n] ⁻¹' A
  let E (n : ℕ) := R n \ closure (R n ∩ G)
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (hAc.measurableSet.inter (hAc.measurableSet.preimage
      (hi.iterate n).measurable)).diff isClosed_closure.measurableSet
  have hz (n : ℕ) : μ (E n) = 0 := by
    by_contra hn
    obtain ⟨x, hx, hg⟩ := h (E n) (fun _ he => he.1.1) (hm n) (pos_iff_ne_zero.mpr hn)
    exact hx.2 (subset_closure ⟨hx.1, hg⟩)
  have hp : 0 < μ (A \ ⋃ n, E n) := by
    rwa [measure_sdiff_null (measure_iUnion_null hz)]
  obtain ⟨V, hV, hc, hv⟩ := (hAc.measurableSet.diff (MeasurableSet.iUnion hm)).exists_lt_isCompact hp
  refine ⟨V, hV.trans sdiff_subset, hc, hv, ?_⟩
  intro x hx n hn
  by_contra hh
  exact (hV hx).2 (mem_iUnion.mpr ⟨n, ⟨(hV hx).1, (hV hn).1⟩, hh⟩)

end InvariantGraphs
