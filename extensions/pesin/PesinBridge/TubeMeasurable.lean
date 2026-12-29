module

public import PesinBridge.Tube
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Dynamics.Ergodic.Conservative

@[expose] public section

/-!
# Measurability of good tube centers

Both failures of the projection criterion can be witnessed by points of
compact metric spaces. Projecting the closed sets of counterexamples to
each open approximation gives a countable family of closed exceptional sets.
-/

open Set

namespace InvariantGraphs

/-- Fiberwise inclusion in a Gδ relation is Gδ when the first relation
is closed and its second coordinate ranges over a compact space. -/
theorem isGδ_fiber_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {s u : Set (X × Y)} (hs : IsClosed s) (hu : IsGδ u) :
    IsGδ {x : X | ∀ y : Y, (x, y) ∈ s → (x, y) ∈ u} := by
  obtain ⟨O, ho, rfl⟩ := hu.eq_iInter_nat
  refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n => (Prod.fst '' (s \ O n))ᶜ, ?_, ?_⟩
  · exact fun n => (isClosedMap_fst_of_compactSpace _ (hs.sdiff (ho n))).isOpen_compl
  · ext x
    rw [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h n ⟨⟨a, y⟩, ⟨hy, hn⟩, rfl⟩
      exact hn (mem_iInter.mp (h y hy) n)
    · intro h y hy
      refine mem_iInter.mpr fun n => ?_
      by_contra hn
      exact h n ⟨(x, y), ⟨hy, hn⟩, rfl⟩

variable {M N : Type*} [MetricSpace M] [MetricSpace N] [CompactSpace N] [CompactSpace M]
  {f : M ≃ M} {F : N ≃ N} {proj : N → M}

/-- The good centers form a Gδ set, even before a measure is specified. -/
theorem isGδ_tubeGood (hf : Continuous f.symm) (hF : Continuous F.symm)
    (hp : Continuous proj) (t R r : ℝ) :
    IsGδ {z | TubeGood f F proj t R r z} := by
  have hT := isClosed_tube hF t R
  have hi : IsClosed {p : N × N × N | p.2.1 ∈ Tube F t R p.1 ∧
      p.2.2 ∈ Tube F t R p.1 ∧ proj p.2.1 = proj p.2.2} := by
    have h₁ := hT.preimage (show Continuous (fun p : N × N × N => (p.1, p.2.1)) by fun_prop)
    have h₂ := hT.preimage (show Continuous (fun p : N × N × N => (p.1, p.2.2)) by fun_prop)
    have h₃ : IsClosed {p : N × N × N | proj p.2.1 = proj p.2.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact h₁.inter (h₂.inter h₃)
  have hd : IsClosed {p : N × N × N | p.2.1 = p.2.2} := isClosed_eq (by fun_prop) (by fun_prop)
  have hs : IsClosed {p : N × M | p.2 ∈ Tube f t r (proj p.1)} :=
    (isClosed_tube hf t r).preimage
      (show Continuous (fun p : N × M => (proj p.1, p.2)) by fun_prop)
  have hu : IsClosed {p : N × M | p.2 ∈ proj '' Tube F t R p.1} := by
    have himg : {p : N × M | p.2 ∈ proj '' Tube F t R p.1} =
        (fun q : N × N => (q.1, proj q.2)) '' {q : N × N | q.2 ∈ Tube F t R q.1} := by
      ext ⟨z, y⟩
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(z, w), hw, rfl⟩
      · rintro ⟨⟨x, w⟩, hw, he⟩
        cases he
        exact ⟨w, hw, rfl⟩
    rw [himg]
    exact (hT.isCompact.image (by fun_prop)).isClosed
  have hbot := isGδ_fiber_subset hs hu.isGδ
  have htop : IsGδ {z | InjOn proj (Tube F t R z)} := by
    convert isGδ_fiber_subset hi hd.isGδ using 1
    ext z
    constructor
    · rintro h ⟨x, y⟩ ⟨hx, hy, he⟩
      exact h hx hy he
    · intro h x hx y hy he
      exact h (x, y) ⟨hx, hy, he⟩
  exact htop.inter hbot

/-- Good tube centers are Borel measurable, with no measurable choice of
leaf coordinates or tangent frames required. -/
theorem measurableSet_tubeGood [MeasurableSpace N] [BorelSpace N]
    (hf : Continuous f.symm) (hF : Continuous F.symm) (hp : Continuous proj) (t R r : ℝ) :
    MeasurableSet {z | TubeGood f F proj t R r z} :=
  (isGδ_tubeGood hf hF hp t R r).measurableSet

end InvariantGraphs
