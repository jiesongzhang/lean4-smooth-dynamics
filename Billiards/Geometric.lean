module

public import Billiards.Undecidability
public import Billiards.OpticsTheorem

/-!
# Geometric realization and undecidability

These statements concern the smooth table and the computation performed
by its genuine billiard trajectories. The effectiveness here is that of
the input, i.e. a total computable function producing dyadic heights.
A uniform algorithm for computing every derivative of a parametrization
of the boundary is a further assertion.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Entropy Restart UniversalReduction
open Restart.Compiler (Program)
open scoped Topology

/-- The section scale may be chosen before the machine or its encoding. -/
theorem geometric_tables :
    ∃ a : ℕ, ∀ {A Q : Type} {blank : A}
      (P : Parameters A Q blank ((2:ℝ)^a)⁻¹) (T : Table Q A),
      Nonempty (PhysicalTable P T) := by
  obtain ⟨k,hk⟩ := (planar_of_full standardFrame_full).dyadic_supply
  obtain ⟨hs,h⟩ := hk k le_rfl
  exact tables_of_supply (by positivity) hs h

/-- A single fixed table. No optical, machine-theoretic or realization
hypotheses occur in this statement. -/
theorem geometric_universality :
    ∃ (a : ℕ) (O : Oval Plane) (W : Set Point) (e : Program × ℕ → ℕ × ℕ),
      UniversalBilliard O ((2:ℝ)^a)⁻¹ W e := by
  obtain ⟨a,h⟩ := geometric_tables
  exact ⟨a,universal_of_tables (by positivity) h⟩

/-- The same labels, radix and scale work for all injective local rules
on this alphabet. The absolute head position ranges over all integers. -/
theorem geometric_realization (A Q : Type) [Finite A] [Finite Q]
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace Q] [DiscreteTopology Q]
    (blank : A) :
    ∃ (a : ℕ) (P : Parameters A Q blank ((2:ℝ)^a)⁻¹),
      Topology.IsEmbedding (coordHeight P.alphabet P.label P.scale) ∧
      (∀ c : Config Q A, c.finiteTape blank →
        ∃ d : Binary, d.val = height P.alphabet P.label P.scale c) ∧
      ∀ U : RawTable Q A, Function.Injective U.step →
      ∃ (T : Table Q A) (D : PhysicalTable P T), T.step = U.step ∧
        ∀ c : Config Q A,
          let h := height P.alphabet P.label P.scale
          let τ := D.returns.time (address c)
          0 < τ ∧ physical D.O τ (launch (h c)) = launch (h (U.step c)) ∧
          (∀ t : ℝ, 0 < t → t < τ → physical D.O t (launch (h c)) ∉
            crossingSet (Set.Ioo (-((2:ℝ)^a)⁻¹) ((2:ℝ)^a)⁻¹)) ∧ ValidFlight D.O (h c) := by
  obtain ⟨a,h⟩ := geometric_tables
  obtain ⟨P⟩ := chooseParameters (Q := Q) blank (show (0:ℝ) < ((2:ℝ)^a)⁻¹ by positivity)
  refine ⟨a,P,isEmbedding_height _ _ _ P.pos,fun _ ↦ P.finite_height,?_⟩
  intro U hu
  obtain ⟨T,_,_,he⟩ := U.normalize blank hu
  obtain ⟨D⟩ := h P T
  refine ⟨T,D,he,?_⟩
  intro c
  rw [← he]
  exact ⟨D.returns.positive.trans_le (D.returns.lower _),(D.first c).1,(D.first c).2,D.flight c⟩

end Billiards
