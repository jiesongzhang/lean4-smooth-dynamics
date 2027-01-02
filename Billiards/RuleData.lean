module

public import Billiards.Quantitative
public import Billiards.Oval
public import Billiards.ClosedSection
public import Billiards.Undecidability

/-!
# Joint geometric and dynamical conclusions for a reversible rule

All of the fields concern the same table and the same section. The
lower bound in the clock statement is uniform over the complete tape
space. The roof of the collision suspension, in contrast, is the length
of one free flight.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Entropy Restart Filter
open scoped Topology

variable {δ : ℝ} {A Q : Type} {blank : A} {T : Table Q A}
    {P : Parameters A Q blank δ}
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace Q] [DiscreteTopology Q]

structure RuleData (D : PhysicalTable P T) : Prop where
  boundary : ∃ γ : ℝ → Plane, Polar.Parametrizes D.O γ ∧
    ∀ t, 0 < Rounding.curvature γ D.O.normal t
  section_inside : ∀ y ∈ Set.Icc (-δ) δ, standardFrame.coord (1/2) y ∈ interior D.O.body
  lower : ∃ b : ℝ, 0 < b ∧ ∀ c : Config Q A, b ≤ D.returns.time (address c)
  locally_constant : ∀ p : Coordinates Q A, ∀ᶠ q in 𝓝 p,
    D.returns.time (address (config q)) = D.returns.time (address (config p))
  simulation : ∀ c : Config Q A,
    let h := height P.alphabet P.label P.scale
    let τ := D.returns.time (address c)
    ValidFlight D.O (h c) ∧
    physical D.O τ (launch (h c)) = launch (h (T.step c)) ∧
    ∀ t : ℝ, 0 < t → t < τ →
      physical D.O t (launch (h c)) ∉ crossingSet (Set.Ioo (-δ) δ)
  quadratic : ∀ c : Config Q A,
    (c.head.natAbs + 1)^2 ≤ D.chain.length c ∧
    D.chain.length c ≤ costFactor P.a P.b D.chain.M * (c.head.natAbs + 1)^2
  collisions : CollisionData D.O (closure D.chain.visited)
  suspension :
    let R := D.chain.suspended D.installed D.routing
    IsCompact R.band ∧ Dynamics.coverEntropy (R.flow 1) Set.univ = 0

theorem PhysicalTable.rule_data [Finite Q] [Finite A] (D : PhysicalTable P T)
    (c₀ : Config Q A) : RuleData D where
  boundary := D.regular.parametrize
  section_inside _ hy := D.installed.closed_section hy
  lower := ⟨D.returns.bound,D.returns.positive,fun c ↦ D.returns.lower (address c)⟩
  locally_constant := time_locally_constant D.returns.time
  simulation c := ⟨D.flight c,D.first c⟩
  quadratic := D.quadratic
  collisions := D.collisions c₀
  suspension := D.suspension c₀

end Billiards
