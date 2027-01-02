module

public import Billiards.PhysicalTable
public import Billiards.EntropyDynamical

/-! # The collision estimate and the suspension of a physical realization -/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Entropy Restart

variable {δ : ℝ} {A Q : Type} {blank : A} {T : Table Q A}
    {P : Parameters A Q blank δ}

/-- Both the quantitative entropy estimate and uniform transversality
hold on the very same compact invariant set. -/
def CollisionData (O : Oval Plane) (K : Set (Plane × Plane)) : Prop :=
  IsCompact K ∧ O.collision '' K = K ∧ ContinuousOn O.collision K ∧
  (∀ z ∈ K, (1:ℝ)/2 ≤ flightTime O.collision z ∧ flightTime O.collision z ≤ 4) ∧
  (∃ η : ℝ, 0 < η ∧ ∀ z ∈ K, inner ℝ z.2 (O.normal z.1) ≤ -η) ∧
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
    Real.log (sepNumber O.collision K ε n : ℝ) ≤ C * (n : ℝ) ^ (1 / 3 : ℝ)) ∧
  Dynamics.coverEntropy O.collision K = 0

theorem PhysicalTable.collisions [Finite Q] [Finite A] (D : PhysicalTable P T)
    (c : Config Q A) : CollisionData D.O (closure D.chain.visited) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Q
  obtain ⟨hc,he,hb,hz⟩ := D.chain.oval_entropy D.installed D.routing c
  obtain ⟨h₁,h₂,h₃⟩ := D.chain.regular_set D.installed D.routing c
  exact ⟨hc,he,h₁,h₂,h₃,hb,hz⟩

theorem PhysicalTable.suspension [Finite Q] [Finite A] (D : PhysicalTable P T)
    (c : Config Q A) :
    let R := D.chain.suspended D.installed D.routing
    IsCompact R.band ∧ Dynamics.coverEntropy (R.flow 1) Set.univ = 0 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Q
  obtain ⟨hc,_,_,_,_,hz⟩ := D.chain.canonical_suspension D.installed D.routing c
  exact ⟨hc,hz⟩

end Billiards
