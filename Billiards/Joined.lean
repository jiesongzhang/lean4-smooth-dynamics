module

public import Billiards.Compiler
public import Billiards.Geometric
public import Billiards.Oval
public import Billiards.ClosedSection
public import Billiards.Entropy

/-!
# Universal computation and zero collision entropy on the same table

The collision set is the closure of the actual successive impacts on
all encoded trajectories, including impacts between two returns.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Entropy Restart UniversalReduction
open Restart.Compiler (Program)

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

/-- The fixed machine with jointly injective launch heights, a smooth
regular parametrization, and the collision-entropy conclusion. -/
theorem one_table :
    ∃ (a : ℕ) (U : Input) (P : Parameters U.machine.A U.machine.Q U.machine.blank ((2:ℝ)^a)⁻¹)
      (D : PhysicalTable P U.machine.table) (γ : ℝ → Plane),
      Polar.Parametrizes D.O γ ∧ (∀ t, 0 < Rounding.curvature γ D.O.normal t) ∧
      (∀ y ∈ Set.Icc (-((2:ℝ)^a)⁻¹) ((2:ℝ)^a)⁻¹,
        standardFrame.coord (1/2) y ∈ interior D.O.body) ∧
      CollisionData D.O (closure D.chain.visited) ∧
      Function.Injective (fun x : Program × ℕ ↦ value (reduction U P x.2 x.1)) ∧
      UniversalBilliard D.O ((2:ℝ)^a)⁻¹ (detector U P) (fun x ↦ reduction U P x.2 x.1) := by
  obtain ⟨a,h⟩ := geometric_tables
  obtain ⟨U,hu⟩ := choose_separated
  let _ := U.machine.finiteA
  let _ := U.machine.finiteQ
  have hd : 0 < ((2:ℝ)^a)⁻¹ := by positivity
  obtain ⟨P⟩ := chooseParameters (Q := U.machine.Q) U.machine.blank hd
  obtain ⟨D⟩ := h P U.machine.table
  obtain ⟨γ,hγ,hκ⟩ := D.regular.parametrize
  let c : Config U.machine.Q U.machine.A := ⟨fun _ ↦ U.machine.blank,U.machine.source,0⟩
  exact ⟨a,U,P,D,γ,hγ,hκ,fun _ hy ↦ D.installed.closed_section hy,
    D.collisions c,hu.real P,fixed_table hd U P D⟩

/-- Finite transition tables and finite words may be given directly. -/
theorem finite_programs :
    ∃ (O : Oval Plane) (a : ℕ) (W : Set Point) (d : Interpreter.Description → ℕ × ℕ),
      Rounding.RegularOval O ∧ DyadicWindow W ∧ Computable d ∧
      Function.Injective (fun x ↦ value (d x)) ∧
      ∀ x, value (d x) ∈ Set.Ioo (-((2:ℝ)^a)⁻¹) ((2:ℝ)^a)⁻¹ ∧
        (Interpreter.Reaches x ↔ Reaches (physical O) W (d x)) ∧
        (Interpreter.Reaches x ↔ Periodic (physical O) (d x)) := by
  obtain ⟨a,U,P,D,γ,_,_,_,_,hi,hb⟩ := one_table
  obtain ⟨ho,_,_,hw,_,_,hc,hv,_,hh,_⟩ := hb
  obtain ⟨d,hd,he,hr⟩ := UniversalReduction.compile hc hi hv hh Interpreter.reaches_re
  exact ⟨D.O,a,_,d,ho,hw,hd,he,hr⟩

end Billiards
