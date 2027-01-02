module

public import Billiards.Compiler
public import Billiards.Geometric
public import Billiards.Oval
public import Billiards.ClosedSection
public import Billiards.Quantitative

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
