module

public import Billiards.Joined
public import Billiards.EntropyConclusion
public import Billiards.EntropyUniversal

/-!
# The same table for the three tests and both entropy conclusions

The parameters of the reversible machine, section and optical construction
in this theorem are existentially quantified. The set on which the collision
entropy is measured uses the boundary hits of actual physical histories.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Restart Billiards.Coding Billiards.Flow Billiards.UniversalReduction
open Billiards.Restart.Compiler (Program)

def DiameterCriterion (O : Oval Plane) (ρ : ℝ) (e : Program × ℕ → ℕ × ℕ) : Prop :=
  0 < ρ ∧
  (∀ p ∈ Vertical standardFrame.vertical ρ,
    physical O (2*diameterTime ρ) (project standardFrame p) = project standardFrame p) ∧
  (∀ p n, ¬ (Nat.Partrec.Code.eval p n).Dom ↔ VerticalLimit O standardFrame ρ (e (p,n))) ∧
  (∀ n (F : (ℕ × ℕ) → Prop),
    (∀ p, F (e (p,n)) ↔ VerticalLimit O standardFrame ρ (e (p,n))) → ¬ REPred F)

theorem diameter_test {δ : ℝ} (U : Input)
    (P : Parameters U.machine.A U.machine.Q U.machine.blank δ)
    (D : PhysicalTable P U.machine.table) :
    DiameterCriterion D.O D.chain.sides.radius (fun x => reduction U P x.2 x.1) := by
  refine ⟨D.installed.positive, ?_, ?_, ?_⟩
  · intro p hp
    rw [physical, billiard, standardFrame_full.embed_project,
      vertical_periodic D.installed.circular D.installed.positive hp]
  · intro p n
    have h := vertical_on_input U D.chain D.installed D.routing p n
    rwa [D.data] at h
  · intro n F
    have h := vertical_not_re U D.chain D.installed D.routing n F
    rwa [D.data] at h

theorem same_table_dynamics :
    ∃ (a : ℕ) (U : Input) (P : Parameters U.machine.A U.machine.Q U.machine.blank ((2:ℝ)^a)⁻¹)
      (D : PhysicalTable P U.machine.table),
      let K := closure (D.chain.hits D.O)
      let e := fun x : Program × ℕ => reduction U P x.2 x.1
      Function.Injective (fun x => value (e x)) ∧
      UniversalBilliard D.O ((2:ℝ)^a)⁻¹ (detector U P) e ∧
      DiameterCriterion D.O D.chain.sides.radius e ∧
      CollisionData D.O K ∧ SuspensionData D.O K := by
  obtain ⟨a,U,P,D,γ,_,_,_,hc,hi,hb⟩ := one_table
  let _ := U.machine.finiteQ
  let _ := U.machine.finiteA
  let c : Config U.machine.Q U.machine.A := ⟨fun _ => U.machine.blank,U.machine.source,0⟩
  rw [← D.chain.hits_eq D.installed D.routing] at hc
  exact ⟨a,U,P,D,hi,hb,diameter_test U P D,hc,
    D.chain.suspended_hits D.installed D.routing c⟩

end Billiards.Entropy
