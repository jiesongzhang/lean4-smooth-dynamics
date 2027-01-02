module

public import Billiards.EntropyLimit
public import Billiards.Universal

/-!
# One dyadic reduction for three dynamical observations

On the very same valid inputs, containing the vertical orbit in the
omega-limit set tests *nonhalting*. Even a semidecision procedure agreeing
with this test just on the encoded dyadics would suffice to enumerate the
complement of the halting problem.
-/

@[expose] public section

noncomputable section
namespace Billiards.Entropy

open Billiards.Optics Billiards.Flow Billiards.Restart Billiards.UniversalReduction
open Billiards.Restart.Compiler (Program)
open Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {δ : ℝ} {f : Frame E} {O : Oval E} (U : Input)
  (S : BeamChain U.machine.table δ U.machine.blank f) (H : Installed S.sides O)
  (routing : S.Routing)

def VerticalLimit (O : Oval E) (f : Frame E) (ρ : ℝ) (d : ℕ × ℕ) : Prop :=
  project f '' Vertical f.vertical ρ ⊆
    omegaLimit atTop (billiard O f) {Billiards.launch (value d)}

include H routing

theorem vertical_on_input (p : Program) (n : ℕ) :
    ¬ (Nat.Partrec.Code.eval p n).Dom ↔
      VerticalLimit O f S.sides.radius (reduction U S.P n p) := by
  let _ := U.machine.finiteQ
  let _ := U.machine.finiteA
  rw [VerticalLimit, value_reduction]
  exact S.nonhalting_iff_vertical H routing (U.machine.start p n) (U.machine.periodic p n)

theorem three_tests (p : Program) (n : ℕ) :
    let d := reduction U S.P n p
    let halts := (Nat.Partrec.Code.eval p n).Dom
    (halts ↔ Reaches (billiard O f) (detector U S.P) d) ∧
    (halts ↔ Periodic (billiard O f) d) ∧
    (¬ halts ↔ VerticalLimit O f S.sides.radius d) := by
  obtain ⟨h₁,h₂⟩ := same_inputs U S.P (S.beamReturn H H.height_bound routing) n p
  exact ⟨h₁,h₂,vertical_on_input U S H routing p n⟩

theorem vertical_not_re (n : ℕ) (F : (ℕ × ℕ) → Prop)
    (agrees : ∀ p : Program, F (reduction U S.P n p) ↔
      VerticalLimit O f S.sides.radius (reduction U S.P n p)) :
    ¬ REPred F := by
  intro h
  apply ComputablePred.halting_problem_not_re n
  have pred : REPred (fun p => F (reduction U S.P n p)) := by
    unfold REPred at h ⊢
    exact h.comp (reduction_computable U S.P n)
  exact pred.of_eq (fun p => (agrees p).trans (vertical_on_input U S H routing p n).symm)

end Billiards.Entropy
