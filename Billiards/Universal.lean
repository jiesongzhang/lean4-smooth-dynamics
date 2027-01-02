module

public import Billiards.Parameters
public import Billiards.Effective
public import Billiards.Simulation
public import Billiards.RestartEffective

/-!
# The two decision problems on the same dyadic inputs

The geometric hypothesis is the beam realization of Proposition 2.1.
The machine used below is the fixed, reversible universal machine compiled
from the universal partial recursive evaluator.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Restart
open Restart.Compiler (Program)

namespace UniversalReduction

def value (p : ℕ × ℕ) : ℝ := (Binary.mk p.1 p.2).val

def Reaches (φ : Motion) (W : Set Point) (d : ℕ × ℕ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ (φ s (launch (value d))).1 ∈ W

def Periodic (φ : Motion) (d : ℕ × ℕ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ φ s (launch (value d)) = launch (value d)

/-- An encoding with a common direction. The program is the only input
when the parameter n is fixed. -/
structure Input where
  machine : Universal
  length : Program → ℕ → ℕ
  computable : ∀ n, Computable (fun p ↦ length p n)
  support : ∀ p n (k : ℤ), length p n < k.natAbs → machine.tape p n k = machine.blank
  lookup : ∀ n (f : machine.A → ℕ),
    Computable (fun x : Program × ℕ ↦ f (machine.tape x.1 n (cell x.2)))

theorem exists_input : Nonempty Input := by
  obtain ⟨U,b,h⟩ := exists_effective_universal
  exact ⟨⟨U,b,fun n ↦ (h n).1,fun p n ↦ (h n).2.1 p,fun n ↦ (h n).2.2⟩⟩

variable (U : Input) {δ : ℝ} (P : Parameters U.machine.A U.machine.Q U.machine.blank δ)

def reduction (n : ℕ) (p : Program) : ℕ × ℕ :=
  (inputCode P.alphabet P.label ⟨1,P.a⟩ P.b (U.length p n) (U.machine.start p n)).pack

theorem reduction_computable (n : ℕ) : Computable (reduction U P n) :=
  Effective.input_computable P.alphabet P.b (fun p ↦ U.machine.tape p n)
    (U.lookup n (fun a ↦ (P.alphabet.digit a).val)) P.label U.machine.source 0
    ⟨1,P.a⟩ (U.computable n)

theorem value_reduction (n : ℕ) (p : Program) :
    value (reduction U P n p) =
      height P.alphabet P.label P.scale (U.machine.start p n) := by
  have h := inputCode_correct P.alphabet P.label ⟨1,P.a⟩ P.radix
    U.machine.blank P.zero (U.length p n) (U.machine.start p n) (U.support p n)
  have e : (Binary.mk 1 P.a).val = P.scale := by simp [Binary.val, Parameters.scale]
  rw [e] at h
  exact h

def pairs := matching P.alphabet P.label P.scale P.pos U.machine.blank U.machine.table

def detector : Set Point := window (P.slotFor U.machine.mark)

theorem valid (n : ℕ) (p : Program) :
    value (reduction U P n p) ∈ Set.Ioo (-δ) δ := by
  rw [value_reduction]
  exact P.fits_height _

variable {φ : Motion} (R : BeamReturn (pairs U P) (Set.Ioo (-δ) δ) φ)
include R

theorem same_inputs (n : ℕ) (p : Program) :
    ((Nat.Partrec.Code.eval p n).Dom ↔ Reaches φ (detector U P) (reduction U P n p)) ∧
    ((Nat.Partrec.Code.eval p n).Dom ↔ Periodic φ (reduction U P n p)) := by
  unfold Reaches Periodic
  rw [value_reduction]
  have h₁ := R.visit U.machine.mark (P.state_fits _) (U.machine.start p n) U.machine.distinct
  have h₂ := R.periodic (U.machine.start p n)
  exact ⟨(U.machine.reaches p n).trans h₁.symm,(U.machine.periodic p n).trans h₂.symm⟩

/-- Even decisions restricted to the launch interval cannot be computable.
Outside it a putative decider may return an arbitrary answer. -/
theorem no_decider (F : (ℕ × ℕ) → Prop)
    (hyp : ∀ d, value d ∈ Set.Ioo (-δ) δ → (F d ↔ Reaches φ (detector U P) d)) :
    ¬ ComputablePred F := by
  intro hc
  apply ComputablePred.halting_problem 0
  apply (hc.comp (reduction_computable U P 0)).of_eq
  intro p
  exact (hyp _ (valid U P 0 p)).trans (same_inputs U P R 0 p).1.symm

theorem no_period_decider (F : (ℕ × ℕ) → Prop)
    (hyp : ∀ d, value d ∈ Set.Ioo (-δ) δ → (F d ↔ Periodic φ d)) :
    ¬ ComputablePred F := by
  intro hc
  apply ComputablePred.halting_problem 0
  apply (hc.comp (reduction_computable U P 0)).of_eq
  intro p
  exact (hyp _ (valid U P 0 p)).trans (same_inputs U P R 0 p).2.symm

end UniversalReduction
end Billiards
