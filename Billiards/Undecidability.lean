module

public import Billiards.PhysicalTable

/-!
# Undecidability for one planar billiard with dyadic launch data

The computational reduction gives a single effective map on a program
and its input. The position test and periodicity test use exactly the
same real launch point. The finite-flight predicate proves that the
motion used in either test is defined at every nonnegative time.
-/

@[expose] public section
noncomputable section
namespace Billiards
open Coding Restart Rounding Entropy UniversalReduction
open Restart.Compiler (Program)
open Set

def ValidFlight (O : Oval Plane) (y : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    let z := Flow.embed standardFrame (physical O t (launch y))
    Flow.At O (Flow.aim standardFrame y) t z ∧ z.1 ∈ O.body ∧ ‖z.2‖ = 1

/-- Discrete height inputs are pairs of naturals, representing m / 2^n.
Arbitrary answers outside the launch interval are allowed. -/
def UndecidableOn (δ : ℝ) (P : ℕ × ℕ → Prop) : Prop :=
  ∀ F, (∀ d, value d ∈ Ioo (-δ) δ → (F d ↔ P d)) → ¬ ComputablePred F

def UniversalBilliard (O : Oval Plane) (δ : ℝ) (W : Set Point)
    (e : Program × ℕ → ℕ × ℕ) : Prop :=
  RegularOval O ∧ 0 < δ ∧ IsOpen W ∧ DyadicWindow W ∧ IsCompact (closure W) ∧
  (∀ p ∈ closure W, standardFrame.coord p.1 p.2 ∈ interior O.body) ∧
  Computable e ∧ (∀ x, value (e x) ∈ Ioo (-δ) δ) ∧
  (∀ x, ValidFlight O (value (e x))) ∧
  (∀ p n, ((Nat.Partrec.Code.eval p n).Dom ↔ Reaches (physical O) W (e (p,n))) ∧
    ((Nat.Partrec.Code.eval p n).Dom ↔ Periodic (physical O) (e (p,n)))) ∧
  UndecidableOn δ (Reaches (physical O) W) ∧ UndecidableOn δ (Periodic (physical O))

variable {δ : ℝ}

theorem fixed_table (hδ : 0 < δ) (U : Input)
    (P : Parameters U.machine.A U.machine.Q U.machine.blank δ)
    (D : PhysicalTable P U.machine.table) :
    UniversalBilliard D.O δ (detector U P) (fun x ↦ reduction U P x.2 x.1) := by
  have h := D.located U.machine.mark
  refine ⟨D.regular,hδ,window_open _,detector_dyadic U P,h.1,h.2,joint_computable U P,
    fun x ↦ valid U P x.2 x.1,?_,fun p n ↦ same_inputs U P D.returns n p,
    no_decider U P D.returns,no_period_decider U P D.returns⟩
  intro x
  rw [value_reduction]
  exact D.flight (U.machine.start x.1 x.2)

theorem universal_of_tables (hδ : 0 < δ)
    (h : ∀ {A Q : Type} {blank : A} (P : Parameters A Q blank δ) (T : Table Q A),
      Nonempty (PhysicalTable P T)) :
    ∃ O W e, UniversalBilliard O δ W e := by
  obtain ⟨U⟩ := exists_input
  let _ := U.machine.finiteQ
  let _ := U.machine.finiteA
  obtain ⟨P⟩ := chooseParameters (Q := U.machine.Q) U.machine.blank hδ
  obtain ⟨D⟩ := h P U.machine.table
  exact ⟨_,_,_,fixed_table hδ U P D⟩

theorem universal_of_supply {ρ : ℝ} (hr : 0 < ρ) (hs : |ρ| ≤ 1/1024)
    (H : Optics.Supply standardFrame ρ) :
    ∃ (a : ℕ) (O : Oval Plane) (W : Set Point) (e : Program × ℕ → ℕ × ℕ),
      UniversalBilliard O ((2:ℝ)^a)⁻¹ W e := by
  obtain ⟨a,ha⟩ := tables_of_supply hr hs H
  exact ⟨a,universal_of_tables (by positivity) ha⟩

end Billiards
