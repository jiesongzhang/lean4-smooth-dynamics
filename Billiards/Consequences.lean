module

public import Billiards.Realization
public import Billiards.Universal

/-!
# One interval, one rectangle and one computable reduction

The remaining input to the two undecidability conclusions is now purely
geometric. The quantifier over motions comes after all the input data,
including the computable reduction itself.
-/

@[expose] public section
noncomputable section
namespace Billiards.UniversalReduction
open Coding Restart
open Restart.Compiler (Program)
open Set

def DyadicWindow (W : Set Point) : Prop :=
  ∃ u v : Binary, W = Ioo ((7:ℝ)/16) (9/16) ×ˢ Ioo u.val v.val ∧ u.val < v.val

variable (U : Input) {δ : ℝ} (P : Parameters U.machine.A U.machine.Q U.machine.blank δ)

theorem detector_dyadic : DyadicWindow (detector U P) := by
  let q := P.label U.machine.mark
  let u := Binary.mk (16*q + 15) (P.a+2)
  let v := Binary.mk (16*q + 21) (P.a+2)
  let I := P.slotFor U.machine.mark
  have hl : I.lower = u.val := by
    simp only [I,Parameters.slotFor,stateSlot,Beam.lower,Parameters.scale,u,Binary.val,q]
    push_cast
    rw [pow_add,mul_inv]
    ring
  have hr : I.upper = v.val := by
    simp only [I,Parameters.slotFor,stateSlot,Beam.upper,Parameters.scale,v,Binary.val,q]
    push_cast
    rw [pow_add,mul_inv]
    ring
  refine ⟨u,v,?_,?_⟩
  · rw [← hl,← hr]
    rfl
  · rw [← hl,← hr]
    unfold Beam.lower Beam.upper
    linarith [I.pos]

theorem detector_inside :
    closure (detector U P) ⊆ Icc ((7:ℝ)/16) (9/16) ×ˢ Ioo (-δ) δ := by
  let I := P.slotFor U.machine.mark
  refine (closure_minimal (t := Icc ((7:ℝ)/16) (9/16) ×ˢ I.enlarged)
    ?_ (isClosed_Icc.prod isClosed_Icc)).trans ?_
  · exact fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
  · exact fun _ hx ↦ ⟨hx.1,P.state_fits _ hx.2⟩

/-- The reduction is uniform in the program and numerical input. There is
no assumption that the motion or its observation predicates are computable.
Neither predicate agrees with a total decidable predicate on valid heights. -/
theorem uniform_reduction (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Countable ι) (M : Matching ι) (W : Set Point)
        (e : Program × ℕ → ℕ × ℕ),
      (∀ i, (M.src i).enlarged ⊆ Ioo (-δ) δ ∧ (M.dst i).enlarged ⊆ Ioo (-δ) δ) ∧
      IsOpen W ∧ DyadicWindow W ∧ closure W ⊆ Icc ((7:ℝ)/16) (9/16) ×ˢ Ioo (-δ) δ ∧
      Computable e ∧ (∀ x, value (e x) ∈ Ioo (-δ) δ) ∧
      ∀ φ : Motion, Nonempty (BeamReturn M (Ioo (-δ) δ) φ) →
        (∀ p n, ((Nat.Partrec.Code.eval p n).Dom ↔ Reaches φ W (e (p,n))) ∧
          ((Nat.Partrec.Code.eval p n).Dom ↔ Periodic φ (e (p,n)))) ∧
        (∀ F, (∀ d, value d ∈ Ioo (-δ) δ → (F d ↔ Reaches φ W d)) → ¬ ComputablePred F) ∧
        (∀ F, (∀ d, value d ∈ Ioo (-δ) δ → (F d ↔ Periodic φ d)) → ¬ ComputablePred F) := by
  obtain ⟨V⟩ := exists_input
  let _ := V.machine.finiteQ
  let _ := V.machine.finiteA
  obtain ⟨P⟩ := chooseParameters (Q := V.machine.Q) V.machine.blank hδ
  refine ⟨Address V.machine.Q V.machine.A, countable_addresses, pairs V P, detector V P,
    fun x ↦ reduction V P x.2 x.1, P.beams_fit _, window_open _, detector_dyadic V P,
    detector_inside V P, joint_computable V P, fun x ↦ valid V P x.2 x.1, ?_⟩
  rintro φ ⟨R⟩
  exact ⟨fun p n ↦ same_inputs V P R n p, no_decider V P R, no_period_decider V P R⟩

end Billiards.UniversalReduction
