module

public import Billiards.Consequences
public import Billiards.RestartDistinct
public import Billiards.RestartTables

/-!
# Distinct program inputs give distinct physical heights

Injectivity here is tested after evaluating the dyadic numbers as reals.
Different pairs of integers representing the same dyadic value cannot
pass this test.
-/

@[expose] public section
noncomputable section
namespace Billiards.UniversalReduction
open Restart Coding
open Restart.Compiler (Program)

def separated (U : Input) : Prop :=
  Function.Injective (fun x : Program × ℕ ↦ U.machine.tape x.1 x.2)

theorem choose_separated : ∃ U : Input, separated U := by
  obtain ⟨V,hi,b,hb,hs,ht⟩ := exists_injective_universal
  exact ⟨⟨V,b,hb,hs,ht⟩,hi⟩

theorem separated.real {U : Input} (h : separated U) {δ : ℝ}
    (P : Parameters U.machine.A U.machine.Q U.machine.blank δ) :
    Function.Injective (fun x : Program × ℕ ↦ value (reduction U P x.2 x.1)) := by
  intro x y he
  change value (reduction U P x.2 x.1) = value (reduction U P y.2 y.1) at he
  rw [value_reduction,value_reduction] at he
  have eq := height_injective P.alphabet P.label P.scale P.pos he
  exact h (congrArg Config.tape eq)

/-- Any recursively enumerable test compiles to a physical launch, with
no change to the table or target. -/
theorem compile {O : Motion} {W : Set Point} {δ : ℝ} {e : Program × ℕ → ℕ × ℕ}
    (hc : Computable e) (hi : Function.Injective (fun x ↦ value (e x)))
    (hv : ∀ x, value (e x) ∈ Set.Ioo (-δ) δ)
    (hh : ∀ p n, ((Nat.Partrec.Code.eval p n).Dom ↔ Reaches O W (e (p,n))) ∧
      ((Nat.Partrec.Code.eval p n).Dom ↔ Periodic O (e (p,n))))
    {X : Type} [Primcodable X] {H : X → Prop} (h : REPred H) :
    ∃ d : X → ℕ × ℕ, Computable d ∧ Function.Injective (fun x ↦ value (d x)) ∧
      ∀ x, value (d x) ∈ Set.Ioo (-δ) δ ∧ (H x ↔ Reaches O W (d x)) ∧
        (H x ↔ Periodic O (d x)) := by
  obtain ⟨f,hf,hfi,hr⟩ := Domain.compile_re h
  let g (x : X) := (f x,(0:ℕ))
  have hg : Primrec g := Primrec.pair hf (Primrec.const _)
  have hgi : Function.Injective g := fun _ _ he ↦ hfi (congrArg Prod.fst he)
  exact ⟨e ∘ g,hc.comp hg.to_comp,hi.comp hgi,fun x ↦ ⟨hv _,
    (hr x 0).symm.trans (hh (f x) 0).1,(hr x 0).symm.trans (hh (f x) 0).2⟩⟩

end Billiards.UniversalReduction
