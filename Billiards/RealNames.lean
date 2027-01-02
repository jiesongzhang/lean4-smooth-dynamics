module

public import Billiards.Precision

/-!
# Uniformly computable families of real numbers

A family indexed by discrete data is represented by one program,
with an additional input n requesting absolute error at most 2⁻ⁿ.
-/

@[expose] public section
namespace Billiards.Effective

variable {X Y : Type} [Primcodable X] [Primcodable Y]

def Names (f : X → ℝ) : Prop :=
  ∃ P : X × ℕ → Number, Computable P ∧ ∀ x n, ‖real (P (x,n)) - f x‖ ≤ step n

namespace Names
variable {f g : X → ℝ}

theorem reindex (hf : Names f) {a : Y → X} (ha : Computable a) :
    Names (fun y ↦ f (a y)) := by
  obtain ⟨P,hp,he⟩ := hf
  exact ⟨_,hp.comp ((ha.comp Computable.fst).pair Computable.snd),fun _ _ ↦ he _ _⟩

theorem dyadic {a : X → Number} (ha : Computable a) : Names (fun x ↦ real (a x)) := by
  refine ⟨fun z ↦ a z.1,ha.comp Computable.fst,?_⟩
  intro x n
  change ‖real (a x) - real (a x)‖ ≤ step n
  rw [sub_self,norm_zero]
  exact (step_pos _).le

theorem neg (hf : Names f) : Names (fun x ↦ -f x) := by
  obtain ⟨P,hp,he⟩ := hf
  refine ⟨fun z ↦ Effective.neg (P z),?_,?_⟩
  · exact (Computable.fst.comp (Computable.snd.comp hp)).pair
      ((Computable.fst.comp hp).pair (Computable.snd.comp (Computable.snd.comp hp)))
  · intro x n
    rw [real_neg,neg_sub_neg,norm_sub_rev]
    exact he x n

theorem add (hf : Names f) (hg : Names g) : Names (fun x ↦ f x + g x) := by
  obtain ⟨P,hp,he⟩ := hf
  obtain ⟨Q,hq,hd⟩ := hg
  have ha : Computable (fun z : X × ℕ ↦ (z.1,z.2+1)) :=
    Computable.fst.pair (Computable.succ.comp Computable.snd)
  refine ⟨fun z ↦ Effective.add (P (z.1,z.2+1)) (Q (z.1,z.2+1)),
    add_comp (hp.comp ha) (hq.comp ha),?_⟩
  intro x n
  rw [real_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (he x _) (hd x _)).trans_eq (half_step n))

theorem sub (hf : Names f) (hg : Names g) : Names (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Names
end Billiards.Effective
