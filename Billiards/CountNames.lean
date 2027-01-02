module

public import Billiards.FlightNames

/-!
# Computing the reflection count from two integer labels

The input can be an arbitrary effective index for configurations. Only
the zigzag indices before and after the local head move enter the
count. Thus neither a logarithm of a real width nor an estimate on a
real return time is needed by the program which sums the legs.
-/

@[expose] public section
noncomputable section
namespace Billiards.Entropy
open Coding Restart Optics Flow

variable {X A Q : Type} [Primcodable X] {k j : X → ℤ} {δ : ℝ} {blank : A} {T : Table Q A}

theorem clock_program (a b M : ℕ) (h : Computable (fun x ↦ idx (k x)))
    (h' : Computable (fun x ↦ idx (j x))) :
    Computable (fun x ↦ clock a b M (k x) (j x)) := by
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hm : Computable (fun x ↦ max (idx (k x)) (idx (j x))) := by
    apply (add.comp h (Primrec.nat_sub.to_comp.comp h' h)).of_eq
    intro x
    change idx (k x) + (idx (j x) - idx (k x)) = max (idx (k x)) (idx (j x))
    omega
  have hs : Computable (fun x ↦ scale a b (k x) (j x)) :=
    add.comp (add.comp (Computable.const a)
      (mul.comp (Computable.const b) (Computable.succ.comp h)))
      (mul.comp (Computable.const 2) (Computable.succ.comp hm))
  simp only [clock,pow_two]
  exact add.comp (mul.comp (Computable.const 2)
    (add.comp (Computable.const M) (mul.comp hs hs))) (Computable.const 2)

namespace BeamChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : Frame E} {O : Oval E} (S : BeamChain T δ blank f)
    (c : X → Config Q A) (h : Computable (fun x ↦ idx (c x).head))
    (h' : Computable (fun x ↦ idx (T.step (c x)).head))
include h h'

omit [CompleteSpace E] in
theorem computable_length :
    Computable (fun x ↦ S.length (c x)) := by
  simp only [S.length_eq]
  exact clock_program _ _ _ h h'

theorem computable_legs (H : Installed S.sides O) (R : S.Routing) :
    Computable (fun x ↦ (S.returnFamily H H.height_bound R).n (address (c x))) := by
  change Computable (fun x ↦ S.length (c x) - 3 + 2)
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_sub.to_comp.comp
    (S.computable_length c h h') (Computable.const 3)) (Computable.const 2)

theorem clock_from_vertices (H : Installed S.sides O) (R : S.Routing)
    (hp : VertexNames f
      (fun x ↦ (S.returnFamily H H.height_bound R).path (address (c x)) 0)) :
    Billiards.Effective.Names (fun x ↦
      (S.returnFamily H H.height_bound R).time (address (c x))) :=
  ((S.returnFamily H H.height_bound R).computable_time H.plane (fun x ↦ address (c x))
    (S.computable_legs c h h' H R) hp).1

end BeamChain
end Billiards.Entropy
