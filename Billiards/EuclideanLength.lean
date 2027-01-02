module

public import Billiards.RealNames
public import Billiards.Roots
public import Billiards.OpticsParabola

/-!
# A computable Euclidean length from two Cartesian coordinates
-/

@[expose] public section
namespace Billiards.Effective
open Optics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coord_error (f : Frame E) (x y a b : ℝ) :
    ‖‖f.coord x y‖ - ‖f.coord a b‖‖ ≤ ‖x-a‖ + ‖y-b‖ := by
  rw [Real.norm_eq_abs]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [Frame.coord,Frame.coord,add_sub_add_comm,← sub_smul,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,f.h_unit,f.v_unit,mul_one,mul_one]

variable {X : Type} [Primcodable X]

theorem Names.length (f : Frame E) {a b : X → ℝ} (ha : Names a) (hb : Names b) :
    Names (fun z ↦ ‖f.coord (a z) (b z)‖) := by
  obtain ⟨P,hp,he⟩ := ha
  obtain ⟨Q,hq,hd⟩ := hb
  let p (z : X × ℕ) := P (z.1,z.2+1+1)
  let q (z : X × ℕ) := Q (z.1,z.2+1+1)
  let d (z : X × ℕ) := Effective.add (mul (p z) (p z)) (mul (q z) (q z))
  have hs : Computable (fun z : X × ℕ ↦ (z.1,z.2+1+1)) :=
    Computable.fst.pair (Computable.succ.comp (Computable.succ.comp Computable.snd))
  have hc : Computable d := add_comp (mul_comp (hp.comp hs) (hp.comp hs))
    (mul_comp (hq.comp hs) (hq.comp hs))
  refine ⟨fun z ↦ root (d z) (z.2+1),root_comp hc (Computable.succ.comp Computable.snd),?_⟩
  intro z n
  let v := f.coord (real (p (z,n))) (real (q (z,n)))
  have hv : ‖v‖^2 = real (d (z,n)) := by
    unfold v d
    rw [Frame.coord_square,real_add,real_mul,real_mul,pow_two,pow_two]
  have h₁ := root_error _ (n+1) (norm_nonneg _) hv
  have h₂ : ‖‖v‖ - ‖f.coord (a z) (b z)‖‖ ≤ step (n+1) :=
    (coord_error f _ _ _ _).trans
      ((add_le_add (he z _) (hd z _)).trans_eq (half_step (n+1)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans_eq (half_step n))

end Billiards.Effective
