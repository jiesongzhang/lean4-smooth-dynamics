module

public import Billiards.VectorNames

/-!
# Primitive-recursive selection of the rows in the optical plans

A signed row index is the difference of two natural numbers. Equality
with either endpoint and parity of the signed index are primitive
recursive on this representation, including for negative indices.
The two half-infinite plans have opposite choices of the even row.
-/

@[expose] public section

namespace Billiards.Optics.Rational

namespace PlanRows

variable {Y : Type} [Primcodable Y] {i k d m : Y → ℕ} {u v w : Y → Vec}

/-- The left endpoint is row zero. -/
theorem at_zero (hi : Primrec i) (hk : Primrec k) :
    PrimrecPred (fun y => (i y : ℤ) - k y = 0) := by
  have he : (fun y => (i y : ℤ) - k y = 0) = (fun y => i y = k y) := by
    funext y
    apply propext
    omega
  rw [he]
  exact Primrec.eq.comp hi hk

/-- Equality with the final row of the finite plan. -/
theorem at_end (hi : Primrec i) (hk : Primrec k) (hd : Primrec d) :
    PrimrecPred (fun y => (i y : ℤ) - k y = (d y : ℤ)) := by
  have he : (fun y => (i y : ℤ) - k y = (d y : ℤ)) =
      (fun y => i y = d y + k y) := by
    funext y
    apply propext
    omega
  rw [he]
  exact Primrec.eq.comp hi (Primrec.nat_add.comp hd hk)

theorem even_index (hi : Primrec i) (hk : Primrec k) :
    PrimrecPred (fun y => ((i y : ℤ) - k y) % 2 = 0) := by
  have he : (fun y => ((i y : ℤ) - k y) % 2 = 0) =
      (fun y => i y % 2 = k y % 2) := by
    funext y
    apply propext
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact Int.natCast_modEq_iff (a := i y) (b := k y) (n := 2)
  rw [he]
  exact Primrec.eq.comp (Primrec.nat_mod.comp hi (Primrec.const 2))
    (Primrec.nat_mod.comp hk (Primrec.const 2))

theorem step_choice (p : Prop) [Decidable p] (A B : Data) (n : ℕ) (r : ℚ) (x y z : Vec) :
    (if p then A else B).step n r x y z =
      if p then A.step n r x y z else B.step n r x y z := by
  by_cases h : p <;> simp [h]

theorem up_step (hm : Primrec m) (r : ℚ) (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => up.step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r (VVal.const diameter) (VVal.const diameter) hu hv hw true true

theorem down_step (hm : Primrec m) (r : ℚ) (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => down.step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r (VVal.const (-diameter)) (VVal.const (-diameter)) hu hv hw true true

theorem start_step (hm : Primrec m) (r : ℚ) {a : Y → Vec} (ha : VVal a)
    (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => (start (a y)).step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r ha (VVal.const diameter) hu hv hw false true

theorem finish_step (hm : Primrec m) (r : ℚ) {b : Y → Vec} (hb : VVal b)
    (hu : VVal u) (hv : VVal v) (hw : VVal w) :
    VVal (fun y => (finish (b y)).step (m y) r (u y) (v y) (w y)) :=
  VVal.step hm r (VVal.const (-diameter)) hb hu hv hw true false

end PlanRows

open PlanRows

variable {X : Type} [Primcodable X]

theorem left_rows (r : ℚ) {a : X → Vec} (h : VVal a) :
    Rows (fun x => leftPlan (a x)) r := by
  intro Y _ j i k m hj hi hk hm u v w hu hv hw
  simp only [leftPlan, core, step_choice]
  exact VVal.ite (at_zero hi hk) (start_step hm r (h.pull hj) hu hv hw)
    (VVal.ite (even_index hi hk) (up_step hm r hu hv hw) (down_step hm r hu hv hw))

theorem right_rows (r : ℚ) {b : X → Vec} (h : VVal b) :
    Rows (fun x => rightPlan (b x)) r := by
  intro Y _ j i k m hj hi hk hm u v w hu hv hw
  simp only [rightPlan, step_choice]
  exact VVal.ite (at_zero hi hk) (finish_step hm r (h.pull hj) hu hv hw)
    (VVal.ite (even_index hi hk) (down_step hm r hu hv hw) (up_step hm r hu hv hw))

theorem finite_rows (r : ℚ) {a b : X → Vec} {d : X → ℕ}
    (ha : VVal a) (hb : VVal b) (hd : Primrec d) :
    Rows (fun x => finitePlan (a x) (b x) (d x)) r := by
  intro Y _ j i k m hj hi hk hm u v w hu hv hw
  simp only [finitePlan, core, step_choice]
  exact VVal.ite (at_zero hi hk) (start_step hm r (ha.pull hj) hu hv hw)
    (VVal.ite (at_end hi hk (hd.comp hj)) (finish_step hm r (hb.pull hj) hu hv hw)
      (VVal.ite (even_index hi hk) (up_step hm r hu hv hw) (down_step hm r hu hv hw)))

end Billiards.Optics.Rational
