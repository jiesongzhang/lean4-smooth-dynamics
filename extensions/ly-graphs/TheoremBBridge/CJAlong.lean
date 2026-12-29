import TheoremBBridge.CJTransform
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Chain rule in the central direction

The derivative test is imposed at a single time of each lifted path.
The scalar speed may have either sign. This avoids assumptions on
transverse differentiability or the uniqueness of central integral curves.
-/

open Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone.CenterJet

noncomputable section

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ}
    {D : X → Coeff →L[ℝ] Coeff} {J : X → Coeff → Coeff} {m : X → ℝ}
    {π : Coeff → X} {p q v : X → Coeff}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Along (π : Coeff → X) (p : X → Coeff) (u w : X → V) : Prop :=
  ∀ (g : ℝ → Coeff) (t a : ℝ), HasDerivAt g (a • p (π (g t))) t →
    HasDerivAt (fun s => u (π (g s))) (a • w (π (g t))) t

namespace Along

variable {u w u' w' : X → V} {s z s' z' : X → ℝ}

theorem const (π : Coeff → X) (p : X → Coeff) (c : V) :
    Along π p (fun _ => c) (fun _ => 0) := by
  intro g t a _
  rw [smul_zero]
  exact hasDerivAt_const t _

theorem add (h : Along π p u w) (k : Along π p u' w') :
    Along π p (fun x => u x + u' x) (fun x => w x + w' x) := by
  intro g t a hγ
  rw [smul_add]
  exact (h g t a hγ).add (k g t a hγ)

theorem sub (h : Along π p u w) (k : Along π p u' w') :
    Along π p (fun x => u x - u' x) (fun x => w x - w' x) := by
  intro g t a hγ
  rw [smul_sub]
  exact (h g t a hγ).sub (k g t a hγ)

theorem smul (h : Along π p s z) (k : Along π p u w) :
    Along π p (fun x => s x • u x) (fun x => s x • w x + z x • u x) := by
  intro g t a hγ
  rw [smul_add,smul_comm a (s _),← smul_assoc a (z _)]
  exact (h g t a hγ).smul (k g t a hγ)

theorem mul (h : Along π p s z) (k : Along π p s' z') :
    Along π p (fun x => s x * s' x) (fun x => z x * s' x + s x * z' x) := by
  intro g t a hγ
  rw [smul_eq_mul,mul_add,← mul_assoc,mul_left_comm a (s _)]
  exact (h g t a hγ).mul (k g t a hγ)

theorem const_mul (h : Along π p s z) (c : ℝ) :
    Along π p (fun x => c * s x) (fun x => c * z x) := by
  intro g t a hγ
  rw [smul_eq_mul,mul_left_comm]
  exact (h g t a hγ).const_mul _

theorem div_const (h : Along π p s z) (c : ℝ) :
    Along π p (fun x => s x / c) (fun x => z x / c) := by
  intro g t a hγ
  rw [smul_eq_mul,← mul_div_assoc]
  exact (h g t a hγ).div_const _

theorem coord (h : Along π p q v) (i : Fin 3) :
    Along π p (fun x => q x i) (fun x => v x i) := by
  intro g t a hγ
  exact hasDerivAt_pi.mp (h g t a hγ) i

theorem of_coord
    (h : ∀ i, Along π p (fun x => q x i) (fun x => v x i)) : Along π p q v := by
  intro g t a hγ
  exact hasDerivAt_pi.mpr (fun i => h i g t a hγ)

end Along

/-- First variations of the action and the two parameter changes. -/
structure Rules (π : Coeff → X) (p : X → Coeff) (f : X ≃ X)
    (D : X → Coeff →L[ℝ] Coeff) (J : X → Coeff → Coeff) (m : X → ℝ) : Prop where
  forward : ∀ {s z : X → ℝ}, Along π p s z →
    Along π p (fun x => s (f x)) (fun x => m x * z (f x))
  backward : ∀ {s z : X → ℝ}, Along π p s z →
    Along π p (fun x => s (f.symm x)) (fun x => z (f.symm x) / m (f.symm x))
  action : ∀ {u w : X → Coeff}, Along π p u w →
    Along π p (fun x => D x (u x)) (fun x => J x (u x) + D x (w x))

namespace Rules

variable (R : Rules π p f D J m) (h : Along π p q v)
include R h

theorem row (r : Fin 3 → ℝ) (i : Fin 3) :
    Along π p (fun x => rowError D r x (q x) i) (fun x => jetRow D J r q v x i) := by
  simpa only [rowError,jetRow,Pi.add_apply,add_sub_assoc] using
    (((R.action h).coord i).sub ((h.coord i).const_mul (r i)))

theorem corr (r : Fin 3 → ℝ) (i : Fin 3) :
    Along π p (fun x => correction f D r 1 q x i)
      (fun x => jetCorr f D J r m q v x i) :=
  (R.row h r i).sub ((R.row h r 1).mul (R.forward (h.coord i)))

theorem transform (hc : r 1 = 1) :
    Along π p (update f D r 1 q) (jet f D J r m q v) := by
  refine Along.of_coord fun i => ?_
  by_cases hi : i < 1
  · simp only [update,jet,ite_eq_left hi,hc,div_one]
    exact R.backward (((h.coord i).const_mul (r i)).add (R.corr h r i))
  by_cases hj : 1 < i
  · simp only [update,jet,ite_eq_right hi,ite_eq_left hj,hc,one_mul]
    exact ((R.forward (h.coord i)).sub (R.corr h r i)).div_const _
  simp only [update,jet,ite_eq_right hi,ite_eq_right hj]
  exact Along.const _ _ _

end Rules
end
end LedrappierYoung.StrongArc.Cone.CenterJet
