module

public import Billiards.AngleBudget
public import Billiards.Roots
public import Billiards.Oracle

/-!
# Uniform dyadic sampling of sine and cosine

All intermediate operations on the two components are exact. No
trigonometric function is used as a primitive in the program.
-/

@[expose] public section
namespace Billiards.Effective

abbrev Pair := Number × Number

def square (v : Pair) : Pair :=
  (add (mul v.1 v.1) (neg (mul v.2 v.2)),add (mul v.1 v.2) (mul v.1 v.2))

def seed (d : Number) (m : ℕ) : Pair := ((1,0,0),mul d (1,0,m))

def angle (z : Number × ℕ) : Pair :=
  square^[rounds z.1 z.2] (seed z.1 (rounds z.1 z.2))

theorem square_comp : Computable square := by
  have h₁ : Computable (@Prod.fst Number Number) := Computable.fst
  have h₂ : Computable (@Prod.snd Number Number) := Computable.snd
  have hn : Computable neg := (Computable.fst.comp Computable.snd).pair
    (Computable.fst.pair (Computable.snd.comp Computable.snd))
  exact (add_comp (mul_comp h₁ h₁) (hn.comp (mul_comp h₂ h₂))).pair
    (add_comp (mul_comp h₁ h₂) (mul_comp h₁ h₂))

theorem angle_comp : Computable angle := by
  have hm := Primrec.nat_mul.to_comp
  have ha := Primrec.nat_add.to_comp
  have hs : Computable (fun d : Number ↦ size d) :=
    ha.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hr : Computable (fun z : Number × ℕ ↦ rounds z.1 z.2) :=
    hm.comp (Computable.const 3)
      (ha.comp (hm.comp (Computable.const 2) (hs.comp Computable.fst)) Computable.snd)
  have h₀ : Computable (fun z : Number × ℕ ↦ seed z.1 (rounds z.1 z.2)) :=
    (Computable.const ((1,0,0) : Number)).pair
      (mul_comp Computable.fst ((Computable.const 1).pair ((Computable.const 0).pair hr)))
  have h : Computable₂ (fun _ : Number × ℕ ↦ fun v : ℕ × Pair ↦ square v.2) :=
    (square_comp.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec hr h₀ h).of_eq
  intro z
  unfold angle
  generalize seed z.1 (rounds z.1 z.2) = v
  induction rounds z.1 z.2 with
  | zero => rfl
  | succ n ih =>
    simp only [ih,Function.iterate_succ_apply']
    <;> rfl

noncomputable def complex (v : Pair) : ℂ := ↑(real v.1) + ↑(real v.2) * Complex.I

theorem complex_square (v : Pair) : complex (square v) = complex v ^ 2 := by
  simp only [complex,square,real_add,real_neg,real_mul,Complex.ofReal_add,Complex.ofReal_neg,
    Complex.ofReal_mul]
  rw [add_sq,mul_pow,Complex.I_sq]
  ring

theorem complex_seed (d : Number) (m : ℕ) :
    complex (seed d m) = 1 + ↑(real d * step m) * Complex.I := by
  simp only [complex,seed,real_mul]
  simp [real,step]

theorem complex_iterate (v : Pair) (m : ℕ) :
    complex (square^[m] v) = complex v ^ (2^m : ℕ) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',complex_square,ih,pow_succ,pow_mul]

theorem angle_error (d : Number) (n : ℕ) :
    ‖complex (angle (d,n)) - Complex.exp (real d * Complex.I)‖ ≤ step n := by
  rw [angle,complex_iterate,complex_seed]
  exact short_angle d n

theorem samples_cos : Sampled Real.cos := by
  refine ⟨fun z ↦ (angle z).1,Computable.fst.comp angle_comp,?_⟩
  intro d n
  have h := (Complex.abs_re_le_norm _).trans (angle_error d n)
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re] at h
  simpa [complex,Real.norm_eq_abs] using h

theorem samples_sin : Sampled Real.sin := by
  refine ⟨fun z ↦ (angle z).2,Computable.snd.comp angle_comp,?_⟩
  intro d n
  have h := (Complex.abs_im_le_norm _).trans (angle_error d n)
  rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im] at h
  simpa [complex,Real.norm_eq_abs] using h

end Billiards.Effective
