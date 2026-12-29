import TheoremBBridge.CUHyperbolic

/-!
# The product automorphism on a period lattice

The coordinates are ordered (first toral direction, circle, second
toral direction), so the following block is the product with the
identity in precisely the order used by the graph construction.
-/

namespace LedrappierYoung.StrongArc.Cone.HyperbolicBlock

noncomputable section

/-- A coefficient vector with prescribed entries. -/
def triple (x y z : ℝ) : Coeff := fun i => if i = 0 then x else if i = 1 then y else z

@[simp] theorem triple_zero (x y z : ℝ) : triple x y z 0 = x := rfl
@[simp] theorem triple_one (x y z : ℝ) : triple x y z 1 = y := rfl
@[simp] theorem triple_two (x y z : ℝ) : triple x y z 2 = z := rfl

def block (a b c d : ℤ) (x : Coeff) : Coeff :=
  triple (a*x 0 + b*x 2) (x 1) (c*x 0 + d*x 2)

variable (M : HyperbolicBlock)

def det : ℤ := M.a*M.d - M.b*M.c

theorem det_sq : (M.det : ℝ) * M.det = 1 := by
  rcases M.unimodular with h | h <;> simp [det,h]

def act := block M.a M.b M.c M.d

def unact := block (M.det*M.d) (-(M.det*M.b)) (-(M.det*M.c)) (M.det*M.a)

set_option maxHeartbeats 800000

theorem left_inverse : Function.LeftInverse M.unact M.act := by
  intro v
  ext i
  fin_cases i
  · trans (M.det : ℝ) * M.det * v 0
    · simp [act,unact,block,det]
      ring
    rw [det_sq,one_mul]
    rfl
  · rfl
  · trans (M.det : ℝ) * M.det * v 2
    · simp [act,unact,block,det]
      ring
    rw [det_sq,one_mul]
    rfl

theorem right_inverse : Function.RightInverse M.unact M.act := by
  intro v
  ext i
  fin_cases i
  · trans (M.det : ℝ) * M.det * v 0
    · simp [act,unact,block,det]
      ring
    rw [det_sq,one_mul]
    rfl
  · rfl
  · trans (M.det : ℝ) * M.det * v 2
    · simp [act,unact,block,det]
      ring
    rw [det_sq,one_mul]
    rfl

/-- The real action of the integral product automorphism. -/
def product : Coeff ≃L[ℝ] Coeff :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := M.act
      invFun := M.unact
      left_inv := M.left_inverse
      right_inv := M.right_inverse
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [act,block] <;> ring
      map_smul' := by
        intro t x
        ext i
        fin_cases i <;> simp [act,block] <;> ring }

def Integral (v : Coeff) : Prop := ∀ i, ∃ k : ℤ, v i = k

theorem block_integral (a b c d : ℤ) {v : Coeff} (h : Integral v) :
    Integral (block a b c d v) := by
  obtain ⟨s,hs⟩ := h 0
  obtain ⟨u,hu⟩ := h 2
  intro i
  fin_cases i
  · exact ⟨a*s+b*u,by simp [block,hs,hu]⟩
  · exact h 1
  · exact ⟨c*s+d*u,by simp [block,hs,hu]⟩

theorem integral_product (v : Coeff) : Integral v ↔ Integral (M.product v) := by
  constructor
  · exact block_integral M.a M.b M.c M.d
  intro h
  rw [← M.product.symm_apply_apply v]
  exact block_integral (M.det*M.d) (-(M.det*M.b)) (-(M.det*M.c)) (M.det*M.a) h

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Expression in the chosen physical period frame. -/
def model (e : Coeff ≃L[ℝ] W) : W ≃L[ℝ] W := (e.symm.trans M.product).trans e

theorem model_apply (e : Coeff ≃L[ℝ] W) (v : Coeff) : M.model e (e v) = e (M.product v) := by
  simp [model]

/-- In a period frame with kernel ℤ³ the automorphism preserves the
kernel in both directions. No metric compatibility of the frame is required. -/
theorem kernel {X : Type} [Zero X] (e : Coeff ≃L[ℝ] W) (π : W → X)
    (hπ : ∀ v : Coeff, π (e v) = 0 ↔ Integral v) (w : W) :
    π w = 0 ↔ π (M.model e w) = 0 := by
  obtain ⟨v,rfl⟩ := e.surjective w
  rw [model_apply,hπ,hπ]
  exact M.integral_product v

end
end LedrappierYoung.StrongArc.Cone.HyperbolicBlock
