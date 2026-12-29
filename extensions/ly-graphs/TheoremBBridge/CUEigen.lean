import TheoremBBridge.CULattice

/-!
# Eigenbasis of the product with a circle

The lower left coefficient of the integer block cannot vanish. Both
eigenvectors can therefore be chosen as (λ − d,0,c), with the circle
axis inserted between them. They will be normalized in the physical
norm only after transporting the frame.
-/

namespace LedrappierYoung.StrongArc.Cone.HyperbolicBlock

noncomputable section

variable (M : HyperbolicBlock) (s u : ℝ)

/-- Columns (s−d,0,c), e₁, (u−d,0,c). -/
def eigenMap : Coeff →ₗ[ℝ] Coeff where
  toFun x := triple ((s-M.d)*x 0 + (u-M.d)*x 2) (x 1) (M.c*(x 0 + x 2))
  map_add' := by
    intro v w
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro t v
    ext i
    fin_cases i <;> simp <;> ring

theorem eigenMap_apply (v : Coeff) :
    M.eigenMap s u v = triple ((s-M.d)*v 0 + (u-M.d)*v 2) (v 1) (M.c*(v 0 + v 2)) := rfl

theorem eigenMap_injective (hne : s ≠ u) : Function.Injective (M.eigenMap s u) := by
  intro v w he
  rw [eigenMap_apply,eigenMap_apply] at he
  have he₀ := congrFun he 0
  have he₁ := congrFun he 1
  have he₂ := congrFun he 2
  simp only [triple_zero,triple_one,triple_two] at he₀ he₁ he₂
  have hc : (M.c : ℝ) ≠ 0 := by exact_mod_cast M.lower_ne_zero
  have he' := mul_left_cancel₀ hc he₂
  have h : (s-u)*(v 0 - w 0) = 0 := by
    nlinarith only [he₀,congrArg (fun t : ℝ => (u-M.d)*t) he']
  have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  ext i
  fin_cases i
  · exact h₀
  · exact he₁
  · exact (show v 2 = w 2 by linarith only [h₀,he'])

def eigenFrame (hne : s ≠ u) : Coeff ≃L[ℝ] Coeff :=
  (LinearEquiv.ofBijective (M.eigenMap s u) ⟨M.eigenMap_injective s u hne,
    LinearMap.injective_iff_surjective.mp (M.eigenMap_injective s u hne)⟩).toContinuousLinearEquiv

theorem eigenFrame_apply (hne : s ≠ u) (v : Coeff) :
    M.eigenFrame s u hne v = M.eigenMap s u v := rfl

theorem product_apply (v : Coeff) : M.product v = M.act v := rfl

theorem eigen_vector (t : ℝ)
    (ht : t^2 - (M.a+M.d : ℝ)*t + (M.a*M.d - M.b*M.c : ℝ) = 0) :
    M.product (triple (t-M.d) 0 M.c) = t • triple (t-M.d) 0 M.c := by
  ext i
  fin_cases i
  · simp [product_apply,act,block]
    nlinarith only [ht]
  · simp [product_apply,act,block]
  · simp [product_apply,act,block]
    ring

theorem eigen_columns (hne : s ≠ u)
    (hs : s^2 - (M.a+M.d : ℝ)*s + (M.a*M.d - M.b*M.c : ℝ) = 0)
    (hu : u^2 - (M.a+M.d : ℝ)*u + (M.a*M.d - M.b*M.c : ℝ) = 0)
    (i : Fin 3) :
    M.product (column (M.eigenFrame s u hne) i) =
      triple s 1 u i • column (M.eigenFrame s u hne) i := by
  have h₀ : column (M.eigenFrame s u hne) 0 = triple (s-M.d) 0 M.c := by
    simp [column,eigenFrame_apply,eigenMap_apply]
  have h₁ : column (M.eigenFrame s u hne) 1 = triple 0 1 0 := by
    simp [column,eigenFrame_apply,eigenMap_apply]
  have h₂ : column (M.eigenFrame s u hne) 2 = triple (u-M.d) 0 M.c := by
    simp [column,eigenFrame_apply,eigenMap_apply]
  fin_cases i
  · change M.product (column (M.eigenFrame s u hne) 0) = s • column (M.eigenFrame s u hne) 0
    rw [h₀]
    exact M.eigen_vector s hs
  · change M.product (column (M.eigenFrame s u hne) 1) =
      (1:ℝ) • column (M.eigenFrame s u hne) 1
    simp [h₁,product_apply,act,block]
  · change M.product (column (M.eigenFrame s u hne) 2) = u • column (M.eigenFrame s u hne) 2
    rw [h₂]
    exact M.eigen_vector u hu

end
end LedrappierYoung.StrongArc.Cone.HyperbolicBlock
