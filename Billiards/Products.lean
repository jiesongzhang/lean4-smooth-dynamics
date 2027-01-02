module

public import Billiards.RealNames
public import Billiards.Roots

/-! # Computing products of bounded families of real numbers -/

@[expose] public section
namespace Billiards.Effective

theorem product_error {a b x y C ε : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C)
    (ha : ‖a-x‖ ≤ ε) (hb : ‖b-y‖ ≤ ε) (he : ε ≤ 1) :
    ‖a*b-x*y‖ ≤ (2*C+1)*ε := by
  have h₁ : ‖b‖ ≤ C+1 := by
    rw [← sub_add_cancel b y]
    exact (norm_add_le _ _).trans ((add_le_add (hb.trans he) hy).trans_eq (add_comm _ _))
  have h₂ : 0 ≤ ε := (norm_nonneg _).trans ha
  have h₃ : 0 ≤ C := (norm_nonneg _).trans hx
  rw [show a*b-x*y = (a-x)*b + x*(b-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul ha h₁ (norm_nonneg _) h₂)
    (mul_le_mul hx hb (norm_nonneg _) h₃)).trans_eq (by ring)

variable {X : Type} [Primcodable X] {f g : X → ℝ}

theorem Names.product (hf : Names f) (hg : Names g) {C : ℝ}
    (hc : ∀ x, ‖f x‖ ≤ C) (hd : ∀ x, ‖g x‖ ≤ C) :
    Names (fun z ↦ f z * g z) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (2*C+1) (show (1:ℝ) < 2 by norm_num)
  have hs : Computable (fun z : X × ℕ ↦ (z.1,u+z.2)) :=
    Computable.fst.pair (Primrec.nat_add.to_comp.comp (Computable.const u) Computable.snd)
  refine ⟨fun z ↦ mul (P (z.1,u+z.2)) (Q (z.1,u+z.2)),
    mul_comp (hP.comp hs) (hQ.comp hs),?_⟩
  intro z n
  have he : step (u+n) ≤ 1 := by
    rw [step,inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  rw [real_mul]
  exact (product_error (hc z) (hd z) (hp z _) (hq z _) he).trans
    ((mul_le_mul_of_nonneg_right hu.le (step_pos _).le).trans_eq (lipschitz_budget u n))

end Billiards.Effective
