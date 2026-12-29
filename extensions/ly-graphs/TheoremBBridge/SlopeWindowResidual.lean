import TheoremBBridge.SlopeWindowBasis

/-!
# A mixed forward and backward graph transform

Write the equation for a line in the chart where coordinate j is one.
Coordinates below j are updated from the predecessor and coordinates
above j from the successor. The resulting transform never divides
by a variable slope or a derivative of the perturbed system.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LedrappierYoung.StrongArc.Cone

variable {X : Type} {f : X ≃ X} {r : Fin 3 → ℝ} {δ γ : ℝ}
variable {D : X → Coeff →L[ℝ] Coeff} {i j : Fin 3} {p q : X → Coeff}

noncomputable section

def rowError (D : X → Coeff →L[ℝ] Coeff) (r : Fin 3 → ℝ)
    (x : X) (v : Coeff) (i : Fin 3) := D x v i - r i * v i

def correction (f : X ≃ X) (D : X → Coeff →L[ℝ] Coeff) (r : Fin 3 → ℝ)
    (j : Fin 3) (p : X → Coeff) (x : X) (i : Fin 3) :=
  rowError D r x (p x) i - rowError D r x (p x) j * p (f x) i

def update (f : X ≃ X) (D : X → Coeff →L[ℝ] Coeff) (r : Fin 3 → ℝ)
    (j : Fin 3) (p : X → Coeff) (x : X) (i : Fin 3) :=
  if i < j then (r i * p (f.symm x) i + correction f D r j p (f.symm x) i) / r j
  else if j < i then (r j * p (f x) i - correction f D r j p x i) / r i
  else 1

theorem Narrow.nonzero (H : Narrow D r δ γ) (hi : i < j) : r j ≠ 0 :=
  abs_pos.mp ((add_pos_of_nonneg_of_pos (abs_nonneg _) H.pos).trans_le (H.gap _ _ hi))

theorem Narrow.factor (H : Narrow D r δ γ) :
    ∃ K : ℝ, 0 ≤ K ∧ K < 1 ∧ ∀ i j, i < j → |r i| + 3 * δ ≤ K * |r j| := by
  let I := (Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 < p.2
  let a (p : Fin 3 × Fin 3) := (|r p.1| + 3 * δ) / |r p.2|
  have hn : I.Nonempty := ⟨(0,1), by simp [I]⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image I a hn
  have hlt := (Finset.mem_filter.mp hp).2
  have hr := abs_pos.mpr (H.nonzero hlt)
  refine ⟨a p,div_nonneg (add_nonneg (abs_nonneg _)
    (mul_nonneg (by norm_num) H.error.le)) hr.le,?_,?_⟩
  · unfold a
    rw [div_lt_iff₀ hr, one_mul]
    exact (add_lt_add_right H.small _).trans_le (H.gap _ _ hlt)
  intro s t hst
  exact (div_le_iff₀ (abs_pos.mpr (H.nonzero hst))).mp
    (hm (s,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hst⟩))

theorem Narrow.error_le (H : Narrow D r δ γ) (x : X) (v w : Coeff) (i : Fin 3)
    {d : ℝ} (h : ‖v-w‖ ≤ d) :
    |rowError D r x v i - rowError D r x w i| ≤ δ * d := by
  have he := H.rows x (v-w) i
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,mul_sub,sub_sub_sub_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left h H.error.le)

theorem Narrow.correction_le (H : Narrow D r δ γ)
    (hp : ∀ x, ‖p x‖ ≤ 1) (hq : ∀ x, ‖q x‖ ≤ 1)
    {d : ℝ} (hd : ∀ x, ‖p x - q x‖ ≤ d) (f : X ≃ X) (j : Fin 3) (x : X) (i : Fin 3) :
    |correction f D r j p x i - correction f D r j q x i| ≤ 3 * δ * d := by
  have h₁ := H.error_le x _ _ i (hd x)
  have h₂ := H.error_le x _ _ j (hd x)
  have h₃ : |rowError D r x (q x) j| ≤ δ :=
    (H.rows x _ _).trans ((mul_le_mul_of_nonneg_left (hq x) H.error.le).trans_eq (mul_one _))
  have hb : |(rowError D r x (p x) j - rowError D r x (q x) j) * p (f x) i| ≤ δ*d := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((coeff_le _ _).trans (hp _)) (abs_nonneg _)).trans
      ((mul_one _).trans_le h₂)
  have hc : |rowError D r x (q x) j * (p (f x) i - q (f x) i)| ≤ δ*d := by
    rw [abs_mul]
    exact mul_le_mul h₃ ((coeff_le _ _).trans (hd _)) (abs_nonneg _) H.error.le
  unfold correction
  rw [sub_sub_sub_comm]
  have hprod : ∀ a b u v : ℝ, a*u - b*v = (a-b)*u + b*(u-v) := by intros; ring
  rw [hprod]
  refine (abs_sub _ _).trans ((add_le_add h₁ ((abs_add_le _ _).trans (add_le_add hb hc))).trans ?_)
  exact le_of_eq (by ring)

end
end LedrappierYoung.StrongArc.Cone
