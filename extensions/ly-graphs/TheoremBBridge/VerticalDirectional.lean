import TheoremBBridge.VerticalPast

/-!
# A disk derivative bound from two transverse directions

The projected directions (1,g) and (b,1) have slopes of absolute
value at most 1/3. The coordinate axes can be estimated by adding
their two triangle inequalities.
-/

open MeasureTheory Manifold Bundle Filter Module Set
open SmoothDynamics.Frame SmoothDynamics.GrowthTransport
open scoped Topology Manifold

namespace LedrappierYoung.Vertical

noncomputable section

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "I(" d ")" => 𝓘(ℝ, E(d))
local notation "TX(" d "," N ")" => (fun z : N => TangentSpace I(d) z)


open scoped ContDiff MeasureTheory
open RenormalisationCLT.Pesin InvariantGraphs LedrappierYoung.StrongArc

local notation "A" => 𝓘(ℝ, ℝ × ℝ)

namespace DiskContraction

theorem two_directions {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : (ℝ × ℝ) →L[ℝ] E) {g b R : ℝ} (hg : |g| ≤ 1/3) (hb : |b| ≤ 1/3)
    (hc : ‖D (1,g)‖ ≤ R) (hu : ‖D (b,1)‖ ≤ R) : ‖D‖ ≤ 3 * R := by
  have h₁ : ‖D (1,0)‖ ≤ R + (1/3) * ‖D (0,1)‖ := by
    have he : D (1,0) = D (1,g) - g • D (0,1) := by
      rw [← map_smul, ← map_sub]
      simp
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add hc ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have h₂ : ‖D (0,1)‖ ≤ R + (1/3) * ‖D (1,0)‖ := by
    have he : D (0,1) = D (b,1) - b • D (1,0) := by
      rw [← map_smul, ← map_sub]
      simp
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add hu ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hsum : ‖D (1,0)‖ + ‖D (0,1)‖ ≤ 3*R := by linarith
  refine D.opNorm_le_bound ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum) ?_
  intro p
  have he : D p = p.1 • D (1,0) + p.2 • D (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, mul_comm (3*R)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (norm_nonneg p))
  rw [mul_add, Prod.norm_def]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

variable {M : Type} [MetricSpace M] [ChartedSpace E(3) M] [IsManifold I(3) ∞ M]
    [RiemannianBundle TX(3,M)] {T : M ≃ M}
    {C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x)}
variable {g : ℝ × ℝ → M} {p : ℝ × ℝ} {K R : ℝ}

/-- Differential in ordinary plane coordinates. -/
def derivative (g : ℝ × ℝ → M) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] TangentSpace I(3) (g p) :=
  (mfderiv A I(3) g p).comp (NormedSpace.fromTangentSpace p).symm.toContinuousLinearMap

/-- Only two directions in the parameter plane are tested. -/
def AdaptedAt (g : ℝ × ℝ → M) (C U : ∀ x : M, Submodule ℝ (TangentSpace I(3) x))
    (K : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ a b : ℝ, |a| ≤ 1/3 ∧ |b| ≤ 1/3 ∧
    derivative g p (1,a) ∈ C (g p) ∧ ‖derivative g p (1,a)‖ ≤ K ∧
    derivative g p (b,1) ∈ U (g p) ∧ ‖derivative g p (b,1)‖ ≤ K

private theorem scale_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E →L[ℝ] F} {w : E} {P : ℝ}
    (h : ‖D w‖ * P ≤ ‖w‖) (hR : 0 ≤ R) (hP : 1 ≤ R * P) (hw : ‖w‖ ≤ K) :
    ‖D w‖ ≤ R * K := by
  exact (le_mul_of_one_le_right (norm_nonneg _) hP).trans
    ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left (h.trans hw) hR))

theorem iterate_bound (hC : InvariantTangentLine 3 T C) (hU : InvariantTangentLine 3 T U)
    (hf : ContMDiff I(3) I(3) 1 T) (hi : ContMDiff I(3) I(3) 1 T.symm)
    (hdom : ∀ x, lineExpansion 3 T C x ≤ lineExpansion 3 T U x)
    (hg : ContMDiffAt A I(3) 1 g p) (h : AdaptedAt g C U K p) (n : ℕ)
    (hR : 0 ≤ R) (hP : 1 ≤ R * pastProduct T (lineExpansion 3 T C) n (g p)) :
    ‖derivative (T.symm^[n] ∘ g) p‖ ≤ 3 * (R * K) := by
  let D := mfderiv I(3) I(3) (T.symm^[n]) (g p)
  have he (w : ℝ × ℝ) : derivative (T.symm^[n] ∘ g) p w = D (derivative g p w) := by
    unfold derivative
    rw [mfderiv_comp p ((hi.iterate _).mdifferentiable one_ne_zero _)
      (hg.mdifferentiableAt one_ne_zero)]
    rfl
  obtain ⟨a,b,ha,hb,hc,hc',hu,hu'⟩ := h
  have hp := hC.expansion_pos hf hi
  apply two_directions _ ha hb
  · rw [he]
    exact scale_norm (norm_mul_past hC hf hi hp (fun _ => le_rfl) hc n) hR hP hc'
  · rw [he]
    exact scale_norm (norm_mul_past hU hf hi hp hdom hu n) hR hP hu'

end DiskContraction
end
end LedrappierYoung.Vertical
