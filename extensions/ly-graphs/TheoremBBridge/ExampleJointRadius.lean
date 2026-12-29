import TheoremBBridge.ExampleJointSeries
import TheoremBBridge.ExampleLineBlocks
import TheoremBBridge.ExampleHolder

/-!
# A pair of cylinder lengths for the lifted metric

At depth m the fine cylinder has diameter of order exp(-s m).
A base cylinder of depth n has graph diameter of order exp(-θ s n).
Choose m equal to floor(θ n) to compare them at the same radius.
-/

open Filter Real Set MeasureTheory
open scoped Topology ENNReal NNReal
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open RenormalisationCLT.Pesin

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c t τ r : ℝ} {i : Bool} {F : X × Plane ≃ₜ X × Plane}

variable {s : ℝ}

theorem on_fine_line (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c ≤ τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : X) (u : ℝ), |u| ≤ 1 →
      sectionMap i c (E u x) ∈ FastLeaf F.toEquiv τ (sectionMap i c x) →
      dist (sectionMap i c (E u x)) (sectionMap i c x) ≤ B * |u| := by
  obtain ⟨A,hA,hg⟩ := chart_comparison h
  have ha' := zero_lt_one.trans_le hA
  let D := max 1 (π / lam / (1 - c / lam))
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨A*D,mul_pos ha' (zero_lt_one.trans_le hd),fun x u hu hv => ?_⟩
  have hb := translation_bound hc hl x u
  rw [translation,defect_zero_of_fast h hc hτ hv,sub_zero] at hb
  refine (hg _ _).2.trans ?_
  rw [mul_assoc,chart_distance,local_distance hu]
  apply mul_le_mul_of_nonneg_left _ ha'.le
  apply max_le
  · linarith [le_mul_of_one_le_left (abs_nonneg u) hd,abs_nonneg u]
  · refine hb.trans ?_
    rw [show π * |u| / lam / (1 - c / lam) = π / lam / (1 - c/lam) * |u| by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

theorem joint_radius (h : GraphProperties F (sectionMap i c) a b c)
    (hc : 1 < c) (hl : c < lam) (hτ : log c ≤ τ) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : X) (u v : ℝ) (n : ℕ),
      |u| ≤ exp (-s * ⌊exponent c * n⌋₊) → |v| ≤ exp (-s * n) →
      sectionMap i c (E u x) ∈ FastLeaf F.toEquiv τ (sectionMap i c x) →
      dist (sectionMap i c (E v (E u x))) (sectionMap i c x) ≤
        K * exp (-(s * exponent c) * n) := by
  obtain ⟨B,hB,hf⟩ := on_fine_line h hc hl hτ
  obtain ⟨C,hg⟩ := graph_holder h hc hl
  have hθ := (exponent_mem hc hl).1
  refine ⟨(C:ℝ)+B*exp s,by positivity,fun x u v n hu hv hfast => ?_⟩
  have h₁ (k : ℕ) : exp (-s * k) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (Nat.cast_nonneg _))
  rw [add_mul]
  refine (dist_triangle _ (sectionMap i c (E u x)) _).trans (add_le_add ?_ ?_)
  · refine (hg.dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ C.property)
    have hd := local_distance (hv.trans (h₁ n)) (E u x)
    have hd' : dist (E v (E u x)) (E u x) ≤ exp (-s * n) := by linarith [abs_nonneg v]
    refine (rpow_le_rpow dist_nonneg hd' hθ.le).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  · refine ((hf _ _ (hu.trans (h₁ _)) hfast).trans
      (mul_le_mul_of_nonneg_left hu hB.le)).trans ?_
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hB.le
    apply exp_le_exp.mpr
    linarith [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (exponent c * n)) hs]

end
end LedrappierYoung.CatModel
