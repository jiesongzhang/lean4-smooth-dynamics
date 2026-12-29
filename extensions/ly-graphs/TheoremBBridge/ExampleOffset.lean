import TheoremBBridge.ExampleHaarDefect
import TheoremBBridge.ExampleChartTail

/-!
# Backward iterates of the translated partners in the affine patch

A vertical offset from the invariant graph in the forcing direction
is multiplied by the inverse of the corresponding multiplier in the
past. A single compact patch works for the entire backward trajectory.
-/

open Set Filter Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical

namespace LedrappierYoung.CatModel
noncomputable section

variable {a b c : ℝ}

def offset (i : Bool) (c : ℝ) (y : X) (r : ℝ) : X × Plane :=
  (y, embed (axis i (height c y - r)))

theorem inverse_offset (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (y : X) (r : ℝ) :
    let c := if i then b else a
    (system ha hb i).symm (offset i c y r) = offset i c (T.symm y) (c⁻¹ * r) := by
  apply (system ha hb i).injective
  rw [Homeomorph.apply_symm_apply]
  have h (s : ℝ) (hs : 1 < s) :
      s * (height s (T.symm y) - s⁻¹ * r) + ψ (T.symm y) = height s y - r := by
    have he := invariant_height hs (T.symm y)
    rw [T.apply_symm_apply] at he
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans hs).ne',one_mul,he]
    ring
  unfold system offset
  rw [skew_embed]
  cases i <;> simp [cat,axis,step,h a ha,h b hb]

theorem past_offset (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (y : X) (r : ℝ) (n : ℕ) :
    let c := if i then b else a
    (system ha hb i).symm^[n] (offset i c y r) =
      offset i c (T.symm^[n] y) (c⁻¹ ^ n * r) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,inverse_offset,
      pow_succ',mul_assoc]

theorem offset_comparison (i : Bool) (hc : 1 < c) (r : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x y : X) (n : ℕ),
      dist (sectionMap i c x).2 (offset i c y (c⁻¹ ^ n * r)).2 ≤
        B * |height c y - height c x - c⁻¹ ^ n * r| := by
  let f : X × ℝ → V := fun p => axis i (height c p.1 - p.2 * r)
  have hf : Continuous f := (continuous_axis i).comp
    (((continuous_height hc).comp continuous_fst).sub (continuous_snd.mul continuous_const))
  obtain ⟨B,hB,h⟩ := compact_patch
    ((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image hf)
  refine ⟨B,hB,fun x y n => ?_⟩
  have hp : c⁻¹ ^ n ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hc).le) n,
      pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans hc).le) (inv_le_one_of_one_le₀ hc.le)⟩
  have h₁ := (h _ ⟨_,⟨(x,0),⟨mem_univ _,left_mem_Icc.mpr zero_le_one⟩,rfl⟩,rfl⟩
    _ ⟨_,⟨(y,c⁻¹^n),⟨mem_univ _,hp⟩,rfl⟩,rfl⟩).2
  simp only [f,coords_embed,dist_axis,zero_mul,sub_zero] at h₁
  rw [abs_sub_comm,sub_right_comm] at h₁
  exact h₁

end
end LedrappierYoung.CatModel
