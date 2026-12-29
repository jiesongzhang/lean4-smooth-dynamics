import TheoremBBridge.FamilySeries
import TheoremBBridge.FamilySystem
import InvariantGraphs.Projection

/-!
# Fast lifts of the Fourier family in the projective metric

The translated pair at time minus n is the same pair at the past center
with the orbit parameter divided by the n-th power of the expansion.
On a bounded parameter strip one compact affine patch works for the full
past of every such pair.
-/

open Set Filter Topology Real
open scoped LedrappierYoung.CatModel
open InvariantGraphs InvariantGraphs.ExampleCat InvariantGraphs.ExampleProjective
open InvariantGraphs.ExampleVertical

namespace LedrappierYoung.Fourier
noncomputable section

variable (d : Data) {a b c τ : ℝ}

/-- The point over the translated base, starting at the invariant section. -/
def translated (i : Bool) (c : ℝ) (x : X) (t : ℝ) : X × Plane :=
  (orbit d.v t x, embed (axis i (value d c x + translation d c x t)))

@[simp] theorem translated_zero (i : Bool) (c : ℝ) (x : X) :
    translated d i c x 0 = lift d i c x := by
  simp [translated,lift,translation,translationTerm]

theorem continuous_translated (i : Bool) (hc : 1 < c) (hl : c < d.l) :
    Continuous (fun p : X × ℝ => translated d i c p.1 p.2) :=
  (joint_orbit d.v).prodMk (continuous_embed.comp ((continuous_axis i).comp
    (((continuous_value d hc).comp continuous_fst).add (joint_translation d hc hl))))

theorem translated_bound (i : Bool) (hc : 1 < c) (hl : c < d.l) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t, |t| ≤ R →
      dist (lift d i c x) (translated d i c x t) ≤ C * |t| := by
  let f : X × ℝ → V := fun p => axis i (value d c p.1 + translation d c p.1 p.2)
  have hf : Continuous f := (continuous_axis i).comp
    (((continuous_value d hc).comp continuous_fst).add (joint_translation d hc hl))
  obtain ⟨B,hB,h⟩ := CatModel.compact_patch
    ((isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))).image hf)
  obtain ⟨K,hK,hv⟩ := orbit_bound d.v
  refine ⟨max K (B * (π / (d.l-c))),lt_max_of_lt_left hK,fun x t ht => ?_⟩
  rw [max_mul_of_nonneg _ _ (abs_nonneg t),Prod.dist_eq]
  refine max_le_max ?_ ?_
  · exact (dist_comm _ _).trans_le (hv t x)
  · have ht₀ : (0 : ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr hR,hR⟩
    have h₁ := (h _ ⟨_,⟨(x,0),⟨mem_univ _,ht₀⟩,rfl⟩,rfl⟩
      _ ⟨_,⟨(x,t),⟨mem_univ _,abs_le.mp ht⟩,rfl⟩,rfl⟩).2
    have hz : translation d c x 0 = 0 := by simp [translation,translationTerm]
    simp only [f,coords_embed,dist_axis,hz,add_zero] at h₁
    rw [abs_sub_comm,add_sub_cancel_left] at h₁
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left (translation_bound d hc hl x t)
      (zero_le_one.trans hB))

private theorem translated_inverse (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) (x : X) (t : ℝ) :
    let c := if i then b else a
    (extension d ha hb i).symm (translated d i c x t) =
      translated d i c ((base d.A).symm x) (d.l⁻¹ * t) := by
  apply (extension d ha hb i).injective
  rw [Homeomorph.apply_symm_apply]
  have hp := zero_lt_one.trans d.expanding
  have h (z : ℝ) (hz : 1 < z) (hz' : z < d.l) :
      z * (value d z ((base d.A).symm x) +
        translation d z ((base d.A).symm x) (d.l⁻¹*t)) +
        forcing d.k (orbit d.v (d.l⁻¹*t) ((base d.A).symm x)) =
      value d z x + translation d z x t := by
    have hi := val_invariant d hz ((base d.A).symm x)
    rw [Homeomorph.apply_symm_apply] at hi
    rw [translation_step d hz hz' x t,hi]
    ring
  unfold translated extension
  rw [skew_embed,base_orbit,Homeomorph.apply_symm_apply,mul_inv_cancel_left₀ hp.ne']
  cases i
  · simp [axis,step,h a ha hl]
  · simp [axis,step,h b hb hl]

theorem translated_past (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) (x : X) (t : ℝ) (n : ℕ) :
    let c := if i then b else a
    (extension d ha hb i).symm^[n] (translated d i c x t) =
      translated d i c ((base d.A).symm^[n] x) (d.l⁻¹ ^ n * t) := by
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
      translated_inverse d ha hb i hl,pow_succ',mul_assoc]

/-- Uniform fast contraction in the ambient projective product metric. -/
theorem translated_decay (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) {R : ℝ} (hR : 0 ≤ R) :
    let c := if i then b else a
    let F := extension d ha hb i
    ∃ C : ℝ, 0 < C ∧ ∀ x t, |t| ≤ R → ∀ n : ℕ,
      dist (F.symm^[n] (lift d i c x)) (F.symm^[n] (translated d i c x t)) ≤
        C * |t| * exp (-log d.l * n) := by
  have hc : 1 < (if i then b else a) := by cases i; exact ha; exact hb
  obtain ⟨C,hC,h⟩ := translated_bound d i hc hl hR
  refine ⟨C,hC,fun x t ht n => ?_⟩
  have hp := zero_lt_one.trans d.expanding
  have hi := (inv_pos.mpr hp).le
  have hexp : exp (-log d.l * n) = d.l⁻¹ ^ n := by
    rw [show -log d.l * n = -((n:ℝ) * log d.l) by ring,exp_neg,exp_nat_mul,exp_log hp,inv_pow]
  have ht' : |d.l⁻¹ ^ n * t| ≤ R := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hi n)]
    exact (mul_le_of_le_one_left (abs_nonneg t)
      (pow_le_one₀ hi (inv_le_one_of_one_le₀ d.expanding.le))).trans ht
  rw [← translated_zero,translated_past d ha hb i hl,translated_past d ha hb i hl,
    mul_zero,translated_zero,hexp]
  refine (h _ _ ht').trans_eq ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg hi n)]
  ring

/-- Every base point on this line has a fast lift given by the series. -/
theorem translated_fast (ha : 1 < a) (hb : 1 < b) (i : Bool)
    (hl : (if i then b else a) < d.l) (hτ : τ < log d.l) (x : X) (t : ℝ) :
    let c := if i then b else a
    translated d i c x t ∈ FastLeaf (extension d ha hb i).toEquiv τ (lift d i c x) := by
  obtain ⟨C,hC,h⟩ := translated_decay d ha hb i hl (abs_nonneg t)
  exact ⟨log d.l,hτ,C*|t|,mul_nonneg hC.le (abs_nonneg t),
    Eventually.of_forall (h x t le_rfl)⟩

end
end LedrappierYoung.Fourier
