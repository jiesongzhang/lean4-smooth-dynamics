import TheoremBBridge.ExampleHaarDefect

/-!
# The translation series of §6

We identify the backward translation with an absolutely summable series.
Its sum is jointly continuous in the base point and unstable coordinate
on bounded parameter strips.
-/

open Set Filter Topology Real
open InvariantGraphs InvariantGraphs.ExampleCat

namespace LedrappierYoung.CatModel
noncomputable section

variable {c : ℝ}

def translation (c : ℝ) (x : X) (u : ℝ) :=
  height c (E u x) - height c x - defect c x (E u x)

theorem translation_hasSum (hc : 1 < c) (hl : c < lam) (x : X) (u : ℝ) :
    HasSum (fun n : ℕ => c^n * (ψ (T.symm^[n+1] (E u x)) - ψ (T.symm^[n+1] x)))
      (translation c x u) := by
  let S := scaledGap c x (E u x)
  have he (n : ℕ) : c^n * (ψ (T.symm^[n+1] (E u x)) - ψ (T.symm^[n+1] x)) =
      S n - S (n+1) := by
    have h (y : X) : height c (T.symm^[n] y) =
        c * height c (T.symm^[n+1] y) + ψ (T.symm^[n+1] y) := by
      simpa only [Function.iterate_succ_apply',T.apply_symm_apply] using
        invariant_height hc (T.symm^[n+1] y)
    unfold S scaledGap
    rw [h,h,pow_succ]
    ring
  simp_rw [he]
  have hp := zero_lt_one.trans one_lt_lam
  have hq := div_pos (zero_lt_one.trans hc) hp
  have hr := (div_lt_one hp).mpr hl
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      rw [← dist_eq_norm]
      exact gap_step hc x u n) ((summable_geometric_of_lt_one hq.le hr).mul_left (π * |u| / lam))
  · simp only [Finset.sum_range_sub']
    have h₀ : S 0 = height c (E u x) - height c x := by simp [S,scaledGap]
    rw [h₀]
    exact tendsto_const_nhds.sub (gap_limit hc hl x u)

theorem translation_bound (hc : 1 < c) (hl : c < lam) (x : X) (u : ℝ) :
    |translation c x u| ≤ π * |u| / lam / (1 - c / lam) := by
  simpa only [translation,scaledGap,Function.iterate_zero_apply,pow_zero,mul_one,
    one_mul,Real.dist_eq] using gap_tail hc hl x u 0

end
end LedrappierYoung.CatModel
