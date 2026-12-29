import TheoremBBridge.ExampleHaarLeaf
import PesinBridge.ExampleSeparation

/-!
# A measurable test for fast tracking on the scalar graph

Multiply the height difference at time -n by the vertical multiplier
to the power n. Along a common expanding line these quantities converge.
The successive differences are bounded by a geometric series with
ratio c / λ. The limit is additive when the reference point changes.
-/

open Filter Real Set MeasureTheory
open scoped Topology

namespace InvariantGraphs.ExampleCat
noncomputable section

variable {c : ℝ} {x y z : X}

def scaledGap (c : ℝ) (x y : X) (n : ℕ) :=
  c ^ n * (height c (T.symm^[n] y) - height c (T.symm^[n] x))

/-- The limsup gives a total measurable function. On expanding lines
it is the ordinary limit of the rescaled height differences. -/
def defect (c : ℝ) (x y : X) := limsup (scaledGap c x y) atTop

theorem continuous_scaledGap (hc : 1 < c) (n : ℕ) :
    Continuous (fun p : X × X => scaledGap c p.1 p.2 n) := by
  have h := (continuous_height hc).comp (continuous_T_symm.iterate n)
  exact continuous_const.mul ((h.comp continuous_snd).sub (h.comp continuous_fst))

theorem measurable_defect (hc : 1 < c) :
    Measurable (fun p : X × X => defect c p.1 p.2) :=
  Measurable.limsup (f := fun n (p : X × X) => scaledGap c p.1 p.2 n)
    (fun n => (continuous_scaledGap hc n).measurable)

theorem gap_step (hc : 1 < c) (x : X) (u : ℝ) (n : ℕ) :
    dist (scaledGap c x (E u x) n) (scaledGap c x (E u x) (n+1)) ≤
      (π * |u| / lam) * (c / lam)^n := by
  have hl : 0 < lam := zero_lt_one.trans one_lt_lam
  have h (y : X) : height c (T.symm^[n] y) =
      c * height c (T.symm^[n+1] y) + ψ (T.symm^[n+1] y) := by
    simpa only [Function.iterate_succ_apply',T.apply_symm_apply] using
      invariant_height hc (T.symm^[n+1] y)
  have he : scaledGap c x (E u x) n - scaledGap c x (E u x) (n+1) =
      c^n * (ψ (T.symm^[n+1] (E u x)) - ψ (T.symm^[n+1] x)) := by
    unfold scaledGap
    rw [h,h,pow_succ]
    ring
  rw [Real.dist_eq,he,inverse_iterate_action hl T_E,abs_mul,
    abs_of_pos (pow_pos (zero_lt_one.trans hc) n)]
  refine (mul_le_mul_of_nonneg_left (lip _ _) (pow_pos (zero_lt_one.trans hc) n).le).trans_eq ?_
  rw [abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hl) (n+1)),pow_succ,div_pow,inv_pow]
  ring

theorem gap_limit (hc : 1 < c) (hl : c < lam) (x : X) (u : ℝ) :
    Tendsto (scaledGap c x (E u x)) atTop (𝓝 (defect c x (E u x))) := by
  have hr : c / lam < 1 := (div_lt_one (zero_lt_one.trans one_lt_lam)).mpr hl
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hr (gap_step hc x u))
  rw [defect,hL.limsup_eq]
  exact hL

theorem gap_tail (hc : 1 < c) (hl : c < lam) (x : X) (u : ℝ) (n : ℕ) :
    dist (scaledGap c x (E u x) n) (defect c x (E u x)) ≤
      (π * |u| / lam) * (c / lam) ^ n / (1 - c / lam) :=
  dist_le_of_le_geometric_of_tendsto _ _
    ((div_lt_one (zero_lt_one.trans one_lt_lam)).mpr hl)
    (gap_step hc x u) (gap_limit hc hl x u) n

theorem defect_error (hc : 1 < c) (hl : c < lam) (x : X) (u : ℝ) (n : ℕ) :
    |height c (T.symm^[n] (E u x)) - height c (T.symm^[n] x) - c⁻¹ ^ n * defect c x (E u x)| ≤
      (π * |u| / lam / (1 - c / lam)) * exp (-log lam * n) := by
  have hp := zero_lt_one.trans hc
  have hla := zero_lt_one.trans one_lt_lam
  have ht := mul_le_mul_of_nonneg_left (gap_tail hc hl x u n) (pow_pos (inv_pos.mpr hp) n).le
  rw [Real.dist_eq, ← abs_of_pos (pow_pos (inv_pos.mpr hp) n), ← abs_mul,
    mul_sub,scaledGap,← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_pos hp n).ne',one_mul] at ht
  rw [inv_pow]
  refine ht.trans_eq ?_
  rw [show -log lam * n = -((n:ℝ) * log lam) by ring, exp_neg, exp_nat_mul, exp_log hla,
    abs_of_pos (inv_pos.mpr (pow_pos hp n)), div_pow]
  field_simp

theorem defect_sub (hc : 1 < c) (hl : c < lam)
    (hx : ∃ u, E u z = x) (hy : ∃ u, E u z = y) :
    defect c z y - defect c z x = defect c x y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  apply Eq.symm
  apply Tendsto.limsup_eq
  refine ((gap_limit hc hl z v).sub (gap_limit hc hl z u)).congr fun n => ?_
  unfold scaledGap
  ring

end
end InvariantGraphs.ExampleCat
