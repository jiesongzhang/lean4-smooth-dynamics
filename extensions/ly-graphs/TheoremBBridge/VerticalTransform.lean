import TheoremBBridge.VerticalGerms

/-!
# Dual coordinates on a local sheet

The two tangent directions obey complementary cones. Their images under
the two coordinate functionals span the plane, so the inverse function
theorem supplies a local graph.
-/

open Filter Set Metric
open scoped Topology ContDiff

namespace LedrappierYoung.Vertical

noncomputable section

namespace SheetCoordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z : V →L[ℝ] ℝ} {γ : ℝ → V} {g : ℝ → ℝ} {s r R k : ℝ}


local notation "P" => ℝ × ℝ
variable {u : V →L[ℝ] ℝ} {B : (ℝ × ℝ) →L[ℝ] V}

theorem onto {v w : V}
    (hv : v ∈ Set.range B) (hw : w ∈ Set.range B)
    (hz : z v ≠ 0) (hu : u w ≠ 0)
    (h₁ : |u v| ≤ |z v| / 3) (h₂ : |z w| ≤ |u w| / 3) :
    Function.Surjective ((z.prod u).comp B) := by
  have hn : z v * u w - z w * u v ≠ 0 := by
    have h := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    intro hbad
    have he := congrArg abs (sub_eq_zero.mp hbad)
    rw [abs_mul, abs_mul] at he
    nlinarith [mul_pos (abs_pos.mpr hz) (abs_pos.mpr hu)]
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  rintro ⟨x,y⟩
  let c := (x * u w - y * z w) / (z v * u w - z w * u v)
  let d := (y * z v - x * u v) / (z v * u w - z w * u v)
  refine ⟨c • a + d • b,?_⟩
  rw [ContinuousLinearMap.comp_apply,map_add,map_smul,map_smul,ha,hb]
  apply Prod.ext
  · change z (c • v + d • w) = x
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold c d
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hn]
    ring
  · change u (c • v + d • w) = y
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold c d
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hn]
    ring

def coord (z u : V →L[ℝ] ℝ) (G : (ℝ × ℝ) → V) (p : ℝ × ℝ) : ℝ × ℝ :=
  (z (G p - G 0), u (G p - G 0))

theorem inverse {G : (ℝ × ℝ) → V} (hg : ContDiffAt ℝ 1 G 0)
    (h : Function.Surjective ((z.prod u).comp (fderiv ℝ G 0))) :
    ∃ σ : (ℝ × ℝ) → (ℝ × ℝ), σ 0 = 0 ∧ ContDiffAt ℝ 1 σ 0 ∧
      (∀ᶠ p in 𝓝 (0:P), σ (coord z u G p) = p) ∧
      ∀ᶠ p in 𝓝 (0:P), coord z u G (σ p) = p := by
  let A := (z.prod u).comp (fderiv ℝ G 0)
  have hi : Function.Injective A.toLinearMap := LinearMap.injective_iff_surjective.mpr h
  let E := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,h⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (coord z u G) E.toContinuousLinearMap 0 :=
    (z.prod u).hasFDerivAt.comp 0 ((hg.differentiableAt one_ne_zero).hasFDerivAt.sub_const (G 0))
  have hc : ContDiffAt ℝ 1 (coord z u G) 0 :=
    (z.prod u).contDiff.contDiffAt.comp _ (hg.sub contDiffAt_const)
  have h0 : coord z u G 0 = 0 := by simp [coord]
  have h₁ := hc.localInverse_apply_image hd one_ne_zero
  have h₂ := hc.to_localInverse hd one_ne_zero
  have h₃ := (hc.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse
  rw [h0] at h₁ h₂ h₃
  exact ⟨_,h₁,h₂,(hc.hasStrictFDerivAt hd one_ne_zero).eventually_left_inverse,h₃⟩

end SheetCoordinates
end
end LedrappierYoung.Vertical
