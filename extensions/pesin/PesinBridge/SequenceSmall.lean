import PesinBridge.GapSequence

/-!
# Small errors for normalized charts and shrinking patches

The error before normalization can be chosen uniformly once the spectral
gap, the linear bounds and the target contraction rate are fixed.
-/

open Filter Topology Set

namespace SmoothDynamics.Pesin

/-- Absorb the rescaling factor in the original error tolerance. The
last inequality follows from strict slack in a continuous inequality
at zero, without having to take the limit of a quotient. -/
theorem exists_small_chart_error {lam K γ σ δ₀ : ℝ}
    (hl : 0 < lam) (hK : 1 ≤ K) (hγ : 0 < γ) (hσ : 0 ≤ σ) (hδ₀ : 0 < δ₀) :
    ∃ d > (0 : ℝ), ∀ δ ∈ Set.Ioo 0 d, let e := Real.exp σ * δ
      e ∈ Set.Ioo 0 δ₀ ∧ 0 < (Real.exp σ * K)⁻¹ - e ∧ 2 * e < γ ∧
        2 * e / (1 - Real.exp (-lam + Real.sqrt e)) + 1 / 2 ≤ 1 := by
  have hE := zero_lt_one.trans_le (Real.one_le_exp hσ)
  have hi := inv_pos.mpr (mul_pos hE (zero_lt_one.trans_le hK))
  let e : ℝ → ℝ := fun δ => Real.exp σ * δ
  have he : Tendsto e (𝓝 0) (𝓝 0) := by
    have hc : Continuous e := by unfold e; fun_prop
    simpa only [e, mul_zero] using (hc.tendsto 0)
  let g : ℝ → ℝ := fun u => 4 * u + Real.exp (-lam + Real.sqrt u)
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : g 0 < 1 := by
    simpa [g] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ),
      e δ < δ₀ ∧ e δ < (Real.exp σ * K)⁻¹ ∧ e δ < γ / 2 ∧ g (e δ) < 1 :=
    (he.eventually_lt_const hδ₀).and ((he.eventually_lt_const hi).and
      ((he.eventually_lt_const (half_pos hγ)).and
        (((hg.tendsto 0).comp he).eventually_lt_const hg0)))
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨d, hd, fun δ hδ => ?_⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hd' (y := δ) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ.1] using hδ.2)
  have hp : 0 < e δ := mul_pos hE hδ.1
  refine ⟨⟨hp, h₀⟩, sub_pos.mpr h₁, ?_, ?_⟩
  · change 2 * e δ < γ
    linarith
  · unfold g at h₃
    change 2 * e δ / (1 - Real.exp (-lam + Real.sqrt (e δ))) + 1 / 2 ≤ 1
    have hden : 0 < 1 - Real.exp (-lam + Real.sqrt (e δ)) := by linarith
    rw [← le_sub_iff_add_le, div_le_iff₀ hden]
    linarith

/-- The horizontal contraction beats the growth of the transverse
coordinate maps when the expansion error is below half the gap. -/
theorem tendsto_patch_error {δ γ : ℝ} (hδ : 0 < δ) (hγ : 2 * δ < γ) (D : ℝ) :
    Tendsto (fun n : ℕ => 2 * (Real.exp δ + δ)^n * (D * Real.exp (-γ * n)))
      atTop (𝓝 0) := by
  have hf : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
    rw [two_mul, Real.exp_add]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (Real.exp_pos δ).le
    nlinarith [Real.one_le_exp hδ.le]
  have hr : (Real.exp δ + δ) * Real.exp (-γ) < 1 := by
    refine (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_lt ?_
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul (2 * D)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) (-γ)]
  ring

end SmoothDynamics.Pesin
