import PesinBridge.UniformSlope

/-!
# Determinant comparison independent of the chart sequence

This is the parallel-section version of Castro's
`exists_cdet_backwardGraphProjection_ratio_bound` in
`RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableHolonomyJacobianBound`.
We use his summability estimate and the product formula for the
projected derivative. Choosing the smallness threshold before choosing
the dynamics allows different chart sequences at different anchors.
-/

open Set MeasureTheory
open RenormalisationCLT.Pesin.Maldonado
open RenormalisationCLT.Pesin.Maldonado.ChartBA10

namespace SmoothDynamics.Pesin

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {lam : ℝ}

/-- A single upper bound for every depth, anchor and chart system with
the prescribed linear bounds and Hölder exponent. -/
theorem exists_uniform_det_bound (hl : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ (K β γ L : ℝ) (du ds : ℕ),
      0 < K⁻¹ - δ → 0 < β → 0 < γ → 0 ≤ L → ∃ J > (0 : ℝ),
      ∀ (T : M ≃ₜ M) (μ : Measure M) (C : LyapunovCharts T μ lam δ du ds),
      C.K = K → C.α₂ = β → ∀ w ∈ C.reg,
      ∀ (A : Coord du ds →L[ℝ] Coord du ds) (v : Coord du ds) (P : ParallelSections C A v)
        (y₁ y₂ : Coord du ds) (G₁ : P.Sheet w y₁) (G₂ : P.Sheet w y₂),
      ∀ p ∈ P.F.leaf y₁, ∀ q ∈ P.F.leaf y₂, ∀ n : ℕ,
      fderiv ℝ (G₁.g 0) p.2 = fderiv ℝ (G₂.g 0) q.2 →
      (∀ i ≤ n, ‖C.bwd w i p - C.bwd w i q‖ ≤ L * Real.exp (-γ * i)) →
      |cdet (fderiv ℝ (backwardGraphProjection C w G₂.g n) (C.bwd w n q).2)| /
        |cdet (fderiv ℝ (backwardGraphProjection C w G₁.g n) (C.bwd w n p).2)| ≤ J := by
  obtain ⟨ε, hε, hlog⟩ := exists_uniform_log_bound (M := M) hl
  refine ⟨min ε (lam ^ 2), lt_min hε (sq_pos_of_pos hl), ?_⟩
  intro δ hδ K β γ L du ds hm hβ hγ hL
  have hδ' : δ ∈ Ioo 0 ε := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  let k := Real.exp (-lam + Real.sqrt δ)
  have hk : k < 1 := by
    apply Real.exp_lt_one_iff.mpr
    linarith [(Real.sqrt_lt' hl).mpr (hδ.2.trans_le (min_le_right _ _))]
  let D := L ^ β / (1 - Real.exp (-γ * β))
  let H := (ds : ℝ) / (K⁻¹ - δ) * (δ * D + δ * (6 * δ * D / (1 - k)))
  refine ⟨Real.exp H, Real.exp_pos _, ?_⟩
  intro T μ C hK hα w hw A v P y₁ y₂ G₁ G₂ p hp q hq n hs he
  have hC : 0 < C.K⁻¹ - δ := by rwa [hK]
  have hsum : ∑ i ∈ Finset.range n, ‖C.bwd w (i + 1) p - C.bwd w (i + 1) q‖ ^ β ≤ D := by
    refine sum_rpow_le_of_exponential hβ hγ hL n (fun i _ => norm_nonneg _) ?_
    intro i hi
    apply (he (i + 1) hi).trans
    apply mul_le_mul_of_nonneg_left _ hL
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (Nat.le_succ i)) (neg_nonpos.mpr hγ.le))
  have hcomp := hlog δ hδ' T μ du ds C hC w hw A v P y₁ y₂ G₁ G₂ p hp q hq n
  dsimp only at hcomp
  rw [hs, sub_self, norm_zero, zero_add, abs_sub_comm, hK, hα] at hcomp
  have hn₁ := (log_abs_cdet_backwardGraphProjection_eq_sum C hw hδ.1.le hC
    G₁.smooth G₁.slope G₁.eq p hp n).1
  have hn₂ := (log_abs_cdet_backwardGraphProjection_eq_sum C hw hδ.1.le hC
    G₂.smooth G₂.slope G₂.eq q hq n).1
  apply abs_cdet_div_le_exp_of_abs_log_sub_le hn₂ hn₁
  have hd := hδ.1.le
  refine hcomp.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg ds) hm.le))
  refine add_le_add (mul_le_mul_of_nonneg_left hsum hd) (mul_le_mul_of_nonneg_left ?_ hd)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hd)) (sub_nonneg.mpr hk.le)

end SmoothDynamics.Pesin
