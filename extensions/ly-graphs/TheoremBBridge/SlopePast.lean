import TheoremBBridge.SlopeTracking
import TheoremBBridge.SpectrumVolumePure

/-!
# Backward expansion on a full set of orbits

The threshold for the intrinsic leaf may be higher than the uniform
expansion rate. Birkhoff gives a point-dependent bound for the fast
line and an increasing family of uniform blocks for the center.
-/

open MeasureTheory Filter Set ErgodicTheory SmoothDynamics.GrowthTransport

namespace LedrappierYoung.StrongArc

variable {X : Type} {v : X → ℝ}

theorem pastProduct_pos (f : X ≃ X) (hv : ∀ z, 0 < v z) (n : ℕ) (x : X) :
    0 < pastProduct f v n x := by
  induction n generalizing x with
  | zero => exact one_pos
  | succ n ih => exact mul_pos (ih _) (hv _)

theorem pastProduct_log (f : X ≃ X) (hv : ∀ z, 0 < v z) (n : ℕ) (x : X) :
    Real.log (pastProduct f v n x) = birkhoffSum f.symm
      ((fun y => Real.log (v y)) ∘ f.symm) n x := by
  induction n generalizing x with
  | zero => simp [pastProduct]
  | succ n ih =>
    rw [pastProduct, Real.log_mul (pastProduct_pos f hv n _).ne' (hv _).ne', ih,
      birkhoffSum_succ_apply', add_comm]
    rfl

/-- Points at which even short backward segments satisfy a common lower bound. -/
def centerBlock (f : X ≃ X) (v : X → ℝ) (c : ℝ) (k : ℕ) : Set X :=
  {x | ∀ n : ℕ, 1 ≤ (k : ℝ) * Real.exp (-(c / 2)) ^ n * pastProduct f v n x}

theorem centerBlock_mono (f : X ≃ X) (hv : ∀ z, 0 < v z) (c : ℝ) :
    Monotone (centerBlock f v c) := by
  intro i j hij x hx n
  exact (hx n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)) (pastProduct_pos f hv n x).le)

theorem isClosed_centerBlock [TopologicalSpace X] (f : X ≃ₜ X) (hv : Continuous v)
    (c : ℝ) (k : ℕ) : IsClosed (centerBlock f.toEquiv v c k) := by
  have h (n : ℕ) : Continuous (pastProduct f.toEquiv v n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact (ih.comp f.symm.continuous).mul (hv.comp f.symm.continuous)
  simp only [centerBlock, Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_le continuous_const (continuous_const.mul (h n))

noncomputable def BackwardBlock.of_subset {f : X ≃ X} {c : ℝ} {k : ℕ} {G : Set X}
    (hc : 0 < c) (hk : 1 ≤ k) (hG : G ⊆ centerBlock f v c k) :
    BackwardBlock f v G :=
  ⟨k, Real.exp (-(c / 2)), by exact_mod_cast hk, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), fun _ hy => hG hy⟩

theorem mem_centerBlock_of_rate {f : X ≃ X} {x : X} {c : ℝ}
    (hv : ∀ z, 0 < v z) (hc : 0 < c)
    (hr : HasRate (fun n => pastProduct f v n x) c) :
    ∃ k : ℕ, x ∈ centerBlock f v c k := by
  obtain ⟨C, _, hC⟩ := ((hasRate_const (one_pos : (0 : ℝ) < 1)).div hr).exp_bound
    (show 0 - c < -(c / 2) by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k, fun n => (div_le_iff₀ (pastProduct_pos f hv n x)).mp ?_⟩
  rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
  exact (hC n).trans (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem ae_pastProduct_rate (f : X ≃ᵐ X) (he : Ergodic f μ) (hv : ∀ z, 0 < v z)
    (hint : Integrable (fun y => Real.log (v y)) μ) :
    ∀ᵐ x ∂μ, HasRate (fun n => pastProduct f.toEquiv v n x)
      (∫ y, Real.log (v y) ∂μ) := by
  have hi := he.toMeasurePreserving.symm f
  have hb := tendsto_birkhoffAverage_ae_integral (Ergodic.symm (e := f) he)
    (hi.integrable_comp_of_integrable hint)
  rw [← hi.integral_comp f.symm.measurableEmbedding]
  filter_upwards [hb] with x hx
  refine ⟨.of_forall fun n => pastProduct_pos _ hv n _, hx.congr' (.of_forall fun n => ?_)⟩
  dsimp only
  rw [pastProduct_log _ hv, birkhoffAverage, smul_eq_mul]
  rfl

end LedrappierYoung.StrongArc
