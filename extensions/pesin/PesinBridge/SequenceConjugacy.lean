import PesinBridge.SequencePast
import PesinBridge.SequenceZoom
import PesinBridge.SequenceCharts

/-!
# Backward iterates in the rescaled charts

The chart product agrees with the actual past of the extended sequence
up to a scalar depending only on the time. Thus the tracking exponent
loses exactly the spectral shift, with no loss in the leading constant.
-/

open RenormalisationCLT.Pesin.Maldonado

namespace SmoothDynamics.Pesin.GapSequence

variable {du ds : ℕ} {a b K δ σ lam : ℝ} (S : GapSequence du ds a b K δ)

/-- The past of the sequence is the fiber component of the skew product. -/
theorem shift_symm_iterate_past (n : ℕ) (p : Coord du ds) :
    S.shift.symm^[n] (0, p) = (-(n : ℤ), S.past p n) := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change (-(n : ℤ) - 1, (S.F (-(n : ℤ) - 1)).symm (S.past p n)) = _
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega]
    rfl

/-- The backward chart product at the marked origin is the given recursion. -/
theorem charts_bwd (ha : lam ≤ a) (hb : b ≤ 0) (n : ℕ) (p : Coord du ds) :
    (S.charts ha hb).bwd (0, 0) n p = S.past p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [LyapunovCharts.bwd, Function.comp_apply, ih, S.shift_symm_iterate_zero, zero_sub]
    rfl

theorem zoom_past (hσ : 0 ≤ σ) (n : ℕ) (p : Coord du ds) :
    (S.zoom hσ).past p n = Real.exp (σ * n) • S.past p n := by
  induction n with
  | zero => simp [past]
  | succ n ih =>
    rw [past, ih, zoom_past_symm_scaled, Nat.cast_succ (R := ℝ)]
    rfl

theorem zoom_bwd (hσ : 0 ≤ σ) (ha : lam ≤ a - σ) (hb : b - σ ≤ 0) (n : ℕ)
    (p : Coord du ds) :
    ((S.zoom hσ).charts ha hb).bwd (0, 0) n p = Real.exp (σ * n) • S.past p n := by
  rw [charts_bwd, zoom_past]

theorem zoom_tracks (hσ : 0 ≤ σ) (ha : lam ≤ a - σ) (hb : b - σ ≤ 0)
    {n : ℕ} {t D : ℝ} {p q : Coord du ds} (h : S.Tracks t D n p q) :
    ∀ i ≤ n, ‖((S.zoom hσ).charts ha hb).bwd (0, 0) i p -
      ((S.zoom hσ).charts ha hb).bwd (0, 0) i q‖ ≤ D * Real.exp (-(t - σ) * i) := by
  intro i hi
  rw [zoom_bwd, zoom_bwd, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (h i hi) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, show σ * (i : ℝ) + -t * i = -(t - σ) * i by ring]

/-- The finite tracking condition is exactly preserved under the shifted
exponent. This also transfers comparison points back to the original scale. -/
theorem zoom_tracks_iff (hσ : 0 ≤ σ) (ha : lam ≤ a - σ) (hb : b - σ ≤ 0)
    {n : ℕ} {t D : ℝ} {p q : Coord du ds} :
    S.Tracks t D n p q ↔
      ∀ i ≤ n, ‖((S.zoom hσ).charts ha hb).bwd (0, 0) i p -
        ((S.zoom hσ).charts ha hb).bwd (0, 0) i q‖ ≤ D * Real.exp (-(t - σ) * i) := by
  refine ⟨S.zoom_tracks hσ ha hb, fun h i hi => ?_⟩
  have hs := h i hi
  rw [zoom_bwd, zoom_bwd, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    show -(t - σ) * (i : ℝ) = σ * i + -t * i by ring, Real.exp_add, mul_left_comm] at hs
  exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp hs

end SmoothDynamics.Pesin.GapSequence
