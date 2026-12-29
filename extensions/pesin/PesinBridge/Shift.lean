import RenormalisationCLT.Pesin.Charts.LinearData

/-!
# Adapted Lyapunov frames at a spectral gap

Subtract σ from the spectrum of the *linear* cocycle by scalar multiplication.
The same frames diagonalize the original cocycle into two blocks. Their rates
are a - ε and σ + ε, so the slower block may also be expanding.
-/

open Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
open RenormalisationCLT.PesinCharts

noncomputable section
namespace SmoothDynamics.Pesin

variable {X : Type*} {d : ℕ}

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Shift every Lyapunov exponent down by σ. -/
def shift (A : X → Mat d) (σ : ℝ) (x : X) : Mat d := Real.exp (-σ) • A x

theorem shift_det_ne_zero {A : X → Mat d} (hA : ∀ x, (A x).det ≠ 0)
    (σ : ℝ) (x : X) : (shift A σ x).det ≠ 0 := by
  rw [shift, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') (hA x)

theorem shift_inverse {A : X → Mat d} (hA : ∀ x, (A x).det ≠ 0)
    (σ : ℝ) (x : X) : (shift A σ x)⁻¹ = Real.exp σ • (A x)⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [shift, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul, Matrix.nonsing_inv_mul _ (Ne.isUnit (hA x))]

private theorem act_scaled (c : ℝ) (L : Mat d) (v : Vec d) :
    act (c • L) v = c • act L v := by
  simp only [act, map_smul, smul_apply]

variable [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X} {A : X → Mat d}

private theorem measurable_scale (hA : Measurable A) (c : ℝ) :
    Measurable (fun x => c • A x) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  exact measurable_const.mul ((ErgodicTheory.measurable_matrix_entry i j).comp hA)

theorem measurable_shift (hA : Measurable A) (σ : ℝ) : Measurable (shift A σ) :=
  measurable_scale hA _

private theorem scale_integrable [IsFiniteMeasure μ] (hA : Measurable A)
    (h : ErgodicTheory.IntegrableLogNorm A μ) (c : ℝ) :
    ErgodicTheory.IntegrableLogNorm (fun x => c • A x) μ := by
  unfold ErgodicTheory.IntegrableLogNorm at *
  refine ((integrable_const (Real.posLog ‖c‖)).add h).mono'
    (Real.continuous_posLog.measurable.comp
      (ErgodicTheory.measurable_l2_opNorm.comp (measurable_scale hA c))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg, norm_smul]
  exact Real.posLog_mul

theorem shift_integrable [IsFiniteMeasure μ] (hAm : Measurable A)
    (hA : ∀ x, (A x).det ≠ 0) (hint : ErgodicTheory.IntegrableLogNorm A μ)
    (hinv : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ) (σ : ℝ) :
    ErgodicTheory.IntegrableLogNorm (shift A σ) μ ∧
      ErgodicTheory.IntegrableLogNorm (fun x => (shift A σ x)⁻¹) μ := by
  refine ⟨scale_integrable hAm hint _, ?_⟩
  simp only [shift_inverse hA]
  exact scale_integrable (ErgodicTheory.measurable_inv_matrix.comp hAm) hinv _

theorem shift_fwdIt (A : X → Mat d) (T : X ≃ᵐ X) (σ : ℝ) (n : ℕ) (x : X) :
    fwdIt (shift A σ) T n x = Real.exp (-(σ * n)) • fwdIt A T n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [fwdIt_succ, ih, fwdIt_succ, shift, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Real.exp_add, Nat.cast_succ, mul_add, mul_one, neg_add]

/-- Forward logarithmic growth of a vector for the matrix cocycle. -/
def HasForwardRate (A : X → Mat d) (T : X ≃ᵐ X) (x : X) (v : Vec d) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖) atTop (𝓝 c)

theorem shift_rate_iff (hA : ∀ x, (A x).det ≠ 0) {x : X} {v : Vec d} (hv : v ≠ 0)
    (σ c : ℝ) : HasForwardRate (shift A σ) T x v (c - σ) ↔ HasForwardRate A T x v c := by
  let f (n : ℕ) := (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A T n x) v‖
  let g (n : ℕ) := (n : ℝ)⁻¹ * Real.log ‖act (fwdIt (shift A σ) T n x) v‖
  have he : g =ᶠ[atTop] fun n => f n - σ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hnv : act (fwdIt A T n x) v ≠ 0 := by
      intro hh
      have hd : (fwdIt A T n x).det ≠ 0 := ErgodicTheory.det_cocycle_ne_zero hA n x
      exact hv (by rw [← act_inv_act hd v, hh, act_zero])
    dsimp only [g, f]
    rw [shift_fwdIt, act_scaled, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hnv), Real.log_exp]
    field_simp
    ring
  change Tendsto g atTop (𝓝 (c - σ)) ↔ Tendsto f atTop (𝓝 c)
  constructor
  · intro h
    simpa using (h.congr' he).add_const σ
  · intro h
    exact (h.sub_const σ).congr' he.symm

/-- The first exponent strictly above σ is a. No condition on exponents below σ. -/
def FirstAbove (T : X ≃ᵐ X) (μ : Measure X) (A : X → Mat d) (σ a : ℝ) : Prop :=
  σ < a ∧ ∀ᵐ x ∂μ, (∃ v : Vec d, v ≠ 0 ∧ HasForwardRate A T x v a) ∧
    ∀ (v : Vec d) (c : ℝ), v ≠ 0 → σ < c → HasForwardRate A T x v c → a ≤ c

/-- The original one-step map in adapted coordinates. The frame, projection,
invariant regular set and tempered comparison bounds are retained in data. -/
structure GapLinearData (T : X ≃ᵐ X) (μ : Measure X) (A : X → Mat d)
    (σ a ε : ℝ) (du ds : ℕ) where
  data : LyapunovLinearData T μ (shift A σ) (a - σ) ε du ds
  projection_comm : ∀ x ∈ data.reg, A x * data.projection x = data.projection (T x) * A x
  step : data.reg → (Vec du × Vec ds) ≃L[ℝ] (Vec du × Vec ds)
  step_eq : ∀ (x : data.reg) z,
    data.frame ⟨T x, (data.apply_mem_reg_iff x).2 x.property⟩ (step x z) =
      act (A x) (data.frame x z)
  step_expand : ∀ (x : data.reg) (u : Vec du),
    (step x (u, 0)).2 = 0 ∧ Real.exp (a - ε) * ‖u‖ ≤ ‖(step x (u, 0)).1‖
  step_slow : ∀ (x : data.reg) (s : Vec ds),
    (step x (0, s)).1 = 0 ∧ ‖(step x (0, s)).2‖ ≤ Real.exp (σ + ε) * ‖s‖

def unshift {σ a ε : ℝ} {du ds : ℕ}
    (D : LyapunovLinearData T μ (shift A σ) (a - σ) ε du ds) :
    GapLinearData T μ A σ a ε du ds where
  data := D
  projection_comm := by
    intro x hx
    have h := D.projection_comm x hx
    rw [shift, smul_mul_assoc, mul_smul_comm] at h
    exact (smul_right_injective _ (Real.exp_pos (-σ)).ne') h
  step := fun x => (D.step x).trans
    (LinearEquiv.smulOfNeZero ℝ (Vec du × Vec ds) (Real.exp σ) (Real.exp_pos σ).ne').toContinuousLinearEquiv
  step_eq := by
    intro x z
    change D.frame _ (Real.exp σ • (D.step x z)) = _
    rw [map_smul, D.step_eq, shift, act_scaled, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  step_expand := by
    intro x u
    obtain ⟨h0, hu⟩ := D.step_expand x u
    change Real.exp σ • (D.step x (u, 0)).2 = 0 ∧
      Real.exp (a - ε) * ‖u‖ ≤ ‖Real.exp σ • (D.step x (u, 0)).1‖
    refine ⟨by rw [h0, smul_zero], ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_left hu (Real.exp_pos σ).le
    rw [← mul_assoc, ← Real.exp_add, show σ + (a - σ - ε) = a - ε by ring] at h
    exact h
  step_slow := by
    intro x s
    obtain ⟨h0, hs⟩ := D.step_contract x s
    change Real.exp σ • (D.step x (0, s)).1 = 0 ∧
      ‖Real.exp σ • (D.step x (0, s)).2‖ ≤ Real.exp (σ + ε) * ‖s‖
    refine ⟨by rw [h0, smul_zero], ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (Real.exp_pos σ).le

/-- Adapted coordinates for any gap, including two positive expansion rates. -/
theorem exists_gap_linearData [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (A : X → Mat d) (hAm : Measurable A)
    (hA : ∀ x, (A x).det ≠ 0) (hint : ErgodicTheory.IntegrableLogNorm A μ)
    (hinv : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ)
    {σ a : ℝ} (hgap : FirstAbove T μ A σ a) :
    ∃ du ds : ℕ, 0 < du ∧ du + ds = d ∧ ∀ ε > 0,
      Nonempty (GapLinearData T μ A σ a ε du ds) := by
  obtain ⟨hlt, hs⟩ := hgap
  obtain ⟨h₁, h₂⟩ := shift_integrable hAm hA hint hinv σ
  have hspec : ∀ᵐ x ∂μ,
      (∃ v : Vec d, HasForwardRate (shift A σ) T x v (a - σ)) ∧
      ∀ (v : Vec d) (c : ℝ), 0 < c → HasForwardRate (shift A σ) T x v c → a - σ ≤ c := by
    filter_upwards [hs] with x hx
    obtain ⟨⟨v, hv, hva⟩, hmin⟩ := hx
    refine ⟨⟨v, (shift_rate_iff hA hv σ a).mpr hva⟩, ?_⟩
    intro w c hc hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      have hz : HasForwardRate (shift A σ) T x 0 0 := by
        simp [HasForwardRate]
      exact hc.ne (tendsto_nhds_unique hz hw)
    have hws : HasForwardRate A T x w (c + σ) := by
      apply (shift_rate_iff hA hw0 σ (c + σ)).mp
      rwa [add_sub_cancel_right]
    exact sub_le_iff_le_add.mpr (hmin w (c + σ) hw0 (by linarith) hws)
  obtain ⟨du, ds, hdu, hd, hD⟩ := exists_lyapunov_linearData hT (shift A σ)
    (measurable_shift hAm σ) (shift_det_ne_zero hA σ) h₁ h₂ (sub_pos.mpr hlt) hspec
  refine ⟨du, ds, hdu, hd, fun ε hε => ?_⟩
  obtain ⟨D⟩ := hD ε hε
  exact ⟨unshift D⟩

end SmoothDynamics.Pesin
