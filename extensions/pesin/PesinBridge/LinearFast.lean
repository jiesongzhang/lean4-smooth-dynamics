import PesinBridge.Shift
import RenormalisationCLT.Pesin.Charts.AmbientOrbitBounds

/-!
# Backward characterization of the fast linear space

Undo the spectral shift in the ambient estimates of PesinCharts. This
identifies the horizontal range of each regular frame using only the
original matrix cocycle, even if the complementary block expands.
-/

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
open RenormalisationCLT.PesinCharts

namespace SmoothDynamics.Pesin

variable {X : Type*} [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X}
  {d du ds : ℕ} {σ a ε : ℝ} {A : X → Matrix (Fin d) (Fin d) ℝ}

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The backward cocycle picks up the reciprocal scalar of the forward shift. -/
theorem shift_bwdIt (hA : ∀ x, (A x).det ≠ 0) (T : X ≃ᵐ X) (σ : ℝ) (n : ℕ) (x : X) :
    bwdIt (shift A σ) T n x = Real.exp (σ * n) • bwdIt A T n x := by
  change (fwdIt (shift A σ) T n ((⇑T.symm)^[n] x))⁻¹ =
    Real.exp (σ * n) • (fwdIt A T n ((⇑T.symm)^[n] x))⁻¹
  rw [shift_fwdIt]
  exact shift_inverse (A := fwdIt A T n) (ErgodicTheory.det_cocycle_ne_zero hA n) (σ * n) _

omit [MeasurableSpace X] in
private theorem iterate_K {K : X → ℝ} {f : X → X}
    (h : ∀ x, K (f x) ≤ Real.exp ε * K x) (x : X) (n : ℕ) :
    K (f^[n] x) ≤ K x * Real.exp (ε * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add, mul_one, Real.exp_add]
    exact (h _).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by ring))

namespace GapLinearData

variable (D : GapLinearData T μ A σ a ε du ds)

/-- Horizontal vectors are precisely the fixed vectors of the projection. -/
theorem frame_fast_iff_projection (x : D.data.reg) (v : Vec d) :
    (∃ u, D.data.frame x (u, 0) = v) ↔ act (D.data.projection x) v = v := by
  constructor
  · rintro ⟨u, rfl⟩
    exact D.data.frame_eq_of_unstable x u
  · intro hp
    obtain ⟨⟨u, s⟩, hv⟩ := (D.data.frame x).surjective v
    refine ⟨u, Eq.trans ?_ hp⟩
    rw [← hv, show (u, s) = (u, 0) - (0, -s) by simp, map_sub, act_sub,
      D.data.frame_eq_of_unstable, D.data.frame_zero_of_cs, sub_zero]

/-- Two quantitative bounds on the original backward cocycle. The second
ε in the complementary estimate accounts for variation of the comparison
constant along the backward orbit. -/
theorem backward_bounds (hA : ∀ x, (A x).det ≠ 0) (x : D.data.reg) (v : Vec d) (n : ℕ) :
    ‖v - act (D.data.projection x) v‖ ≤
      Real.sqrt 2 * D.data.K x * Real.exp ((σ + 2 * ε) * n) * ‖act (bwdIt A T n x) v‖ ∧
    (act (D.data.projection x) v = v → ‖act (bwdIt A T n x) v‖ ≤
      Real.sqrt 2 * D.data.K x * ‖v‖ * Real.exp (-(a - ε) * n)) := by
  have hf : MapsTo T D.data.reg D.data.reg := fun y => (D.data.apply_mem_reg_iff y).2
  have hb : MapsTo T.symm D.data.reg D.data.reg := by
    intro y hy
    exact (D.data.apply_mem_reg_iff _).1 (by simpa using hy)
  have he := (ambient_orbit_bounds hf hb (shift_det_ne_zero hA σ)
    D.data.projection_idem D.data.projection_comm D.data.lyapEstimates x.property n
    le_rfl (iterate_K D.data.K_apply_le x n) (iterate_K D.data.K_symm_apply_le x n)).2.2
  have hs : ‖act (bwdIt (shift A σ) T n x) v‖ =
      Real.exp (σ * n) * ‖act (bwdIt A T n x) v‖ := by
    rw [shift_bwdIt hA]
    simp only [act, map_smul, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  constructor
  · apply (he.1 v).trans_eq
    rw [hs, add_mul, Real.exp_add]
    ring
  · intro hp
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (σ * n))).mp
    rw [← hs]
    apply (he.2 v hp).trans_eq
    rw [show -((a - σ - ε) * (n : ℝ)) = σ * n + -(a - ε) * n by ring, Real.exp_add]
    ring

/-- A vector lies in the fast frame range exactly when its original backward
iterates decay at some exponential rate strictly above the threshold. -/
theorem frame_fast_iff (hA : ∀ x, (A x).det ≠ 0) {τ : ℝ}
    (hlo : σ + 2 * ε ≤ τ) (hhi : τ < a - ε) (x : D.data.reg) (v : Vec d) :
    (∃ u, D.data.frame x (u, 0) = v) ↔
    ∃ r : ℝ, τ < r ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, ‖act (bwdIt A T n x) v‖ ≤ B * Real.exp (-r * n) := by
  rw [D.frame_fast_iff_projection]
  have hK : 0 ≤ D.data.K x := zero_le_one.trans (D.data.one_le_K _)
  constructor
  · intro hp
    exact ⟨a - ε, hhi, Real.sqrt 2 * D.data.K x * ‖v‖, by positivity,
      Eventually.of_forall fun n => (D.backward_bounds hA x v n).2 hp⟩
  · rintro ⟨r, hr, B, _, hB⟩
    have hneg : σ + 2 * ε - r < 0 := sub_neg.mpr (hlo.trans_lt hr)
    have hlim : Tendsto (fun n : ℕ =>
        Real.sqrt 2 * D.data.K x * B * Real.exp ((σ + 2 * ε - r) * n)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)).const_mul
          (Real.sqrt 2 * D.data.K x * B)
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply ge_of_tendsto hlim
    filter_upwards [hB] with n hn
    apply (D.backward_bounds hA x v n).1.trans
    apply (mul_le_mul_of_nonneg_left hn (by positivity :
      0 ≤ Real.sqrt 2 * D.data.K x * Real.exp ((σ + 2 * ε) * n))).trans_eq
    rw [show (σ + 2 * ε - r) * (n : ℝ) = (σ + 2 * ε) * n + -r * n by ring, Real.exp_add]
    ring

end GapLinearData
end SmoothDynamics.Pesin
