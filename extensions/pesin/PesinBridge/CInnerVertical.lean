import PesinBridge.CInnerDecay
import PesinBridge.WindowSelection
import PesinBridge.WindowBirkhoff
import PesinBridge.Tube

/-!
# From local inverse secants to a uniform exponential estimate on a plaque

A single long block suffices, even if the dynamics on that block is not
ergodic. At an exceptional step the logarithmic cost has small mean, and
for a secant dominated by its projection the contracting base supplies the
decaying reference distance in the block estimate.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace InvariantGraphs

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [CompactSpace Z] {f : X ≃ X} {F : Z ≃ Z}
    {φ : X → Z} {K J : ℝ≥0} {μ : Measure X} [IsProbabilityMeasure μ]
    {r s t : ℝ}

set_option maxHeartbeats 1200000 in
/-- The source radius is uniform and the image radius is measurable.
The pointwise section need only be continuous. -/
theorem tube_lift_of_inverse_local (he : Ergodic f μ) (hi : Measurable f.symm)
    (hF : LipschitzWith J F) (hFi : LipschitzWith K F.symm)
    (hm : Continuous φ) (hφ : Function.Semiconj φ f.symm F.symm)
    (hs : 0 < s) (htr : -t ≤ r) (hrs : r < -s)
    (hloc : ∀ᵐ x ∂μ, ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      dist (φ (f.symm^[m] x)) (φ (f.symm^[m] y)) ≤
        Real.exp ((m : ℝ) * r) * dist (φ x) (φ y) ∨
      dist (φ (f.symm^[m] x)) (φ (f.symm^[m] y)) ≤ C * dist x y) :
    ∃ δ > 0, ∃ R : X → ℝ, Measurable R ∧ ∀ᵐ x ∂μ,
      0 < R x ∧ MapsTo φ (Tube f t δ x) (Tube F s (R x) (φ x)) := by
  obtain ⟨m, hm', C, ρ, hC, hρ, A, hA, hint, hmean, hlow, hstep⟩ :=
    window_selection_signed continuous_id hm hφ hFi hrs hloc
  obtain ⟨B, _, hblock⟩ := forward_block_decay hm' K.coe_nonneg J.coe_nonneg r
  obtain ⟨G, hG, hsum⟩ := window_birkhoff he hi hA hint hmean one_pos
  let D := max (Metric.diam (univ : Set Z)) (C * ρ * Real.exp (-(r * m)))
  have hD : 0 < D := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let R := fun x => Real.exp (B + G x) * D
  refine ⟨ρ / 2, half_pos hρ, R,
    (Real.measurable_exp.comp (measurable_const.add ((measurable_of_countable (fun i : ℕ => (i : ℝ))).comp hG))).mul_const D, ?_⟩
  filter_upwards [hsum] with x hx
  refine ⟨mul_pos (Real.exp_pos _) hD, ?_⟩
  intro y hy
  let v i := dist (φ (f.symm^[i] x)) (φ (f.symm^[i] y))
  have h₀ : v 0 ≤ D :=
    (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
      (le_max_left _ _)
  have hnext (i) : v (i+1) ≤ K * v i := by
    simp only [v, Function.iterate_succ_apply', hφ _]
    exact hFi.dist_le_mul _ _
  have hprev (i) : v i ≤ J * v (i+1) := by
    simp only [v, Function.iterate_succ_apply', hφ _]
    simpa only [F.apply_symm_apply] using hF.dist_le_mul
      (F.symm (φ (f.symm^[i] x))) (F.symm (φ (f.symm^[i] y)))
  have halt (i : ℕ) : v (i+m) ≤ Real.exp (m * A (f.symm^[i] x)) * v i ∨
      v (i+m) ≤ D * Real.exp (r * ((i+m : ℕ) : ℝ)) := by
    have ht : 0 < t := by linarith only [htr, hrs, hs]
    have hsmall := (hy i).trans_lt ((mul_le_of_le_one_right (half_pos hρ).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
        (Nat.cast_nonneg _)))).trans_lt (half_lt_self hρ))
    have h := hstep _ _ hsmall
    have hiter : v (i+m) = dist (φ (f.symm^[m] (f.symm^[i] x)))
        (φ (f.symm^[m] (f.symm^[i] y))) := by
      simp only [v, Nat.add_comm i m, Function.iterate_add_apply]
    rw [hiter]
    refine h.imp_right fun hbase => ?_
    calc
      _ ≤ C * (ρ / 2 * Real.exp (-t * i)) :=
        hbase.trans (mul_le_mul_of_nonneg_left (hy i) hC.le)
      _ ≤ C * (ρ * Real.exp (r * i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (half_le_self hρ.le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg _)))
          (Real.exp_pos _).le hρ.le) hC.le
      _ = C * ρ * Real.exp (-(r * m)) * Real.exp (r * ((i+m : ℕ) : ℝ)) := by
        rw [mul_assoc (C * ρ), ← Real.exp_add, Nat.cast_add,
          show -(r * m) + r * ((i : ℝ) + m) = r * i by ring, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  intro n
  rw [← hφ.iterate_right n x, ← hφ.iterate_right n y]
  refine (hblock D hD v (fun i => A (f.symm^[i] x))
    h₀ hnext hprev (fun _ => hlow _) halt n).trans ?_
  unfold R
  rw [mul_right_comm _ D, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ hD.le
  rw [Real.exp_le_exp]
  have h := hx 0 n (Nat.zero_le n)
  simp only [Nat.cast_zero, sub_zero, mul_zero, add_zero] at h
  exact (add_le_add_right h B).trans_eq (by ring)

end InvariantGraphs
