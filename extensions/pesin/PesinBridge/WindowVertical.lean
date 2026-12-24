import PesinBridge.WindowTrackingStep
import PesinBridge.WindowBlocking
import PesinBridge.WindowBirkhoff

/-!
# From a local block estimate to vertical tracking coefficients

The logarithmic distance bound controls the two ends of each block.
Birkhoff supplies a measurable bound on every interval of the backward
orbit. The resulting constants are uniform on each level of that bound.
-/

open Filter MeasureTheory Set

namespace InvariantGraphs

variable {X Z : Type} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X} {φ : X → Z}
    {A : X → ℝ} {u e D δ : ℝ} {m : ℕ}

/-- A finite-iterate vertical bound or a one-step base bound suffices.
The logarithmic distortion is only used on distinct pairs. -/
theorem verticalWindowBound_of_block (he : Ergodic f μ) (hi : Measurable f.symm)
    (hφ : Function.Injective φ)
    (hbilip : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y,
      |Real.log (dist (φ x) (φ y)) -
        Real.log (dist (φ (f.symm x)) (φ (f.symm y)))| ≤ B)
    (hA : Measurable A) (hint : Integrable A μ) (hu : (∫ x, A x ∂μ) < u)
    (heps : 0 < e) (hm : 0 < m) (hD : 0 < D) (hδ : 0 < δ)
    (hstep : ∀ x y, dist (φ (f.symm x)) (φ (f.symm y)) ≤ δ →
      dist (φ x) (φ y) ≤ Real.exp ((m : ℝ) * A x) *
        dist (φ (f.symm^[m] x)) (φ (f.symm^[m] y)) ∨
      dist (φ x) (φ y) ≤ D * dist (f.symm x) (f.symm y)) :
    VerticalWindowBound μ f φ u e := by
  classical
  obtain ⟨B, hB, hd⟩ := hbilip
  obtain ⟨C, hC, hblock⟩ := windowBlocking hm hB
  obtain ⟨G, hG, hsum⟩ := window_birkhoff he hi hA hint hu heps
  let U := {x | ∀ i k : ℕ, i ≤ k → ∑ h ∈ Finset.Ico i k, A (f.symm^[h] x) ≤
    (G x : ℝ) + u * ((k : ℝ) - i) + e * i}
  refine ⟨G, U, hG, hsum, fun J => ⟨Real.exp (C + J), D, δ,
    Real.one_le_exp_iff.mpr (add_nonneg hC (Nat.cast_nonneg _)), hD, hδ, ?_⟩⟩
  intro x hx hJ y
  -- A constant auxiliary distance supplies the product bound on the diagonal.
  let v := fun i : ℕ => if x = y then (1 : ℝ) else
    dist (φ (f.symm^[i] x)) (φ (f.symm^[i] y))
  have hv (i : ℕ) : 0 < v i := by
    unfold v
    split
    · exact one_pos
    · exact dist_pos.mpr (hφ.ne ((f.symm.injective.iterate i).ne (by assumption)))
  have hlog (i : ℕ) : |Real.log (v i) - Real.log (v (i+1))| ≤ B := by
    by_cases hxy : x = y
    · simpa only [v, ite_eq_left hxy, sub_self, abs_zero] using hB
    simpa only [v, ite_eq_right hxy, Function.iterate_succ_apply'] using
      hd (f.symm^[i] x) (f.symm^[i] y)
  obtain ⟨L, hL, hprod, hlocal⟩ := hblock v (fun i => A (f.symm^[i] x)) hv hlog
  refine ⟨L, hL, ?_, ?_⟩
  · intro i k hik
    refine (hprod i k hik).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hx i k hik, show (G x : ℝ) ≤ J from Nat.cast_le.mpr hJ]
  · dsimp only
    intro i hsmall
    by_cases hxy : x = y
    · simp [hxy]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hsmall ⊢
    rcases hstep (f.symm^[i] x) (f.symm^[i] y) hsmall with hvert | hbase
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hD.le dist_nonneg)
      have h := hlocal i
      simp only [v, ite_eq_right hxy, Function.iterate_succ_apply'] at h
      apply h
      rw [Nat.add_comm i m, Function.iterate_add_apply, Function.iterate_add_apply]
      exact hvert
    · exact le_add_of_nonneg_of_le (mul_nonneg (hL i).le dist_nonneg) hbase

end InvariantGraphs
