import PesinBridge.CLengthMeas
import SmoothDynamicsErgodic.ReturnWindow

/-!
# Transferring backward path witnesses to all small intrinsic scales

The predicates on path witnesses are closed at each prescribed time.
A positive-measure block thus suffices and we need no measurable choice
of either a path or a partner.
-/

open Filter MeasureTheory Metric Set
open scoped Topology
open SmoothDynamicsErgodic.ReturnWindow

namespace InvariantGraphs

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {φ : X → Y}
  [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {f : X ≃ X}
  {c t u θ : ℝ}

/-- The partner can vary both with the center and with the depth. -/
theorem ae_leafBall_of_backward_paths (he : Ergodic f μ) (hi : Continuous f.symm)
    (hm : Continuous φ) (hc : 0 < c) (hu : 0 < u) (hθ : c / u < θ)
    (hpaths : ∃ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, ∃ y,
      Real.exp (-c * n) ≤ dist (φ (f.symm^[n] x)) (φ y) ∧
        TubePath f t (Real.exp (-u * n)) (f.symm^[n] x) y) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y ∈ leafBall f t r x, r ^ θ < dist (φ x) (φ y) := by
  let P (n : ℕ) := {x | ∃ y, Real.exp (-c * n) ≤ dist (φ x) (φ y) ∧
    TubePath f t (Real.exp (-u * n)) x y}
  let Q (N : ℕ) := ⋂ n ≥ N, (f.symm^[n]) ⁻¹' P n
  have hQ (N : ℕ) : MeasurableSet (Q N) := by
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
    exact ((isClosed_TubePath_far hi hm t _ _).preimage (hi.iterate n)).measurableSet
  have hne : μ (⋃ N, Q N) ≠ 0 := by
    intro hz
    apply hpaths
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx hx'
    obtain ⟨N, hN⟩ := eventually_atTop.mp hx'
    exact hx (mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩)
  obtain ⟨N, hpos⟩ := exists_measure_pos_of_not_measure_iUnion_null hne
  have hv := one_div_pos.mpr hu
  have huv : 1 / u < θ / c := by
    rw [div_lt_div_iff₀ hu hc, one_mul]
    exact (div_lt_iff₀ hu).mp hθ
  have ht : Tendsto (fun r => -Real.log r) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [ae_hit he (hQ N) hpos] with x hx
  filter_upwards [ht.eventually (hx _ _ hv huv),
    (ht.const_mul_atTop hv).eventually (eventually_ge_atTop (N : ℝ)), self_mem_nhdsWithin]
      with r hr hN (hr' : 0 < r)
  obtain ⟨n, hlo, hhi, hn⟩ := hr
  have hi' : Function.LeftInverse (⇑f.symm) (⇑f) := f.symm_apply_apply
  have hmem : f.symm^[n] (f^[n] x) ∈ P n :=
    mem_iInter₂.mp hn n (Nat.cast_le.mp (hN.trans hlo.le))
  rw [hi'.iterate n x] at hmem
  obtain ⟨y, hd, hy⟩ := hmem
  refine ⟨y, hy.mem_leafBall ?_, lt_of_lt_of_le ?_ hd⟩
  · rw [← Real.log_lt_log_iff (Real.exp_pos _) hr', Real.log_exp]
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ hu] at hlo
    linarith only [hlo]
  · rw [Real.rpow_def_of_pos hr', Real.exp_lt_exp]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hc] at hhi
    linarith only [hhi]

end InvariantGraphs
