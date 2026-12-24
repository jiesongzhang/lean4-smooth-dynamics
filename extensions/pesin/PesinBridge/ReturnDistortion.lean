import PesinBridge.VolumeJacobian
import PesinBridge.TubeClearance

/-!
# Distortion from forward estimates on a recurrent block

The derivative estimate can grow at an arbitrary exponential rate in
forward time. Starting at a deeper visit and returning to the time of
interest incurs only the waiting time, not the full orbit length.
The same visit works simultaneously for the entire bounded tube.
-/

open Filter MeasureTheory Set Topology
open scoped MeasureTheory

namespace InvariantGraphs

variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : X ≃ X} {t : ℝ} {ψ : X → ℝ}

/-- The radius and Hölder data need only be uniform on one positive
block. There is no comparison between the growth rate D and the gap t. -/
def ForwardHolderBlock (μ : Measure X) (f : X ≃ X) (t : ℝ) (ψ : X → ℝ) : Prop :=
  ∃ (A : Set X) (r β C D : ℝ), MeasurableSet A ∧ 0 < μ A ∧
    0 < r ∧ 0 < β ∧ 0 ≤ C ∧ 0 < D ∧
    ∀ z ∈ A, ∀ w ∈ Tube f t r z, ∀ j : ℕ,
      |ψ (f^[j] z) - ψ (f^[j] w)| ≤
        C * Real.exp (D * j) * dist (f^[j] z) (f^[j] w) ^ β

omit [MeasurableSpace X] in
/-- A deterministic waiting time bound turns a forward estimate into a
uniform backward estimate on any prescribed tube about the orbit. -/
theorem pastHolder_of_visits {A : Set X} {x : X} {r β C D K δ : ℝ}
    (ht : 0 < t) (hr : 0 < r) (hc : 0 ≤ C) (hd : 0 < D)
    (hforward : ∀ z ∈ A, ∀ w ∈ Tube f t r z, ∀ j : ℕ,
      |ψ (f^[j] z) - ψ (f^[j] w)| ≤
        C * Real.exp (D * j) * dist (f^[j] z) (f^[j] w) ^ β)
    (hvisit : ∀ n : ℕ, ∃ j : ℕ, f.symm^[n+j] x ∈ A ∧ (j : ℝ) ≤ K + δ * n)
    (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Tube f t R x, PastHolder f ψ β B (D * δ) x y := by
  have hw : Tendsto (fun n : ℕ => Real.exp (-t * n)) atTop (𝓝 0) :=
    (Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos ht) (fun _ => le_rfl)).tendsto_atTop_zero
  have hsmall : ∀ᶠ n : ℕ in atTop, R * Real.exp (-t * n) < r :=
    (hw.const_mul R).eventually_lt_const (by simpa using hr)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨C * Real.exp (D * (N + K + δ * N)), by positivity, ?_⟩
  intro y hy n
  obtain ⟨j, hj, hj'⟩ := hvisit (N + (n+1))
  have hy' := tube_mono (hN (N + (n+1) + j) (by omega)).le (tube_tail hy _)
  have heq (z : X) : f^[N+j] (f.symm^[N + (n+1) + j] z) = f.symm^[n+1] z := by
    have hh : Function.LeftInverse (⇑f) (⇑f.symm) := f.apply_symm_apply
    rw [show N + (n+1) + j = N + j + (n+1) by omega, Function.iterate_add_apply (⇑f.symm)]
    exact hh.iterate _ _
  have h := hforward _ hj _ hy' (N+j)
  rw [heq, heq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
  push_cast at hj' ⊢
  nlinarith [mul_le_mul_of_nonneg_left hj' hd.le]

end InvariantGraphs
