import PesinBridge.Leaves
import RenormalisationCLT.Manifold.ChartOpenness

/-!
# Verifying the inverse-chart condition on manifolds

A radial comparison and a local chart identity suffice. In particular we
do not postulate that a fast point has a coherent lift through the charts.
-/

open Set Filter Metric Bundle Manifold
open scoped Manifold
open RenormalisationCLT.PesinCore RenormalisationCLT.PesinCore.DominatedSystem
open RenormalisationCLT.PesinUnstable

namespace SmoothDynamics.Pesin

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [ProperSpace (U × S)]
  {sys : DominatedSystem U S} {r₀ r : sys.Rate}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [hR : IsRiemannianManifold I M]
  {T : M ≃ M}

private theorem lower_radius {ρ : ℕ → ℝ} {ε : ℝ}
    (hs : ∀ i, Real.exp (-ε) * ρ i ≤ ρ (i + 1)) (i : ℕ) :
    Real.exp (-ε * i) * ρ 0 ≤ ρ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm, Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (hs i)

include hR in
/-- The factor 2 accounts for the simultaneous variation of the chart
radius and the inverse comparison constant. -/
theorem charts_of_radial_bounds (r₀ r : sys.Rate)
    (Φ : ℤ → OpenPartialHomeomorph (U × S) M) (ρ : ℕ → ℝ)
    {τ ε B : ℝ} (he : 0 ≤ ε) (hB : 0 < B) (ht : 2 * ε ≤ τ)
    (hlo : r₀.γ ≤ τ - ε) (hhi : τ < r.γ - ε)
    (hρ : 0 < ρ 0) (hs : ∀ i, Real.exp (-ε) * ρ i ≤ ρ (i + 1))
    (hdom : ∀ i : ℕ, ball 0 (ρ i) ⊆ (Φ (-(i : ℤ))).source)
    (hd : ∀ i : ℕ, ∀ p : U × S, ‖p‖ < ρ i →
      dist (Φ (-(i : ℤ)) 0) (Φ (-(i : ℤ)) p) ≤ B * Real.exp (ε * i) * ‖p‖ ∧
      ‖p‖ ≤ B * Real.exp (ε * i) * dist (Φ (-(i : ℤ)) 0) (Φ (-(i : ℤ)) p))
    (hstep : ∀ i : ℕ, ∀ p : U × S, ‖p‖ < ρ (i + 1) →
      sys.F (-((i : ℤ) + 1)) p ∈ (Φ (-(i : ℤ))).source ∧
      T (Φ (-((i : ℤ) + 1)) p) = Φ (-(i : ℤ)) (sys.F (-((i : ℤ) + 1)) p)) :
    Nonempty (FastCharts r₀ r T (fun j => Φ j) ρ τ) := by
  have hp (i : ℕ) : 0 < ρ i := (mul_pos (Real.exp_pos _) hρ).trans_le (lower_radius hs i)
  have hc (i : ℕ) : T.symm^[i] (Φ 0 0) = Φ (-(i : ℤ)) 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := (hstep i 0 (by rw [norm_zero]; exact hp _)).2
      rw [F_zero] at h
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← h, T.symm_apply_apply]
  refine ⟨⟨ε, ε, B, B, B⁻¹ * ρ 0, he, hB.le, hB.le, by positivity, hs, hρ,
    by linarith, hlo, hhi, fun i p h => (hstep i p h).2,
    fun i p h => (hd i p h).1, ?_, ?_⟩⟩
  · intro i z hz
    rw [hc i] at hz ⊢
    let C := B * Real.exp (ε * i)
    have hC : 0 < C := by dsimp [C]; positivity
    have hr : B⁻¹ * ρ 0 * Real.exp (-τ * i) ≤ C⁻¹ * ρ i := by
      calc
        _ ≤ B⁻¹ * ρ 0 * Real.exp (-(2 * ε) * i) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg _))) (by positivity)
        _ = C⁻¹ * (Real.exp (-ε * i) * ρ 0) := by
          dsimp [C]
          rw [mul_inv, ← Real.exp_neg, show -(2 * ε) * i = -(ε * i) + -ε * i by ring,
            Real.exp_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (lower_radius hs i) (inv_nonneg.mpr hC.le)
    have hlow (q : U × S) (hq : q ∈ ball 0 (ρ i)) :
        C⁻¹ * dist q 0 ≤ dist (Φ (-(i : ℤ)) q) (Φ (-(i : ℤ)) 0) := by
      rw [dist_zero_right, dist_comm, inv_mul_le_iff₀ hC]
      exact (hd i q (mem_ball_zero_iff.mp hq)).2
    have hz' : z ∈ ball (Φ (-(i : ℤ)) 0) (C⁻¹ * ρ i) := by
      rw [mem_ball, dist_comm]
      exact hz.trans_le hr
    obtain ⟨p, hp', rfl⟩ := RenormalisationCLT.Manifold.ball_subset_image_of_le_dist
      (I := I) (Φ (-(i : ℤ))) (inv_pos.mpr hC) (hdom i) hlow hz'
    exact ⟨p, mem_ball_zero_iff.mp hp', rfl, (hd i p (mem_ball_zero_iff.mp hp')).2⟩
  · intro i p q hp' hq h
    obtain ⟨hm, heq⟩ := hstep i p hp'
    exact (Φ (-(i : ℤ))).injOn hm (hdom i (mem_ball_zero_iff.mpr hq)) (heq.symm.trans h)

end SmoothDynamics.Pesin
