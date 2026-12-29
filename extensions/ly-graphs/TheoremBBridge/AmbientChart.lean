import TheoremBBridge.AmbientPatch
import LedrappierYoung.SpectralPast

/-!
# A centre patch from a zero exponent in the derivative splitting

The centre coordinate has exactly the multiplicity of the selected
exponent. No fixed lower bound on the chart radius is required.
-/

open Metric SmoothDynamics.FastLeaves

open MeasureTheory Set Filter ErgodicTheory
open scoped Topology Matrix.Norms.L2Operator

namespace LedrappierYoung.RegularSplitting

variable {X : Type} [MeasurableSpace X] [MetricSpace X] {μ : Measure X}
    {d k : ℕ} {T : X ≃ᵐ X} {A : X → Matrix (Fin d) (Fin d) ℝ}
    {U : Set X} {lam : Fin k → ℝ} {rank : Finset (Fin k) → ℕ}
    {E : Fin k → X → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {K c σ : ℝ}

local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "mat" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

variable (R : RegularSplitting μ T A U k lam E rank)

variable {D : X → Set X} {p : X → X → EuclideanSpace ℝ (Fin d)}
    {f : X → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B M α τ a a' t ζ u : ℝ}


open Recurrent

include R in
theorem center_patch [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)

    (hT : Continuous T) (hi : Continuous T.symm)
    (i : Fin k) (hχ : lam i = 0) (hfast : ∀ j < i, t < lam j)
    (hslow : ∀ j > i, lam j < 0) (hgap : lam i < t) :
    CenterPatch μ T.toEquiv (rank {i}) := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast (τ := 0) hslow
  obtain ⟨τ, hντ, hτ⟩ := exists_between hν
  have ht₀ := hχ.symm.trans_lt hgap
  obtain ⟨s, hs₀, hs'⟩ := exists_between (lt_min (neg_pos.mpr hτ) ht₀)
  obtain ⟨hsτ, hst⟩ := lt_min_iff.mp hs'
  obtain ⟨t₀, ht₁, ht₂⟩ := exists_between hgap
  obtain ⟨η, g, k₀, δ, ε, hm⟩ := MovingChart.band_rate_margins hντ
    (show τ < -(s/2) by linarith only [hsτ, hs₀])
    (show -(s/2) < lam i by rw [hχ]; linarith only [hs₀]) ht₁ ht₂ hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, ht₀]
  let θ := s/4
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨C, H⟩ := hc (θ / 2) (half_pos hθ)
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hsmall, hcost, hjump, hself, charts⟩ :=
    H.construct_domains (η := θ) hder ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
      R.set R.full R.inv GS GW GV hf hsl hm.band_pos hm.error_pos (half_lt_self hθ)
  obtain ⟨M, hK₀, hM, hD, hdomain⟩ := charts Y id Eq h₁ measurable_id (fun _ h => h) hself
    (fun _ _ _ _ h => h)
  have hA := hM g hg
  have hE := MovingChart.Estimates.of_derivative hm hD
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds (ζ := 3 * (θ / 2)) P.size hu hr hp
    hsmall (fun x => (hjump x).trans (by linarith))
  refine hA.center_patch hE h₂ hT hi hK₀ ?_ hs₀ ?_ ?_ ?_ hθ.le ?_
  · intro x hx j
    have hprev : MapsTo T.symm Y Y := by
      intro v hv
      rw [← h₃, show T.toEquiv (T.symm v) = v from T.apply_symm_apply v]
      exact hv
    refine mem_of_superset (ball_mem_nhds _ (hpρ (T.symm^[j] x))) ?_
    intro y hy
    obtain ⟨hu', hv'⟩ := P.follows_at hball hs hY hp hcost huρ (hprev.iterate j hx)
      (mem_ball.mp hy).le
    exact hdomain x hx j y hu' hv'
  · linarith only [hst, hm.loss_pos, hm.gain, hm.weight_gap]
  · linarith only [hs₀, hm.loss_pos]
  · linarith only [hsτ, hm.loss_pos]
  unfold θ
  linarith only [hs₀]

end LedrappierYoung.RegularSplitting
