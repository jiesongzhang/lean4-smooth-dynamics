import TheoremBBridge.AmbientWindow
import TheoremBBridge.AmbientTests
import LedrappierYoung.SpectralPast

/-!
# Long forward names at the last nonnegative exponent

Use the inverse system when applying this estimate to forward names.
Even a zero derivative exponent is allowed a small expansion γ.
An observation subordinate to the tempered chart radius ensures that
every chord of points sharing a finite name stays in the required domains.
-/

open InvariantGraphs InvariantGraphs.TwoSided.Counting
open scoped NNReal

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

variable {L J K' : ℝ≥0} {m : ℕ} {π : X → Fin m → ℝ}

include R in
theorem neutral_word_growth [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (i : Fin k) (hχ : 0 ≤ lam i) (hfast : ∀ j < i, t < lam j)
    (hslow : ∀ j > i, lam j < 0) (hgap : lam i < t) {w : ℝ} (hw : 0 < w) :
    WordGrowth μ T.toEquiv.symm w := by
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast (τ := 0) hslow
  obtain ⟨τ, hντ, hτ⟩ := exists_between hν
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (lt_min (neg_pos.mpr hτ) (half_pos hw))
  obtain ⟨hγτ, hγw⟩ := lt_min_iff.mp hγ'
  have ht₀ := hχ.trans_lt hgap
  obtain ⟨t₀,ht₁,ht₂⟩ := exists_between hgap
  obtain ⟨η, g, k₀, δ, ε, hm⟩ := MovingChart.band_rate_margins hντ
    (show τ < -γ by linarith only [hγτ])
    ((neg_lt_zero.mpr hγ).trans_le hχ) ht₁ ht₂ hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, ht₀]
  let θ := γ
  obtain ⟨C, H⟩ := hc (θ / 2) (half_pos hγ)
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hsmall, hcost, hjump, hself, charts⟩ :=
    H.construct_domains (η := θ) hder ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
      R.set R.full R.inv GS GW GV hf hsl hm.band_pos hm.error_pos (half_lt_self hγ)
  obtain ⟨M, hK₀, hM, hD, hdomain⟩ := charts Y id Eq h₁ measurable_id (fun _ h => h) hself
    (fun _ _ _ _ h => h)
  have hA := hM g hg
  have hE := MovingChart.Estimates.of_derivative hm hD
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds (ζ := 3 * (θ / 2)) P.size hu hr hp
    hsmall (fun x => (hjump x).trans (by linarith))
  obtain ⟨v, hv, hbr, hmesh⟩ := radius_grid (T := T.toEquiv) hT hπ hj hmρ hpρ
    (fun x => (huρ x).trans hs) hjρ
  let J (x : X) := 4 / r x ^ 2 * C x
  let K' (x : X) := 3*B * (J x + 8)
  have hK' : Measurable K' := measurable_const.mul (hA.distortion_meas.add_const _)
  refine GridGrowth.word (Y := Y) (s := -τ) (c := θ + -τ) ?_
    (Ergodic.symm (e := T) ht) T.measurable hv hbr h₁ h₂ hK' (neg_pos.mpr hτ)
  intro x hx y n he m hmn
  have hprev : MapsTo T.symm Y Y := by
    intro v hv
    rw [← h₃, show T.toEquiv (T.symm v) = v from T.apply_symm_apply v]
    exact hv
  have hy (j : ℕ) (hjn : j ≤ n) : T.symm^[j] y ∈ M.domain x j := by
    have hdist := (dist_comm _ _).le.trans (hmesh _ _ (he j hjn))
    obtain ⟨hu', hv'⟩ := P.follows_at hball hs hY hp hcost huρ (hprev.iterate j hx) hdist
    exact hdomain x hx j _ hu' hv'
  have hseg := hA.neutral_segment hE hK₀ hγτ
    (le_add_of_nonneg_right hm.loss_pos.le)
    (by linarith only [hm.loss_pos]) hx x y hmn (fun j _ => hA.native x hx j) hy
  have hscale : scale (θ + γ) m ≤ scale w m :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by unfold θ; linarith only [hγw]) (Nat.cast_nonneg _))
  have hB := zero_le_one.trans hA.size
  have hJ : 0 ≤ J x := hB.trans (hA.distortion x)
  exact hseg.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale
      (mul_nonneg hB (add_nonneg hJ (by norm_num)))) dist_nonneg) le_rfl)

end LedrappierYoung.RegularSplitting
