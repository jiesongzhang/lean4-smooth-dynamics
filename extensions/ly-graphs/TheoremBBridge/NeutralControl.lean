import LedrappierYoung.SpectralPast

/-!
# Refinements at a zero exponent

For each positive precision slope we choose a fresh observation below
the appropriate tempered radius. It is used only at the entropy endpoint,
so no common lower bound on the radii and no clearance test are needed.
-/

open Set MeasureTheory SmoothDynamics.Subordinate SmoothDynamics.FastLeaves

namespace LedrappierYoung.Recurrent

/-- Auxiliary observations for a single terminal cutoff `t`. The
neutral and ambient coordinate dimensions do not depend on the slope. -/
def NeutralRefinements {X : Type} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ X) (t : ℝ) (m n : ℕ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ (w : X → ℕ × (Fin n → ℤ)) (ε f : ℝ) (U : Set X),
    Measurable w ∧ BoundedBranches T w ∧ 0 < ε ∧ 3 * ε < p ∧ 2 * ε < f ∧ t < f ∧
    MeasurableSet U ∧ (∀ᵐ x ∂μ, x ∈ U) ∧
    ControlAt T U (fun x y => past T w x = past T w y) m (-ε) ε f

end LedrappierYoung.Recurrent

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
theorem neutral_refinements [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] (ht : Ergodic T μ)
    (hk : 1 ≤ K) (hK : ∀ x ∈ U, ‖A x‖ ≤ K ∧ ‖(A x)⁻¹‖ ≤ K)
    (P : AmbientCharts T.toEquiv U D p f B)
    (F : AmbientDerivative U f (fun x => mat (backwardGen A T x)) M α)
    (hu : 0 < u) (hs : u ≤ 1) (hball : ∀ x ∈ U, closedBall x u ⊆ D x)
    (hT : LipschitzWith L T)
    (hπ : LipschitzWith K' π) (hj : AntilipschitzWith J π)
    (i : Fin k) (hχ : lam i = 0) (hfast : ∀ j < i, t < lam j)
    (ht₀ : 0 < t) (hτ : τ < t) :
    NeutralRefinements μ T.toEquiv τ (rank {i}) m := by
  intro γ hγ
  obtain ⟨c, σ, l, b, ξ, ν, G, ⟨GS⟩, ⟨GW⟩, ⟨GV⟩, hf, hl, hsl, hν, hc, hder⟩ :=
    R.split_charts hk hK P F i hfast (τ := 0) (fun j hj => (R.strict hj).trans_eq hχ)
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (neg_pos.mpr hν)
    (lt_min (show 0 < γ / 3 by positivity) (show 0 < t / 2 by positivity)))
  obtain ⟨hεν, he⟩ := lt_min_iff.mp hε'
  obtain ⟨hεγ, hεt⟩ := lt_min_iff.mp he
  have hεt' := hεt.trans (half_lt_self ht₀)
  obtain ⟨s, hs₁, hs₂⟩ := exists_between (show ν < -ε by linarith only [hεν])
  obtain ⟨η, g, k₀, δ, e, hm⟩ := MovingChart.band_rate_margins hs₁ hs₂
    (show -ε < lam i by rw [hχ]; exact neg_lt_zero.mpr hε)
    (show lam i < ε from hχ.trans_lt hε) hεt' hl
  have hg : 0 ≤ g := by linarith only [hm.gain, hm.loss_pos, ht₀]
  obtain ⟨C, H⟩ := hc (η / 2) (half_pos hm.loss_pos)
  obtain ⟨Y, r, hY, h₁, h₂, h₃, hr, hp, hsmall, hcost, hjump, _, charts⟩ :=
    H.construct_variable (η := η) hder ht.toMeasurePreserving (ht.toMeasurePreserving.symm T)
      R.set R.full R.inv GS GW GV hf hsl hm.band_pos hm.error_pos (half_lt_self hm.loss_pos)
  obtain ⟨hmρ, hpρ, huρ, hjρ⟩ := metricRadius_bounds (ζ := 3 * (η / 2)) P.size hu hr hp
    hsmall (fun x => (hjump x).trans (by linarith))
  obtain ⟨w, hw, hbr, hmesh⟩ := radius_grid (T := T.toEquiv) hT hπ hj hmρ hpρ
    (fun x => (huρ x).trans hs) hjρ
  obtain ⟨z, hz, heq, hzgood⟩ :=
    past_representative (T := T.toEquiv) T.symm.measurable hw h₁ h₂
  let Z := {x | z x ∈ Y ∧ past T.toEquiv w (z x) = past T.toEquiv w x}
  have hw' := measurable_past (T := T.toEquiv) T.symm.measurable hw
  have hZ : MeasurableSet Z :=
    (hz h₁).inter (measurableSet_eq_fun (hw'.comp hz) hw')
  obtain ⟨M, _, hM, hD⟩ := charts Z z (fun x y => past T.toEquiv w x = past T.toEquiv w y)
    hZ hz (fun _ hx => hx.1) (fun _ hx => P.follows_of_tracks hball hs hY h₃ hp hcost huρ
      hx.1 (tracks_of_past hmesh hx.2)) (fun _ _ _ _ h => heq _ _ h)
  refine ⟨w, ε, t, Z, hw, hbr, hε, by linarith only [hεγ], by linarith only [hεt], hτ,
    hZ, hzgood, ?_⟩
  refine finite_coordinate finrank_euclideanSpace_fin
    ((hM g hg).coordinate (.of_derivative hm hD)
      (hs₂.trans ((neg_lt_zero.mpr hε).trans ht₀)) hm.gain ?_)
  intro x _ y _ _
  refine mem_iff_exp_bound.mpr ⟨0, hs₂.trans (neg_lt_zero.mpr hε), diam (univ : Set X),
    diam_nonneg, .of_forall fun j => ?_⟩
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
  exact dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

end LedrappierYoung.RegularSplitting
